/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceChart
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integral curves of tangent fields in surface coordinates

§2. Project the ambient velocity to the two chart
coordinates, solve there and lift back. The differential of the
chart maps onto the entire kernel of every local defining equation,
so uniqueness identifies the lifted solution with the ambient flow.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped Manifold ContDiff

local notation "I₃" => 𝓘(ℝ, E3)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

variable {S U : Set E3} {Y : E3 → E3}

private theorem nc_tangent_lift {X : Plane → E3} {s : Set Plane}
    {P : E3 →L[ℝ] Plane} {p v : E3} {a : Plane} {f : E3 → ℝ}
    (ho : IsOpen s) (hX : ContDiffOn ℝ 2 X s) (hS : MapsTo X s S)
    (ha : a ∈ s) (hi : Function.Injective (D X a))
    (hP : ∀ b ∈ s, P (X b - p) = b)
    (hf : defines_surface_at 2 f S (X a)) (hv : D f (X a) v = 0) :
    D X a (P v) = v := by
  have hd := ((hX.contDiffAt (ho.mem_nhds ha)).differentiableAt (by decide)).hasFDerivAt
  have hdf := ((contMDiffAt_iff_contDiffAt.mp hf.1).differentiableAt (by decide)).hasFDerivAt
  have he : f ∘ X =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [ho.eventually_mem ha, hd.continuousAt.eventually hf.2.2] with b hb hb'
    exact hb'.mp (hS hb)
  have hle : (D X a).range ≤ (D f (X a)).ker := by
    rintro _ ⟨w,rfl⟩
    exact DFunLike.congr_fun ((hdf.comp a hd).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a).congr_of_eventuallyEq he)) w
  have hn : (D f (X a)).toLinearMap ≠ 0 := by
    intro hz
    apply hf.2.1
    rw [mfderiv_eq_fderiv]
    ext w
    exact DFunLike.congr_fun hz w
  have hdims : Module.finrank ℝ E3 = Module.finrank ℝ Plane + 1 := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hr : (D X a).range = (D f (X a)).ker :=
    Submodule.eq_of_le_of_finrank_eq hle
      ((LinearMap.finrank_range_of_inj (f := (D X a).toLinearMap) hi).trans
        (Nat.add_right_cancel ((Module.Dual.finrank_ker_add_one_of_ne_zero hn).trans hdims)).symm)
  obtain ⟨w,hw⟩ := show v ∈ (D X a).range by rw [hr]; exact hv
  have he' : (fun b => P (X b - p)) =ᶠ[𝓝 a] id :=
    (ho.eventually_mem ha).mono fun b hb => hP b hb
  have hPw : P (D X a w) = w :=
    DFunLike.congr_fun ((P.hasFDerivAt.comp a (hd.sub_const p)).unique
      ((hasFDerivAt_id a).congr_of_eventuallyEq he')) w
  change D X a w = v at hw
  rw [← hw,hPw]

/-- At every time when a trajectory belongs to the surface, it stays
in the surface on some open interval around that time. -/
theorem nc_tangent_local (hs : embedded_surface S) (ho : IsOpen U)
    (hY : ContDiff ℝ 1 Y)
    (htan : ∀ x ∈ S ∩ U, ∃ f : E3 → ℝ, defines_surface_at 2 f S x ∧ D f x (Y x) = 0)
    {γ : ℝ → E3} {t : ℝ} (hγ : IsMIntegralCurveAt (I := I₃) γ Y t)
    (ht : γ t ∈ S ∩ U) : ∀ᶠ u in 𝓝 t, γ u ∈ S := by
  obtain ⟨_,hf⟩ := hs _ ht.1
  obtain ⟨X,s,P,hs',h₀,hp,hX,_,hS,hi,hP,_⟩ := exists_gap_surface_chart hf ht.1
  let V := fun a => P (Y (X a))
  have hc : ContDiffAt ℝ 1 X 0 := (hX.contDiffAt (hs'.mem_nhds h₀)).of_le (by decide)
  have hV : ContDiffAt ℝ 1 V 0 :=
    P.contDiff.contDiffAt.comp 0 (hY.contDiffAt.comp 0 hc)
  obtain ⟨α,hα,ε,hε,hα'⟩ := hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have hI := Ioo_mem_nhds (sub_lt_self t hε) (lt_add_of_pos_right t hε)
  have hcont : ContinuousAt α t := (hα' t (mem_of_mem_nhds hI)).continuousAt
  have hmem : ∀ᶠ u in 𝓝 t, α u ∈ s ∧ X (α u) ∈ U := by
    have H : ∀ᶠ a in 𝓝 (α t), a ∈ s ∧ X a ∈ U := by
      rw [hα]
      exact (hs'.eventually_mem h₀).and (hc.continuousAt.eventually
        (ho.eventually_mem (show X 0 ∈ U by rw [hp]; exact ht.2)))
    exact hcont.eventually H
  have hγ' : IsMIntegralCurveAt (I := I₃) (X ∘ α) Y t := by
    filter_upwards [hmem,hI] with u hu hu'
    obtain ⟨_,hf',hv⟩ := htan _ ⟨hS hu.1,hu.2⟩
    have h := ((hX.contDiffAt (hs'.mem_nhds hu.1)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt u (hα' u hu')
    unfold V at h
    rw [nc_tangent_lift hs' hX hS hu.1 (hi _ hu.1) hP hf' hv] at h
    exact (hasDerivAt_iff_hasFDerivAt.mp h).hasMFDerivAt
  have hEq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    (contMDiff_vectorSpace_iff_contDiff.mpr hY).contMDiffAt hγ hγ'
    (by rw [Function.comp_apply,hα,hp])
  filter_upwards [hmem,hEq] with u hu hu'
  rw [hu']
  exact hS hu.1

end RemovableSingularityLean.LocalGeometry
