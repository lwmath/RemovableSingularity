/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTangent
public import RemovableSingularityLean.FiniteGenus.NormalCharts
import RemovableSingularityLean.LocalGeometry.LogGapNormal
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Transport of the shape form to a normal chart

§2. A regular C² patch in the surface has the whole
tangent plane as its differential image. The projection to normal
coordinates preserves the normal component of the second derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open FiniteGenus
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {X N : Plane → E3} {p : Plane} {n : E3}
variable {S : Set E3} {φ : Plane → E3}

theorem jo_patch_chart (hs : embedded_surface S) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hi : Function.Injective (D X p))
    (hn : ‖n‖ = 1) (ht : ∀ v, ⟪n, D X p v⟫ = 0) :
    ∃ φ, normal_chart S (X p) n φ := by
  obtain ⟨f, hf⟩ := hs _ hx.self_of_nhds
  apply normal_chart_of_equation hx.self_of_nhds hf hn
  have hd := (strict_surface_equation hf).1.hasFDerivAt.comp p
    (hc.differentiableAt (by decide)).hasFDerivAt
  have hz : f ∘ X =ᶠ[𝓝 p] fun _ => 0 :=
    (hx.and (hc.continuousAt.eventually hf.2.2)).mono fun _ hy => hy.2.mp hy.1
  have hzero (v : Plane) : D f (X p) (D X p v) = 0 :=
    DFunLike.congr_fun (hd.unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hz)) v
  have hdecomp (w : E3) : D f (X p) w = ⟪n, w⟫ * D f (X p) n := by
    obtain ⟨v, hv⟩ := (jo_patch_range hn hi ht (w - ⟪n, w⟫ • n)).mp (by
      simp [inner_sub_right, real_inner_smul_right, hn])
    have h := hzero v
    rw [hv, map_sub, map_smul, smul_eq_mul] at h
    exact sub_eq_zero.mp h
  have hfn : D f (X p) n ≠ 0 := by
    intro he
    exact (strict_surface_equation hf).2 (ContinuousLinearMap.ext fun w => by
      rw [hdecomp w, he, mul_zero, zero_apply])
  intro w
  rw [hdecomp, mul_eq_zero, or_iff_left hfn]

/-- At the center use the differential of the projection to compare
both the tangent vectors and the signed second fundamental forms. -/
theorem jo_patch_project (h : normal_chart S (X p) (N p) φ) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hN : DifferentiableAt ℝ N p)
    (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, D X y v⟫ = 0) :
    ∃ L : Plane →L[ℝ] Plane, (∀ v, D φ 0 (L v) = D X p v) ∧
      ∀ v w, D (D φ) 0 (L v) (L w) = (-⟪D N p v, D X p w⟫) • N p := by
  obtain ⟨hn, _, hφ, _, ⟨Q, _, hQ⟩, ⟨i, hi, he⟩, hh⟩ := h
  let R := fun y => Q (X y - X p)
  have hr : R p = 0 := by simp [R]
  have hR : ContDiffAt ℝ 2 R p :=
    Q.contDiff.contDiffAt.comp p (hc.sub contDiffAt_const)
  have hφ' : ContDiffAt ℝ 2 φ (R p) := hr.symm ▸ hφ
  have heq : φ ∘ R =ᶠ[𝓝 p] X :=
    (hx.and (hc.continuousAt.eventually hQ)).mono fun _ hy => hy.2 hy.1
  refine ⟨D R p, ?_, ?_⟩
  · intro v
    have h := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p (hφ'.differentiableAt (by decide))
      (hR.differentiableAt (by decide)), hr] at h
    exact DFunLike.congr_fun h v
  · intro v w
    have h := fderiv_fderiv_comp_apply hφ' hR v w
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hr] at h
    obtain ⟨a, ha⟩ := hh (D R p v) (D R p w)
    have hperp (u : Plane) : ⟪N p, D φ 0 u⟫ = 0 :=
      (he _).mpr ⟨u, (hi u).symm⟩
    rw [jo_shape_entry hc hN ht, h, ha, inner_add_right, hperp,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, add_zero, neg_neg]

end RemovableSingularityLean.LocalGeometry
