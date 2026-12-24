/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCoverNormal
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Oriented patches cover the whole open surface window

§2. Shrink the inverse graph chart so that its closed disk
lies in the region of regularity. Restrict its ambient neighborhood
by the inverse image of the corresponding open disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria FiniteGenus
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
variable {S W : Set E3} {N : E3 → E3} {X : Plane → E3} {n y : E3} {x : Plane}

private theorem sv_cover_injective {Q : E3 →L[ℝ] Plane}
    (hc : ContDiffAt ℝ 2 X x) (hq : ∀ᶠ u in 𝓝 x, Q (X u - y) = u) :
    Function.Injective (D X x) := by
  have he : (fun u => Q (X u - y)) =ᶠ[𝓝 x] id := hq
  have h := Q.hasFDerivAt.comp x ((hc.differentiableAt (by decide)).hasFDerivAt.sub_const y)
  have heq : Q.comp (D X x) = ContinuousLinearMap.id ℝ Plane :=
    h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  have hleft (v : Plane) : Q (D X x v) = v := DFunLike.congr_fun heq v
  intro v w h
  exact (hleft v).symm.trans ((congrArg Q h).trans (hleft w))

/-- The oriented chart covering condition follows from embeddedness
and a continuous choice of unit normal on the window. -/
theorem sv_cover (hs : embedded_surface S) (ho : IsOpen W)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ z ∈ S ∩ W, euclideanUnitNormal S z (N z)) :
    ∀ y ∈ S ∩ W, ∃ p : SVPatch (S ∩ W) N, y ∈ p.O := by
  intro y hy
  obtain ⟨n, X, h⟩ := exists_normal_chart hs hy.1
  obtain ⟨_, h₀, hc, hS, ⟨Q, hq, hq'⟩, _⟩ := (show normal_chart S y n X from h)
  have hm : ∀ᶠ x in 𝓝 0, X x ∈ S ∩ W :=
    hS.and (hc.continuousAt.eventually (ho.mem_nhds (h₀.symm ▸ hy.2)))
  have hi : ∀ᶠ x in 𝓝 0, Function.Injective (D X x) :=
    ((hc.eventually (by simp)).and hq.eventually_nhds).mono
      fun _ hh => sv_cover_injective hh.1 hh.2
  have hN' := sv_cover_normal hs hN hn h hm hi
  obtain ⟨V, hV, hVo, hyV⟩ := _root_.mem_nhds_iff.mp hq'
  have hu : ∀ᶠ x in 𝓝 0, X x ∈ V :=
    hc.continuousAt.eventually (hVo.mem_nhds (h₀.symm ▸ hyV))
  have hh : ∀ᶠ x in 𝓝 0, X x ∈ S ∩ W ∧ X x ∈ V ∧ Q (X x - y) = x ∧
      ContDiffAt ℝ 2 X x ∧ Function.Injective (D X x) ∧ ContDiffAt ℝ 1 (N ∘ X) x ∧
      ∀ v, ⟪N (X x), D X x v⟫ = 0 := by
    filter_upwards [hm, hu, hq, hc.eventually (by simp), hi, hN'.eventually (by simp),
      hS.eventually_nhds] with x hmx hux hqx hcx hix hNx hSx
    exact ⟨hmx, hux, hqx, hcx, hix, hNx, sv_cover_tangent hSx hcx (hn _ hmx)⟩
  obtain ⟨r, hr, hkr⟩ := nhds_basis_closedBall.mem_iff.mp hh
  let P := fun z => Q (z - y)
  have hP : ContDiff ℝ 1 P := Q.contDiff.comp (contDiff_id.sub contDiff_const)
  let O := V ∩ P ⁻¹' ball 0 r
  have hO : IsOpen O := hVo.inter (isOpen_ball.preimage hP.continuous)
  have hiso : (S ∩ W) ∩ O = X '' ball 0 r := by
    ext z
    constructor
    · intro hz
      exact ⟨P z, hz.2.2, hV hz.2.1 hz.1.1⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hmx, hux, hqx, _⟩ := hkr (ball_subset_closedBall hx)
      exact ⟨hmx, hux, show P (X x) ∈ ball 0 r by rw [show P (X x) = x from hqx]; exact hx⟩
  refine ⟨⟨r, X, P, O, hO, hiso, fun _ hx => (hkr hx).1, hP,
    fun _ hx => (hkr hx).2.2.1, fun _ hx => (hkr hx).2.2.2.1,
    fun _ hx => (hkr hx).2.2.2.2.1, fun _ hx => (hkr hx).2.2.2.2.2.1,
    fun _ hx => (hn _ (hkr hx).1).1, fun _ hx => (hkr hx).2.2.2.2.2.2⟩, hyV, ?_⟩
  change Q (y - y) ∈ ball 0 r
  rw [sub_self, map_zero]
  exact mem_ball_self hr

end RemovableSingularityLean.LocalGeometry
