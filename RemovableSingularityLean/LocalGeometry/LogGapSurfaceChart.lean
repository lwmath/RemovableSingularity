/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Surface coordinates from a regular equation

§2 of `gaplemma` in Euclidean space. Project onto the tangent
plane at the base point and use the defining function as a third coordinate.
Restrict the local inverse to the zero slice to obtain the base chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

section Coordinates

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Completing a nonzero functional by linear coordinates on its kernel. -/
private theorem exists_gap_linear_coordinates {L : W →L[ℝ] ℝ}
    (hd : Module.finrank ℝ W = Module.finrank ℝ E + 1) (hL : L ≠ 0) :
    ∃ (P : W →L[ℝ] E) (D : W ≃L[ℝ] E × ℝ), D.toContinuousLinearMap = P.prod L := by
  have hn : L.toLinearMap ≠ 0 := fun h => hL (ContinuousLinearMap.coe_injective h)
  have hk : Module.finrank ℝ L.ker = Module.finrank ℝ E :=
    Nat.add_right_cancel ((Module.Dual.finrank_ker_add_one_of_ne_zero hn).trans hd)
  let e : L.ker ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hk
  let P := e.toContinuousLinearMap.comp L.ker.orthogonalProjectionOnto
  have hi : Function.Injective (P.prod L).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvk : v ∈ L.ker := congrArg Prod.snd hv
    have hvp : e (L.ker.orthogonalProjectionOnto v) = 0 := congrArg Prod.fst hv
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v, hvk⟩ : L.ker)] at hvp
    exact congrArg Subtype.val (e.injective (hvp.trans (map_zero e).symm))
  have hd' : Module.finrank ℝ W = Module.finrank ℝ (E × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, hd]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mp hi
  exact ⟨P, (LinearEquiv.ofBijective _ ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- Inverting the completed map gives both directions of the local
correspondence between the zero set and the coordinate plane. -/
private theorem exists_gap_zero_slice {F : W → ℝ} {p : W}
    (hd : Module.finrank ℝ W = Module.finrank ℝ E + 1)
    (hF : ContDiffAt ℝ 2 F p) (hL : fderiv ℝ F p ≠ 0) (hp : F p = 0) :
    ∃ (X : E → W) (P : W →L[ℝ] E), X 0 = p ∧ ContDiffAt ℝ 2 X 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), P (X x - p) = x ∧ F (X x) = 0) ∧
      ∀ᶠ y in 𝓝 p, F y = 0 → X (P (y - p)) = y := by
  obtain ⟨P, D, hD⟩ := exists_gap_linear_coordinates hd hL
  let G := fun y => (P y - P p, F y)
  have hG : ContDiffAt ℝ 2 G p :=
    (P.contDiff.contDiffAt.sub contDiffAt_const).prodMk hF
  have hdG : HasFDerivAt G D.toContinuousLinearMap p := by
    rw [hD]
    exact (P.hasFDerivAt.sub_const (P p)).prodMk
      (hF.differentiableAt (by simp)).hasFDerivAt
  have hG₀ : G p = (0, 0) := Prod.ext (sub_self _) hp
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by simp
  let J := hG.localInverse hdG h₂
  let X := fun x => J (x, 0)
  have hJ : ContDiffAt ℝ 2 J (G p) := hG.to_localInverse hdG h₂
  have hJ₀ : J (G p) = p := hG.localInverse_apply_image hdG h₂
  have hright : ∀ᶠ z in 𝓝 (G p), G (J z) = z :=
    (hG.hasStrictFDerivAt hdG h₂).eventually_right_inverse
  have hleft : ∀ᶠ y in 𝓝 p, J (G y) = y :=
    (hG.hasStrictFDerivAt hdG h₂).eventually_left_inverse
  rw [hG₀] at hJ hJ₀ hright
  have hX : ContDiffAt ℝ 2 X 0 :=
    hJ.comp (f := fun x : E => (x, (0 : ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨X, P, hJ₀, hX, ?_, ?_⟩
  · have ht : Tendsto (fun x : E => (x, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hright] with x hx
    rw [map_sub]
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  · filter_upwards [hleft] with y hy hFy
    rw [map_sub]
    change J (P y - P p, F y) = y at hy
    rw [hFy] at hy
    exact hy

end Coordinates

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)

/-- A regular defining function yields a C² parametrization and an affine
inverse on its image. Every neighborhood of zero covers a relative
neighborhood of the base point, even when the chart is shrunk. -/
theorem exists_gap_surface_chart {F : W → ℝ} {S : Set W} {p : W}
    (hF : defines_surface_at 2 F S p) (hp : p ∈ S) :
    ∃ (X : E → W) (s : Set E) (P : W →L[ℝ] E),
      IsOpen s ∧ 0 ∈ s ∧ X 0 = p ∧ ContDiffOn ℝ 2 X s ∧ InjOn X s ∧ MapsTo X s S ∧
      (∀ x ∈ s, Function.Injective (fderiv ℝ X x)) ∧ (∀ x ∈ s, P (X x - p) = x) ∧
      ∀ u ∈ 𝓝 (0 : E), X '' u ∈ 𝓝[S] p := by
  have hd : Module.finrank ℝ W = Module.finrank ℝ E + 1 := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hL : fderiv ℝ F p ≠ 0 := by
    intro he
    apply hF.2.1
    rw [mfderiv_eq_fderiv, he]
    rfl
  obtain ⟨X, P, hX₀, hX, hright, hleft⟩ := exists_gap_zero_slice hd
    (contMDiffAt_iff_contDiffAt.mp hF.1) hL (hF.2.2.self_of_nhds.mp hp)
  have hcont := hX.continuousAt.tendsto
  rw [hX₀] at hcont
  have hlocal : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 2 X x ∧ P (X x - p) = x ∧ X x ∈ S := by
    filter_upwards [hX.eventually (by simp), hright, hcont.eventually hF.2.2] with x hx he hm
    exact ⟨hx, he.1, hm.mpr he.2⟩
  obtain ⟨s, hs, ho, h₀⟩ := mem_nhds_iff.mp hlocal
  refine ⟨X, s, P, ho, h₀, hX₀, fun x hx => (hs hx).1.contDiffWithinAt, ?_,
    fun _ hx => (hs hx).2.2, ?_, fun _ hx => (hs hx).2.1, ?_⟩
  · intro x hx y hy he
    exact (hs hx).2.1.symm.trans ((congrArg (fun z => P (z - p)) he).trans (hs hy).2.1)
  · intro x hx
    have he : (fun y => P (X y - p)) =ᶠ[𝓝 x] id := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (hs hy).2.1
    have hx' := ((hs hx).1.differentiableAt (by simp)).hasFDerivAt
    have hi := (P.comp_hasFDerivAt (hx'.sub_const p)).congr_of_eventuallyEq he.symm
    have hd' := hi.unique (hasFDerivAt_id x)
    exact Function.LeftInverse.injective (g := P) (fun v => DFunLike.congr_fun hd' v)
  · intro u hu
    have hP : Continuous (fun y => P (y - p)) :=
      P.continuous.comp (continuous_id.sub continuous_const)
    have ht : Tendsto (fun y => P (y - p)) (𝓝 p) (𝓝 0) := by
      simpa only [sub_self, map_zero] using hP.tendsto p
    apply mem_nhdsWithin_iff_eventually.mpr
    filter_upwards [ht hu, hleft, hF.2.2] with y hy hly he hyS
    exact ⟨P (y - p), hy, hly (he.mp hyS)⟩

end RemovableSingularityLean.LocalGeometry
