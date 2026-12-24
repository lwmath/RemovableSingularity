/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
public import RemovableSingularityLean.IntrinsicFlux.FluxScaleChange
public import RemovableSingularityLean.IntrinsicFlux.FluxAmbientEstimate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact radial error in rescaled coordinates

§5. The shape columns are those on the rescaled
surface. Evaluate the two angular covectors in the original coordinates.
Only the position and mixed trace terms acquire the scale factor.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))

local notation "Vec" => Fin 2 → ℝ

theorem flux_scale_error {F : E3 → E3 → ℝ} {c x n : E3} {r : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (c + r • x,n)) (e : Fin 2 → E3) :
    let G := fun y : E3 => F (c + r • y)
    fluxRadialError G ((x,n),e) = r * fluxRadialError F ((c + r • x,n),e) := by
  intro G
  obtain ⟨hN,hp,hh⟩ := flux_scale_change hf e
  have he : fluxFrameP G ((x,n),e) = fluxFrameP F ((c + r • x,n),e) := rfl
  dsimp only [fluxRadialError]
  rw [he,hN,hp,hh,map_smul,smul_eq_mul]
  ring

theorem flux_scaled_derivative {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {c : E3} {r : ℝ} (h : ‖c‖ + |r| / 2 ≤ 1 / 2) :
    let G := fun y : E3 => F (c + r • y)
    ∀ {S : Set E3} {γ V : ℝ → E3} {t : ℝ} {g : E3 → ℝ},
      embedded_surface S → massStationary G S → γ t ∈ K →
      defines_surface_at 2 g S (γ t) → MassUnitAt S γ V t → (∀ᶠ u in 𝓝 t, γ u ∈ S) →
      let x := γ t
      let y := c + r • x
      let N := gapLocalNormal g
      let n := N x
      let e := fluxOrientedFrame n (V t)
      HasDerivAt (fun u => fluxRadialA G S (γ u) (V u))
        (fluxLFrame F ((y,n),e) (fderiv ℝ N x (e 0)) +
          fluxBetaSphere F (y,n) (fderiv ℝ N x (e 1)) + r * fluxRadialError F ((y,n),e)) t := by
  intro G S γ V t g hs hstat hx hg hu hm x y N n e
  obtain ⟨h₁,h₂,h₃,h₄⟩ := flux_scale_inputs hb hh hf hell h
  have hd := flux_geodesic_derivative hl h₁ h₂ h₃ h₄ hs hstat hx hg hu hm
  obtain ⟨_,_,hframe⟩ := flux_frame_stationary hl h₁ h₂ h₃ h₄
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have ho := (flux_unit_normal hs hg hu hm).1
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hu.2.1 ho
  have hy : y ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1)
    ((flux_scale_patch h).2.1 hx)
  have hc : ContDiffAt ℝ 3 (Function.uncurry F) (c + r • x,n) :=
    hf y hy n (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))
  let P := frameHessian (F y) n e
  let A := higherAmbientShape N x e
  let H := fluxNormalChange F y n e
  let u : Vec := fun i => A i 0
  let v : Vec := fun i => A i 1
  have ha : A.IsSymm := (hframe hs hstat hu.1 hx hg he ht).2.2.1
  have hL : fluxLFrame F ((y,n),e) (fderiv ℝ N x (e 0)) = fluxL P H 0 u := by
    change fluxL P H 0 (fun i => ⟪e i,fderiv ℝ N x (e 0)⟫) = _
    exact congrArg (fluxL P H 0) (funext fun i =>
      (real_inner_comm _ _).trans (ha.apply i 0))
  have hβ : fluxBetaSphere F (y,n) (fderiv ℝ N x (e 1)) = fluxBeta P H v := by
    rw [flux_normal_column hg he ht ha 1]
    exact (flux_beta_in_frame hn hu.2.1 ho v).symm
  have heq : fluxNormalChange G x n e = H := (flux_scale_change hc e).1
  rw [hL,hβ,← flux_scale_error hc e,← heq]
  refine hd.congr_deriv ?_
  exact add_assoc _ _ _


end RemovableSingularityLean.IntrinsicFlux
