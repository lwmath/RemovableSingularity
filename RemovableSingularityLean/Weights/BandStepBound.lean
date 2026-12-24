/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandProjectedRec
public import RemovableSingularityLean.Weights.BandStepNorm
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One step of the weighted supremum estimate

§6. The remaining geometric input to this estimate
is the bound on the logarithmic height gradients. The projection
error and the terminal coefficient have already been estimated.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}

theorem band_step_bound (hs : embedded_surface S) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      ∀ (U : Set E3) (c : ℝ), 0 < countNormalizer U W (countPhi S W k θ (δ (i+1)*M) J) c →
      0 ≤ c → ∀ C : ℝ, 0 ≤ C →
      (∀ y ∈ s, y ≠ 0 →
        relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ C) →
      let F := countWeight U W (countPhi S W k θ (δ (i+1)*M) J) c
      relativeCurvatureRadius S x * ‖bandZ S F ((1-c)*θ) x‖ ≤
        (1+2*c)*B + (C+1)*c*θ + c*ε := by
  filter_upwards [band_projected_rec hs h hd N hB hε hk hsupp hn hone hJ,
    band_hit_radius hs h hd N] with M hrec hratio
  intro i hi x hx p n s a hf W θ hθ hθ' hb hw hreg U c hz hc₀ C hC hY F
  obtain ⟨R,hR,heq⟩ := hrec i hi x hx p n s a hf W θ hθ hθ' hb hw hreg U c hz
  have hd' := hratio i hi x hx p n s a hf
  let L := δ (i+1)*M
  let g := scaledKernel k L J
  let T := bandLength L
  let b := fun y => a y x
  let m := fun y => bandMass W (p x) (n x) (b y)
  let Z := fun y => svProj (gapBaseNormal S x x) (bandZ S W θ (bandHit p n a y x))
  let Y := fun y => bandRaise x (bandHeightForm p a x y)
  obtain ⟨hpx,_,_,_,_,_,_,hi₀,_,ha,hzero,hc,_⟩ := hf
  have hinj : Set.InjOn b s :=
    fun y hy z hz h' => (ha y hy).symm.trans (h'.trans (ha z hz))
  have hm : ∀ y ∈ s, 0 < m y := fun y hy => hw _ (hc y hy).2.2.2
  have hg := continuous_scaledKernel hk L J
  have hg' := scaledKernel_support hsupp hJ L
  have hint : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hg')
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hd₀ : 0 < relativeCurvatureRadius S x :=
    div_pos (cappedRadius_pos hs (by positivity) hx.1.1) hr
  have hu := norm_gapBaseNormal hs hx.1.1
  have hd₁ : relativeCurvatureRadius S x ≤ 1 := (div_le_iff₀ hr).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hr]))
  have hI := band_mean_norm hg hint (fun _ h => (hg' h).2)
    ((integral_scaledKernel hJ k L).trans hone) hθ (show 0 < T from exp_pos _)
    (scaledKernel_nonneg hn hJ L) hm hi₀ hinj hzero.self_of_nhds
    (V := Z) (C := 2 * B / relativeCurvatureRadius S x) (by positivity) (by
      intro y hy
      rw [le_div_iff₀' hd₀]
      refine (mul_le_mul_of_nonneg_left (tube_proj_le hu _) hd₀.le).trans ?_
      refine (mul_le_mul_of_nonneg_right (hd' y hy) (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb _ (hc y hy).2.2.2) zero_le_two)
  obtain ⟨hD,hK⟩ := band_jump_norm hg hint (fun _ h => (hg' h).2)
    ((integral_scaledKernel hJ k L).trans hone) hθ (show 0 < T from exp_pos _)
    (scaledKernel_nonneg hn hJ L) hm hi₀ hinj hzero.self_of_nhds
    (Y := Y) (C := C / relativeCurvatureRadius S x) (by positivity)
    (fun y hy h => (le_div_iff₀' hd₀).mpr (hY y hy h))
  have hx' : x ∈ countDomain S M δ i := by
    simpa only [bandHit,bandPoint,ha 0 hi₀,hpx,zero_mul,zero_smul,add_zero] using
      (hc 0 hi₀).2.2.2
  have hrad : ‖bandR S x‖ ≤ 1 := by
    rw [band_radial_projection hs hx.1.1 hr]
    exact (tube_proj_le hu _).trans_eq (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne'])
  dsimp only [F]
  rw [heq]
  exact band_step_norm hd₀.le hc₀ hθ.le hK (hb x hx') ((le_div_iff₀' hd₀).mp hI)
    ((le_div_iff₀' hd₀).mp hD) ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans hrad) hR

end RemovableSingularityLean.Weights
