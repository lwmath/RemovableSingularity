/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentFieldEnergy
public import RemovableSingularityLean.Weights.BandIterate
public import RemovableSingularityLean.Weights.BandProjectedRec
public import RemovableSingularityLean.Weights.BandTerminalSupport
import RemovableSingularityLean.Weights.BandAveragedCoefficients
import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The projected gradient in the common norm

§6 and §7. Read the three averages from the
same recentered frame as the global edge equation. Keep the terminal
part on its exceptional set and the projection error on the full core.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real Metric LocalGeometry OneSidedCurvature InnerProductSpace OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

private theorem band_moment_z_error {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} {K θ u d e : ℝ} {R V : E3}
    {B : Set E3} {x : E3} (hp : ‖P‖ ≤ K) (hθ : θ ∈ Ioc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hz : x ∉ B → u = 0)
    (hd : d ∈ Ioc (0:ℝ) 1) (hr : ‖R‖ ≤ 1) (hv : d*‖V‖ ≤ e) :
    let D := (θ*u) • R + V
    P D D ≤ 2*K*(e^2*d^(-2:ℝ) + B.indicator (fun _ => d^(-2:ℝ)) x) := by
  intro D
  have hK := (norm_nonneg P).trans hp
  have h₀ := hd.1
  have h₁ : ‖(θ*u) • R‖^2 ≤ B.indicator (fun _ => d^(-2:ℝ)) x := by
    by_cases h : x ∈ B
    · rw [indicator_of_mem h,rpow_neg h₀.le,rpow_two]
      have h' : ‖(θ*u) • R‖ ≤ 1 := by
        rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hθ.1.le hu.1)]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          ((mul_le_of_le_one_left hu.1 hθ.2).trans hu.2)).trans hr
      exact (pow_le_one₀ (norm_nonneg _) h').trans
        ((one_le_inv₀ (by positivity)).mpr (pow_le_one₀ h₀.le hd.2))
    simp [h,hz h]
  have h₂ : ‖V‖^2 ≤ e^2*d^(-2:ℝ) := by
    rw [rpow_neg h₀.le,rpow_two,← div_eq_mul_inv,← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' h₀).mpr hv) _
  have h₃ : ‖D‖^2 ≤ 2*(e^2*d^(-2:ℝ) + B.indicator (fun _ => d^(-2:ℝ)) x) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    linarith only [h₁,h₂,sq_nonneg (‖(θ*u) • R‖ - ‖V‖)]
  have h₄ : P D D ≤ K * ‖D‖^2 := by
    rw [sq,← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact ((P D).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _))
  exact h₄.trans ((mul_le_mul_of_nonneg_left h₃ hK).trans_eq (by ring))

theorem band_moment_z_point {S : Set E3} {δ : ℕ → ℝ} {k : ℝ → ℝ} {B e J : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (h : bandNeighbors S)
    (hd : ∀ i, 0 < δ i) (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4)
    (N : ℕ) (hB : 0 ≤ B) (he : 0 < e)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {α ε c : ℝ},
    let W := bandIterate S α ε M δ k J c
    let θ := bandExponent α c
    let L := δ (i+1)*M
    let g := scaledKernel k L J
    let T := bandLength L
    let I := countDomain S M δ (i+1)
    let Z := fun l => bandZ S (W l) (θ l)
    let E := bandExceptional S (W i) (θ i) L J
    let d := relativeCurvatureRadius S
    θ i ∈ Ioc (0:ℝ) 1 →
    (∀ y ∈ countDomain S M δ i, 0 < W i y) → bandRegular E3 S (countDomain S M δ i) (W i) →
    (∀ y ∈ countDomain S M δ i, d y * ‖Z i y‖ ≤ B) →
    0 < countNormalizer (countCore S M δ (i+1)) (W i) (countPhi S (W i) k (θ i) L J) c →
    ∀ x ∈ I, ∀ (F : E3 → E3 → ℝ) (K : ℝ) (H A : E3) (q : ℝ),
    let ν := gapBaseNormal S x x
    let P := joP F (x,ν)
    ContDiffAt ℝ 3 (Function.uncurry F) (x,ν) →
    (∀ z t, F x (t • z) = |t| * F x z) →
    ‖P‖ ≤ K → (∀ v, ⟪ν,v⟫ = 0 → 0 ≤ P v v) →
    (∀ p n s a, bandFrame S M δ i x p n s a →
      let b := fun y => a y x
      let m := fun y => bandMass (W i) (p x) (n x) (b y)
      let V := fun y => svProj ν (Z i (bandHit p n a y x))
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      H = (∫ u, bandH g (θ i) s b m T V u ∂biasMeasure) ∧
      A = (∫ u, bandA g (θ i) s 0 b m T Y u ∂biasMeasure) ∧
      q = (∫ u, bandA g (θ i) s 0 b m T (fun y => P (Y y) (Y y)) u ∂biasMeasure)) →
      (∀ v, 0 ≤ P v v) ∧ P A A ≤ q ∧
      ∃ D : E3, Z (i+1) x = Z i x - c • H + (c*θ i) • A + c • D ∧
        P D D ≤ 2*K*(e^2*d x^(-2:ℝ) + E.indicator (fun _ => d x^(-2:ℝ)) x) := by
  filter_upwards [band_projected_rec hs h hd N hB he hk hsupp hn hone hJ,
    band_frame hs hp h hd hstep N] with M hrec hframe
  intro i hi α ε c W θ L g T I Z E d hθ hw hreg hZ hnorm x hx F K H A q ν P hg hh hK hP hval
  obtain ⟨p,n,s,a,hf⟩ := hframe i hi x hx
  obtain ⟨hH,hA,hq⟩ := hval p n s a hf
  obtain ⟨V,hV,hv⟩ := hrec i hi x hx p n s a hf (W i) (θ i) hθ.1 hθ.2 hZ hw hreg _ c hnorm
  let b := fun y => a y x
  let m := fun y => bandMass (W i) (p x) (n x) (b y)
  let u := ∫ t, bandTerminal g (θ i) s b m T t ∂biasMeasure
  have h₀ : 0 < ‖x‖ := hx.1.2.1
  have hν := norm_gapBaseNormal hs hx.1.1
  have hgc := continuous_scaledKernel hk L J
  have hgs := scaledKernel_support hsupp hJ L
  have hgi : Integrable g :=
    hgc.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hgs)
  have hgu : Function.support g ⊆ Iic (L+J) := fun _ h' => (hgs h').2
  have hg1 : ∫ v, g v = 1 := (integral_scaledKernel hJ k L).trans hone
  have hT : 0 < T := Real.exp_pos _
  have hg0 := scaledKernel_nonneg hn hJ L
  have hu : u ∈ Icc (0:ℝ) 1 := by
    obtain ⟨_,_,_,_,_,_,_,hi₀,_,ha,hzero,hc,_⟩ := hf
    have hm : ∀ y ∈ s, 0 < m y := fun y hy => hw _ (hc y hy).2.2.2
    have hinj : Set.InjOn b s :=
      fun y hy z hz h' => (ha y hy).symm.trans (h'.trans (ha z hz))
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := band_averaged_coefficients hgc hgi hgu hg1 hθ.1 hT
      hg0 hm hi₀ hinj hzero.self_of_nhds
    constructor <;> unfold u <;> linarith only [h₁,h₂,h₃,h₄]
  have hz (hnx : x ∉ E) : u = 0 := (band_terminal_support hf hsupp hJ hw hnx).1
  refine ⟨fun v => (hP _ (tube_proj_tangent hν v)).trans_eq (band_tangent_pair hg hh v v),
    ?_,(θ i*u) • bandR S x + V,?_,?_⟩
  · have h' := (band_moment_field_energy (F := F) (q := 0) hf h₀ hw hgc hgi hgu hg1
      hθ.1 hT hg0 h₀ (le_refl 0) (by simp) (le_refl 0) 0 (‖x‖⁻¹ • svProj ν A) hg hh hν hP
      (by rw [smul_inv_smul₀ h₀.ne',hA])).2.1
    rw [smul_inv_smul₀ h₀.ne',band_tangent_pair hg hh,div_self h₀.ne',one_pow,one_mul] at h'
    exact h'.trans_eq hq.symm
  · change bandZ S (W (i+1)) (bandExponent α c (i+1)) x = _
    rw [band_exponent_step,hH,hA]
    refine hv.trans ?_
    change Z i x - c • _ + (c*θ i) • _ + (c*θ i*u) • bandR S x + c • V = _
    module
  have hd' : d x ∈ Ioc (0:ℝ) 1 := ⟨div_pos (cappedRadius_pos hs (by positivity) hx.1.1) h₀,
    (div_le_iff₀ h₀).mpr ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans
      (by linarith only [h₀]))⟩
  have hr : ‖bandR S x‖ ≤ 1 := by
    rw [band_radial_projection hs hx.1.1 h₀]
    exact (tube_proj_le hν _).trans_eq (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h₀.ne'])
  exact band_moment_z_error hK hθ hu hz hd' hr hV

end RemovableSingularityLean.Weights