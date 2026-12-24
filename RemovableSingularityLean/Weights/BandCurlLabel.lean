/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlActive
public import RemovableSingularityLean.Weights.BandTerminalSum
public import RemovableSingularityLean.Weights.BandTraceTotal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficient derivative in the curl equation

§7. Only terminal traces need the exceptional set estimate.
All exchanges strictly before the cap disappear from the actual
derivative of the bias average.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y b c : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace Matrix
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_curl_label (hS : embedded_surface S) (h : bandNeighbors S)
    (hA : 0 < A) (hB : 0 ≤ B)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      (∀ y ∈ s, y ≠ 0 →
        relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A) →
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ {J : ℝ}, 1 ≤ J →
      let L := δ (i+1)*M
      let g := scaledKernel k L J
      let T := bandLength L
      let d := relativeCurvatureRadius S x
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let m := fun z => bandMass W (p x) (n x) (a z x)
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let ν := gapBaseNormal S x x
      let P := bandCurlPair ν
      let Q := fun (_ : Bias) (_ y : ℝ) => -tubeCross ν (Y y)
      (∀ y ∈ s, y ≠ 0 → bandLabelRegular s a T y x) →
      (∀ y ∈ s, y ≠ 0 → DifferentiableAt ℝ (bandLabelAverage s W p n a g θ T y) x) ∧
        |(∑ y ∈ s with y ≠ 0, -P (Y y)
          (bandRaise x (fderiv ℝ (bandLabelAverage s W p n a g θ T y) x))) +
          edgeAverage s m g θ T Q Z 0| ≤ (C/J + ε)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x := by
  obtain ⟨K,hK,hk'⟩ := exists_scaledKernel_bound hk.continuous hs
  let C := (∫ v, |deriv k v|) * (1*A*(2*B+1+A))
  let H := 2 * 1 * A * (A+1) * (6*K)
  have hi' : 0 ≤ ∫ v, |deriv k v| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨C,H,by unfold C; positivity,by unfold H; positivity,?_⟩
  intro δ hd N ε hε
  let η := ε / (2 * A)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [band_hit_bound hS h hd N hB,band_projection hS h hd N hB hη] with M hv hz
  intro i hi x hx p n s a hf hY W θ hθ hθ' hw hreg hZ J hJ L g T d Y m Z ν P Q hr
  have ht : 0 < T := exp_pos _
  let w := fun b z => bandMass W (p z) (n z) (a b z)
  have hj := zero_lt_one.trans_le hJ
  have hg := contDiff_scaledKernel hk L J
  have hsup := scaledKernel_support hs hj L
  have hint : Integrable g := hg.continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc hsup)
  have hν := norm_gapBaseNormal hS hx.1.1
  have h₀ : 0 < ‖x‖ := hx.1.2.1
  have hd' : 0 < d := div_pos (cappedRadius_pos hS (by positivity) hx.1.1) h₀
  have hb := band_curl_active hS h₀ hf hw hreg hθ hθ' hd' hA hg hsup
    (scaledKernel_nonneg hn hj L) ((integral_scaledKernel hj k L).trans hone) ht hη hY
    (hv i hi x hx p n s a hf W θ ((abs_of_pos hθ).trans_le hθ') hZ)
    (hz i hi x hx p n s a hf W θ ((abs_of_pos hθ).trans_le hθ') hZ)
  have hterm := (band_terminal_sum hS hx hf zero_le_one (band_curl_bound hν)
    hY hA.le hw hk.continuous hs hn hJ θ hK (hk' _ _ hj)).2
  have heq : (2 * 1 * A * (A+1) / d^2) * (6*K) = H / d^2 := by unfold H; ring
  let E := fun y => if bandTerminalBias a T y x ∈ Ioo (1/4) (3/4) then
    bandTerminalTerm P Y a x s m g θ T y else 0
  have ht' : |∑ y ∈ terminalAtoms s 0 T, E y| ≤
      (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x := by
    rw [← heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hterm)
    intro y _
    unfold E
    split
    · exact le_rfl
    rw [abs_zero]
    exact abs_nonneg _
  refine ⟨fun y hy hne =>
    (band_label_average_derivative hf hw hreg hy hne hg.continuous hint θ ht
      (hr y hy hne)).2.differentiableAt,?_⟩
  rw [← band_label_pairing hf hw hreg hg.continuous hint θ ht hr P,
    band_trace_total hf ht hr w g θ P Y,band_curl_meeting h₀ hf ht m g θ ν,
    add_zero,integral_abs_deriv_scaledKernel hj hk L,
    show 2 * A * η = ε from mul_div_cancel₀ _ (by positivity)] at hb
  refine le_trans ?_ ((add_le_add hb ht').trans_eq ?_)
  · exact (show ∀ a b c : ℝ, |a+c| ≤ |a-b+c| + |b| from fun a b c => by
      have hh := abs_add_le (a-b+c) b
      rwa [show a-b+c+b = a+c by ring] at hh) _ _ _
  unfold C
  ring

end RemovableSingularityLean.Weights
