/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLinePerturb
public import RemovableSingularityLean.Weights.BandLineTruncate
import RemovableSingularityLean.Weights.BandEdgeDifference
import RemovableSingularityLean.OrderedLine.WeightInteriorMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing one vertical atom with the normal count

§6. After moving the whole list, truncate to the normal
count and change the second field only there. No estimate on the
variation of that field is needed at an inactive normal label.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Real MeasureTheory
open scoped ContDiff

private theorem band_line_change {s : Finset ℝ} {m k : ℝ → ℝ} {θ T L J ε : ℝ}
    (hm : ∀ y ∈ s, 0 < m y) (hx : (0 : ℝ) ∈ s)
    (hθ : 0 < θ) (ht : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L-J) (L+J)) (hn : ∀ v, 0 ≤ k v)
    (hone : ∫ v, k v = 1) (hε : 0 < ε) {Y V Z : ℝ → E3}
    (hy : ∀ y ∈ s, y ≠ 0 → ‖Y y‖ ≤ 1) (hz : ∀ z ∈ s, ‖V z - Z z‖ ≤ ε) :
    ‖interiorAverage s m k θ T V 0 - interiorAverage s m k θ T Z 0‖ ≤ ε ∧
    |edgeAverage s m k θ T (fun _ _ => Y) V 0 -
      edgeAverage s m k θ T (fun _ _ => Y) Z 0| ≤ 2*ε := by
  refine ⟨?_,by simpa only [mul_one] using
    band_edge_difference hm hx hθ ht hk hs hn hone zero_lt_one hε hy hz⟩
  have hT : (0 : WithTop ℝ) < T := WithTop.coe_pos.mpr ht
  rw [interiorAverage_matrix hm hx hθ hk hs,interiorAverage_matrix hm hx hθ hk hs,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left hε.le
    (sum_interiorMatrix_le_one hm hx hθ hT hk hs hn hone))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy' => ?_
  have h := interiorMatrix_nonneg hm hx hy' hθ hn (T : WithTop ℝ)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hz y hy') h

theorem band_line_compare {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s r : Finset ℝ} {a b m n : ℝ → ℝ} {i ε θ J T : ℝ},
      ∀ (hi : i ∈ s), StrictMonoOn a s → StrictMonoOn b s → b i = 0 →
      r = (s.image b).filter (fun y => |y| ≤ T) →
      ∀ (hm : ∀ z ∈ s.image a, 0 < m z) (_hn : ∀ z ∈ s.image b, 0 < n z)
        (hr : ∀ z ∈ r, 0 < n z) (hz : 0 ∈ r),
      ε ∈ Set.Ioc (0:ℝ) (1/2) →
      (∀ j ∈ s, |log (n (b j)) - log (m (a j))| ≤ ε) →
      (∀ j ∈ s, j ≠ i → |(b j-b i)-(a j-a i)| ≤ ε*|a j-a i|) →
      ∀ (V Y Z : ℝ → E3), (∀ j ∈ s, ‖V j‖ ≤ 1) → (∀ j ∈ s, j ≠ i → ‖Y j‖ ≤ 1) →
      (∀ j ∈ s, |b j| ≤ T → ‖V j-Z (b j)‖ ≤ ε) →
      ∀ (hθ : 0 < θ), θ ≤ 1 → ∀ (hJ : 1 ≤ J) (hT : 0 < T) (L : ℝ),
      let g := scaledKernel k L J
      let F := fun {A : Finset ℝ} {w : ℝ → ℝ} {x : ℝ} (hw : ∀ z ∈ A, 0 < w z) (hx : x ∈ A) =>
        logAverage hw hx hθ (WithTop.coe_pos.mpr hT)
          (continuous_scaledKernel hk.continuous L J) (scaledKernel_support hs (zero_lt_one.trans_le hJ) L)
      let v := V ∘ Function.invFunOn a (s : Set ℝ)
      let y := fun (f : ℝ → ℝ) => Y ∘ Function.invFunOn f (s : Set ℝ)
      |F hm (Finset.mem_image_of_mem a hi) - F hr hz| ≤ C*ε ∧
      ‖interiorAverage (s.image a) m g θ T v (a i) - interiorAverage r n g θ T Z 0‖ ≤ C*ε ∧
      |edgeAverage (s.image a) m g θ T (fun _ _ => y a) v (a i) -
        edgeAverage r n g θ T (fun _ _ => y b) Z 0| ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := band_line_perturb hk hs hk₀ hone
  refine ⟨C+2,by positivity,?_⟩
  intro s r a b m n i ε θ J T hi ha hb h0 he hm hn hr hz hε hw hd V Y Z hv hy hz' hθ hθ' hJ hT L g F v y
  let U := V ∘ Function.invFunOn b (s : Set ℝ)
  have hj := zero_lt_one.trans_le hJ
  have hg := continuous_scaledKernel hk.continuous L J
  have hs' := scaledKernel_support hs hj L
  have hi' : (0 : ℝ) ∈ s.image b := h0 ▸ Finset.mem_image_of_mem b hi
  have heq (z : ℝ) (ht : |z| ≤ T) : z ∈ s.image b ↔ z ∈ r := by
    rw [he,Finset.mem_filter,and_iff_left ht]
  obtain ⟨hF,hH,hB⟩ := band_line_truncate hn hr hi' hz heq hθ hT hg hs' U (y b)
  have hY (z) (h : z ∈ r) (hne : z ≠ 0) : ‖y b z‖ ≤ 1 := by
    rw [he] at h
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    rw [show y b (b l) = Y l from congrArg Y (hb.injOn.leftInvOn_invFunOn hl)]
    exact hy l hl (fun e => hne (e ▸ h0))
  have hZ (z) (h : z ∈ r) : ‖U z - Z z‖ ≤ ε := by
    rw [he] at h
    obtain ⟨h',ht⟩ := Finset.mem_filter.mp h
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h'
    rw [show U (b l) = V l from congrArg V (hb.injOn.leftInvOn_invFunOn hl)]
    exact hz' l hl ht
  obtain ⟨h₁,h₂⟩ := band_line_change hr hz hθ hT hg hs' (scaledKernel_nonneg hk₀ hj L)
    ((integral_scaledKernel hj k L).trans hone) hε.1 hY hZ
  obtain ⟨hf,hu,he'⟩ := h hi ha hb hm hn ⟨hε.1.le,hε.2⟩ hw hd V Y hv hy hθ hθ' hJ hT L
  have hf' : F hn (Finset.mem_image_of_mem b hi) = F hr hz := by
    simpa only [h0] using hF
  change ‖interiorAverage (s.image a) m g θ T v (a i) - interiorAverage (s.image b) n g θ T U (b i)‖ ≤ _ at hu
  change |edgeAverage (s.image a) m g θ T (fun _ _ => y a) v (a i) -
    edgeAverage (s.image b) n g θ T (fun _ _ => y b) U (b i)| ≤ _ at he'
  rw [h0] at hu he'
  rw [hH] at hu
  rw [hB] at he'
  refine ⟨?_,(norm_sub_le_norm_sub_add_norm_sub _ (interiorAverage r n g θ T U 0) _).trans ?_,?_⟩
  · rw [← hf']
    exact hf.trans (by linarith only [hε.1])
  · exact (add_le_add hu h₁).trans (by linarith only [hε.1])
  refine (abs_sub_le _ (edgeAverage r n g θ T (fun _ _ => y b) U 0) _).trans ?_
  exact (add_le_add he' h₂).trans (by rw [add_mul])

end RemovableSingularityLean.Weights
