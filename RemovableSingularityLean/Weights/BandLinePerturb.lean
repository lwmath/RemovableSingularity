/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrozenPath
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving the normal labels to the vertical line

§6. Affine positions preserve the strict order even at
a change of entry order. A relative error at most one half keeps
the logarithmic speed within twice that error. Interpolate the log
masses directly, so their speeds are exactly the endpoint changes.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Real Set MeasureTheory
open scoped ContDiff

local notation "I" => Set.Icc (0:ℝ) 1

private theorem band_line_log_speed {a b ε : ℝ} (ha : a ≠ 0)
    (hε : ε ∈ Icc (0:ℝ) (1/2)) (h : |b-a| ≤ ε*|a|) :
    let f := fun t => log |a + t*(b-a)|
    DifferentiableOn ℝ f I ∧ ∀ t ∈ I, |derivWithin f I t| ≤ 2*ε := by
  intro f
  have H (t) (ht : t ∈ I) :
      HasDerivAt f ((b-a)/(a+t*(b-a))) t ∧ |a| ≤ 2*|a+t*(b-a)| := by
    have hu : |t*(b-a)| ≤ ε*|a| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h
    have hl := abs_sub_le (a+t*(b-a)) 0 (t*(b-a))
    rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_right] at hl
    have hh : |a| ≤ 2*|a+t*(b-a)| := by
      linarith only [hu,hl,mul_le_mul_of_nonneg_right hε.2 (abs_nonneg a)]
    have hn : a+t*(b-a) ≠ 0 := abs_pos.mp (by linarith only [abs_pos.mpr ha,hh])
    refine ⟨?_,hh⟩
    simpa only [f,log_abs,id_eq,one_mul] using
      (((hasDerivAt_id t).mul_const (b-a)).const_add a).log hn
  refine ⟨fun t ht => (H t ht).1.differentiableAt.differentiableWithinAt,?_⟩
  intro t ht
  obtain ⟨hd,hb⟩ := H t ht
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),abs_div,
    div_le_iff₀ (by linarith only [abs_pos.mpr ha,hb])]
  linarith only [h,mul_le_mul_of_nonneg_left hb hε.1]

variable {s : Finset ℝ} {a b m n : ℝ → ℝ} {ε : ℝ}

private theorem band_line_slide (ha : StrictMonoOn a s) (hb : StrictMonoOn b s)
    (hm : ∀ z ∈ s.image a, 0 < m z) (hn : ∀ z ∈ s.image b, 0 < n z)
    (hε : 0 ≤ ε) (hw : ∀ j ∈ s, |log (n (b j)) - log (m (a j))| ≤ ε) :
    let P := fun t j => a j + t*(b j-a j)
    (∀ t ∈ I, StrictMonoOn (P t) s) ∧
    ∃ M : ℝ → ℝ → ℝ, M 0 = m ∧ M 1 = n ∧
      (∀ t ∈ I, ∀ z ∈ s.image (P t), 0 < M t z) ∧
      ∀ j ∈ s, DifferentiableOn ℝ (fun t => log (M t (P t j))) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log (M t (P t j))) I t| ≤ 2*ε := by
  classical
  intro P
  have hs (t) (ht : t ∈ I) : StrictMonoOn (P t) s := by
    intro x hx y hy hxy
    unfold P
    rcases eq_or_lt_of_le ht.1 with h|h
    · rw [← h,zero_mul,zero_mul,add_zero,add_zero]
      exact ha hx hy hxy
    linarith only [mul_lt_mul_of_pos_left (hb hx hy hxy) h,
      mul_le_mul_of_nonneg_left (ha hx hy hxy).le (sub_nonneg.mpr ht.2)]
  let d := fun j => log (n (b j)) - log (m (a j))
  let L := fun t j => log (m (a j)) + t*d j
  let M := fun (t z : ℝ) => if t = 0 then m z else if t = 1 then n z else
    exp (L t (Function.invFunOn (P t) (s : Set ℝ) z))
  have hsub (x y : ℝ) : x+(y-x) = y := by ring
  have he (j) (hj : j ∈ s) (t) (ht : t ∈ I) : M t (P t j) = exp (L t j) := by
    by_cases h : t = 0
    · subst t
      simp only [M,P,L,ite_true,zero_mul,add_zero,exp_log (hm _ (Finset.mem_image_of_mem a hj))]
    by_cases h' : t = 1
    · subst t
      simp only [M,P,L,d,ite_eq_right h,ite_true,one_mul,hsub,
        exp_log (hn _ (Finset.mem_image_of_mem b hj))]
    unfold M
    rw [ite_eq_right h,ite_eq_right h',(hs t ht).injOn.leftInvOn_invFunOn hj]
  refine ⟨hs,M,by funext z; simp [M],by funext z; simp [M],?_,?_⟩
  · intro t ht z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    rw [he j hj t ht]
    exact exp_pos _
  intro j hj
  have heq : EqOn (fun t => log (M t (P t j))) (fun t => L t j) I :=
    fun t ht => (congrArg log (he j hj t ht)).trans (log_exp _)
  have hd (t : ℝ) : HasDerivAt (fun t => L t j) (d j) t := by
    simpa only [L,id_eq,one_mul] using
      ((hasDerivAt_id t).mul_const (d j)).const_add (log (m (a j)))
  refine ⟨DifferentiableOn.congr (f := fun t => L t j)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) heq,?_⟩
  intro t ht
  rw [derivWithin_congr heq (heq ht),
    (hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact (hw j hj).trans (by linarith only [hε])

/-- The ordered-line bounds applied to the two entire lists, with both fields fixed on
the labels and normalized by their respective bounds. -/
theorem band_line_perturb {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Finset ℝ} {a b m n : ℝ → ℝ} {i ε θ J T : ℝ},
      ∀ (hi : i ∈ s), StrictMonoOn a s → StrictMonoOn b s →
      ∀ (hm : ∀ z ∈ s.image a, 0 < m z) (hn : ∀ z ∈ s.image b, 0 < n z),
      ε ∈ Icc (0:ℝ) (1/2) →
      (∀ j ∈ s, |log (n (b j)) - log (m (a j))| ≤ ε) →
      (∀ j ∈ s, j ≠ i → |(b j-b i)-(a j-a i)| ≤ ε*|a j-a i|) →
      ∀ (V Y : ℝ → E3), (∀ j ∈ s, ‖V j‖ ≤ 1) → (∀ j ∈ s, j ≠ i → ‖Y j‖ ≤ 1) →
      ∀ (hθ : 0 < θ), θ ≤ 1 → ∀ (hJ : 1 ≤ J) (hT : 0 < T) (L : ℝ),
      let g := scaledKernel k L J
      let F := fun (f w : ℝ → ℝ) (hw : ∀ z ∈ s.image f, 0 < w z) =>
        logAverage hw (Finset.mem_image_of_mem f hi) hθ (WithTop.coe_pos.mpr hT)
          (continuous_scaledKernel hk.continuous L J) (scaledKernel_support hs (zero_lt_one.trans_le hJ) L)
      let Z := fun (f : ℝ → ℝ) => V ∘ Function.invFunOn f (s : Set ℝ)
      let R := fun (f : ℝ → ℝ) => Y ∘ Function.invFunOn f (s : Set ℝ)
      let H := fun f w => interiorAverage (s.image f) w g θ T (Z f) (f i)
      let B := fun f w => edgeAverage (s.image f) w g θ T (fun _ _ => R f) (Z f) (f i)
      |F a m hm - F b n hn| ≤ C*ε ∧ ‖H a m - H b n‖ ≤ C*ε ∧
        |B a m - B b n| ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := perturb_path hk hs hk₀ hone
  refine ⟨C*2,by positivity,?_⟩
  intro s a b m n i ε θ J T hi ha hb hm hn hε hw hd V Y hv hy hθ hθ' hJ hT L g F Z R H B
  let P := fun (t j : ℝ) => a j + t*(b j-a j)
  obtain ⟨hp,M,hm₀,hm₁,hM,hlog⟩ := band_line_slide ha hb hm hn hε.1 hw
  have hp₀ : P 0 = a := by ext j; simp [P]
  have hp₁ : P 1 = b := by ext j; unfold P; ring
  have hinj (t) (ht : t ∈ I) : InjOn (P t) s := (hp t ht).injOn
  have hor (t) (ht : t ∈ I) (r) (hr : r ∈ I) (j) (hj : j ∈ s) (l) (hl : l ∈ s) :
      P t j < P t l ↔ P r j < P r l :=
    ((hp t ht).lt_iff_lt hj hl).trans ((hp r hr).lt_iff_lt hj hl).symm
  have hd' (j) (hj : j ∈ s) (hne : j ≠ i) :
      DifferentiableOn ℝ (fun t => log |P t j - P t i|) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log |P t j - P t i|) I t| ≤ 2*ε := by
    have he (t : ℝ) : P t j-P t i = a j-a i + t*((b j-b i)-(a j-a i)) := by unfold P; ring
    simp only [he]
    exact band_line_log_speed (sub_ne_zero.mpr (fun e => hne (ha.injOn hj hi e))) hε (hd j hj hne)
  have hz (t) (ht : t ∈ I) (j) (hj : j ∈ s) : Z (P t) (P t j) = V j :=
    congrArg V ((hinj t ht).leftInvOn_invFunOn hj)
  have hr (t) (ht : t ∈ I) (j) (hj : j ∈ s) : R (P t) (P t j) = Y j :=
    congrArg Y ((hinj t ht).leftInvOn_invFunOn hj)
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  obtain ⟨hF,hH,_,hB,_⟩ := h (V := fun t => Z (P t)) (Y := fun t => R (P t))
    (convex_Icc 0 1) hi hinj hM hor (mul_nonneg (by norm_num) hε.1) hlog hd'
    (fun t ht j hj => (congrArg norm (hz t ht j hj)).trans_le (hv j hj))
    (fun t ht r hr j hj => (hz t ht j hj).trans (hz r hr j hj).symm)
    (fun t ht j hj hne => (congrArg norm (hr t ht j hj)).trans_le (hy j hj hne))
    (fun t ht r h' j hj _ => (hr t ht j hj).trans (hr r h' j hj).symm)
    hθ hθ' hJ hT L 0 z 1 o
  have hboth : |F (P 0) (M 0) (hM 0 z) - F (P 1) (M 1) (hM 1 o)| ≤ C*2*ε ∧
      ‖H (P 0) (M 0) - H (P 1) (M 1)‖ ≤ C*2*ε ∧
      |B (P 0) (M 0) - B (P 1) (M 1)| ≤ C*2*ε := by
    rw [mul_assoc]
    simp only [zero_sub,abs_neg,abs_one,mul_one] at hF hH hB
    exact ⟨hF,hH,hB⟩
  simpa only [hp₀,hp₁,hm₀,hm₁] using hboth

end RemovableSingularityLean.Weights
