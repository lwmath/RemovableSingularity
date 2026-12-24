/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeJetModelEq
public import RemovableSingularityLean.OneSidedCurvature.TubeChordJet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Comparing the density at the two ends of the chord

§4. The model is Lipschitz on one compact set of admissible
data. The reference jet moves in position only, whereas the surface
jet moves in both variables. Both differences use the same bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology NormedSpace InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "W" => E3 × E3
local notation "G₁" => W →L[ℝ] ℝ
local notation "Jet" => E3 × G₁ × (W →L[ℝ] G₁)
local notation "Point" => E3 × ℝ × G₁
local notation "Data" => (E3 × (E3 →L[ℝ] E3)) × Jet × Jet
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)

private theorem tube_jet_lip_compact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : Set X} {f : X → ℝ} (hc : IsCompact T) (h : ∀ p ∈ T, ContDiffAt ℝ 1 f p) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ T, ∀ q ∈ T, |f p - f q| ≤ C * ‖p - q‖ := by
  have ht : LocallyLipschitzOn T f := by
    intro p hp
    obtain ⟨C,V,hV,hC⟩ := (h p hp).exists_lipschitzOnWith
    exact ⟨C,V,mem_nhdsWithin_of_mem_nhds hV,hC⟩
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc ht
  refine ⟨C + 1,by positivity,?_⟩
  intro p hp q hq
  rw [← Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm]
  exact (hC.dist_le_mul p hp q hq).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

private theorem tube_jet_model_lip {l : ℝ} (hl : 0 < l) (M R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : Data,
      ‖p‖ ≤ M + R + 2 → 1 ≤ ‖p.1.1‖ → l ≤ p.2.1.2.1 (0,p.2.1.1) →
      ‖q‖ ≤ M + R + 2 → 1 ≤ ‖q.1.1‖ → l ≤ q.2.1.2.1 (0,q.2.1.1) →
      |tubeJetModel p - tubeJetModel q| ≤ C * ‖p - q‖ := by
  let : ProperSpace G₁ := FiniteDimensional.proper ℝ G₁
  let : ProperSpace (W →L[ℝ] G₁) := FiniteDimensional.proper ℝ (W →L[ℝ] G₁)
  let : ProperSpace Jet := inferInstance
  let T := closedBall (0 : Data) (M + R + 2) ∩
    {p : Data | 1 ≤ ‖p.1.1‖ ∧ l ≤ p.2.1.2.1 (0,p.2.1.1)}
  have hc : IsCompact T := by
    refine (isCompact_closedBall _ _).inter_right ?_
    have hg : Continuous (fun p : Data => p.2.1.2.1) := continuous_snd.fst.snd.fst
    have hv : Continuous (fun p : Data => ‖p.1.1‖) := continuous_fst.fst.norm
    exact (isClosed_le continuous_const hv).inter (isClosed_le continuous_const
      (hg.clm_apply ((continuous_const (y := (0 : E3))).prodMk continuous_snd.fst.fst)))
  obtain ⟨C,hC,h⟩ := tube_jet_lip_compact (T := T) (f := tubeJetModel) hc (fun p hp =>
    tube_jet_model_smooth (norm_pos_iff.mp (zero_lt_one.trans_le hp.2.1))
      (hl.trans_le hp.2.2).ne')
  refine ⟨C,hC,?_⟩
  intro p q hp hv hb hq hw hd
  have hm (r : Data) : dist r 0 = ‖r‖ := dist_zero_right r
  refine h p ⟨?_,hv,hb⟩ q ⟨?_,hw,hd⟩
  · simpa only [mem_closedBall, hm] using hp
  · simpa only [mem_closedBall, hm] using hq

theorem tube_jet_compare_uniform {l M R : ℝ} (hl : 0 < l) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n) →
      (∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) →
      (∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) →
      tubeChordBounds F R →
    ∀ {v : E3} {L : E3 →L[ℝ] E3} {x y n N : E3}, ‖v‖ ∈ Icc (1 : ℝ) 2 →
      ‖L‖ ≤ M → x ∈ K → y ∈ K → ‖n‖ = 1 → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ →
        |tubeJet F v L (x,n) - tubeJet F v L (y,N)| ≤ C * max ‖x - y‖ ‖n - N‖ := by
  obtain ⟨C,hC,h⟩ := tube_jet_model_lip hl M R
  refine ⟨C * (max 1 R * 2),by positivity,?_⟩
  intro F hb hh hf hjet v L x y n N hv hL hx hy hn hN ha
  let J := Function.uncurry F
  let T := fun z a => (a,D J (z,a),D (D J) (z,a))
  let r := normalize v
  let P := fun z a => ((v,L),T z r,T z a)
  have hv₀ := norm_pos_iff.mp (zero_lt_one.trans_le hv.1)
  have hr : ‖r‖ = 1 := norm_normalize hv₀
  have hB : K ⊆ B := closedBall_subset_ball (by norm_num)
  have hu {z a : E3} (hz : z ∈ K) (ha' : ‖a‖ = 1) :=
    hf z (hB hz) a (norm_ne_zero_iff.mp (ha'.trans_ne one_ne_zero))
  have hp {z a : E3} (hz : z ∈ K) (ha' : ‖a‖ = 1) : ‖T z a‖ ≤ M + R + 2 := by
    obtain ⟨h₁,h₂,_⟩ := hjet z hz a (by rw [ha']; constructor <;> norm_num)
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le (by change ‖a‖ ≤ _; linarith) (max_le (by change ‖D J (z,a)‖ ≤ _; linarith)
      (by change ‖D (D J) (z,a)‖ ≤ _; linarith))
  have hdata {z a : E3} (hz : z ∈ K) (ha' : ‖a‖ = 1) : ‖P z a‖ ≤ M + R + 2 := by
    have hu' : ‖(v,L)‖ ≤ M + R + 2 := by
      rw [Prod.norm_def]
      exact max_le (by change ‖v‖ ≤ _; linarith [hv.2]) (by change ‖L‖ ≤ _; linarith)
    rw [Prod.norm_def]
    exact max_le hu' (by rw [Prod.norm_def]; exact max_le (hp hz hr) (hp hz ha'))
  have hlo {z : E3} (hz : z ∈ K) : l ≤ D J (z,r) (0,r) :=
    (hb z (hB hz) r hr).trans_eq (tube_jet_euler (hu hz hr) (hh z (hB hz))).symm
  have he {z a : E3} (hz : z ∈ K) (ha' : ‖a‖ = 1) :
      tubeJet F v L (z,a) = tubeJetModel (P z a) :=
    tube_jet_model_eq hv₀ L (hh z (hB hz)) (hu hz ha') (hu hz hr)
      (hl.trans_le (hb z (hB hz) r hr)).ne'
  have step {a b : E3} (ha' : ‖a‖ = 1) (hb' : ‖b‖ = 1) (hal : 0 ≤ ⟪a,b⟫)
      (hd : ‖a - b‖ ≤ ‖n - N‖) :
      ‖T x a - T y b‖ ≤ max 1 R * 2 * max ‖x - y‖ ‖n - N‖ := by
    rw [mul_assoc]
    refine (tube_chord_jet hR hf hjet hx hy ha' hb' hal).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (hd.trans (le_max_right _ _))
  rw [he hx hn,he hy hN,mul_assoc]
  refine (h _ _ (hdata hx hn) hv.1 (hlo hx) (hdata hy hN) hv.1 (hlo hy)).trans
    (mul_le_mul_of_nonneg_left ?_ hC.le)
  change ‖((v,L) - (v,L),T x r - T y r,T x n - T y N)‖ ≤ _
  rw [Prod.norm_def,sub_self,norm_zero,Prod.norm_def]
  exact max_le (by positivity) (max_le
    (step hr hr (by rw [real_inner_self_eq_norm_sq]; positivity) (by simp))
    (step hn hN ha le_rfl))

end RemovableSingularityLean.OneSidedCurvature
