/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeJet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Uniform derivative of the first variation density in position and normal

§4. The affine height model is jointly smooth in its
parameters and the evaluation point. Differentiate the model in the
spatial variable to form the density. A second partial derivative,
this time in the position-normal pair, is continuous on the compact
range of admissible data.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric NormedSpace InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Data" => (E3 × (E3 →L[ℝ] E3)) × (E3 × E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : E3 → E3 → ℝ} {l : ℝ}

private theorem tube_jet_partial {P Q V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : P × Q → V} {q : P × Q} {j : ℕ}
    (hg : ContDiffAt ℝ (j + 1) G q) :
    ContDiffAt ℝ j (fun p : P × Q => D (fun z => G (p.1,z)) p.2) q := by
  have hc : ContDiffAt ℝ (j + 1)
      (Function.uncurry (fun p : P × Q => fun z => G (p.1,z))) (q,q.2) :=
    hg.comp (f := fun z : (P × Q) × Q => (z.1.1,z.2)) (q,q.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hc.fderiv contDiffAt_snd le_rfl

/-- The generating field is C² jointly in position and the nonzero
ambient height gradient. -/
theorem tube_generator_smooth {x v : E3} (hv : v ≠ 0) (hp : F x (normalize v) ≠ 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,normalize v)) :
    ContDiffAt ℝ 2 (Function.uncurry (tubeGenerator F)) (x,v) := by
  have hv' : ContDiffAt ℝ 2 (fun p : E3 × E3 => p.2) (x,v) := contDiffAt_snd
  have hnorm := hv'.norm ℝ hv
  have hn : ContDiffAt ℝ 2 (fun p : E3 × E3 => (p.1,normalize p.2)) (x,v) :=
    contDiffAt_fst.prodMk ((hnorm.inv (norm_ne_zero_iff.mpr hv)).smul hv')
  have ha : ContDiffAt ℝ 2 (fun p : E3 × E3 => gradient (F p.1) p.2) (x,normalize v) :=
    (toDual ℝ E3).symm.contDiff.contDiffAt.comp _ (tube_jet_partial (j := 2) hg)
  have hc := (hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp (x,v) hn
  have hb := ha.comp (x,v) hn
  exact (hnorm.div hc hp).smul hb

private theorem tube_affine_smooth {q : Data}
    (hg : ContDiffAt ℝ 2 (Function.uncurry (tubeGenerator F)) (q.2.1,q.1.1)) :
    ContDiffAt ℝ 2 (Function.uncurry (fun t : Data => fun y =>
      tubeGenerator F y (t.1.1 + t.1.2 (y - t.2.1)))) (q,q.2.1) := by
  let A := fun p : Data × E3 => (p.2, p.1.1.1 + p.1.1.2 (p.2 - p.1.2.1))
  have ha : ContDiffAt ℝ 2 A (q,q.2.1) :=
    contDiffAt_snd.prodMk (contDiffAt_fst.fst.fst.add
      (contDiffAt_fst.fst.snd.clm_apply (contDiffAt_snd.sub contDiffAt_fst.snd.fst)))
  have he : A (q,q.2.1) = (q.2.1,q.1.1) := by
    simp only [A, sub_self, map_zero, add_zero]
  rw [← he] at hg
  exact hg.comp (q,q.2.1) ha

private theorem tube_jet_joint {q : Data} (hf : ContDiffAt ℝ 2 (Function.uncurry F) q.2)
    (hg : ContDiffAt ℝ 2 (Function.uncurry (tubeGenerator F)) (q.2.1,q.1.1)) :
    ContDiffAt ℝ 1 (fun t : Data => tubeJet F t.1.1 t.1.2 t.2) q := by
  let Y := fun t : Data => fun y => tubeGenerator F y (t.1.1 + t.1.2 (y - t.2.1))
  have hy : ContDiffAt ℝ 2 (Function.uncurry Y) (q,q.2.1) := tube_affine_smooth hg
  have hx : ContDiffAt ℝ 1 (fun t : Data => t.2.1) q := contDiffAt_snd.fst
  have hn : ContDiffAt ℝ 1 (fun t : Data => t.2.2) q := contDiffAt_snd.snd
  have hY : ContDiffAt ℝ 1 (fun t : Data => Y t t.2.1) q :=
    (hy.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (f := fun t : Data => (t,t.2.1)) q (contDiffAt_id.prodMk hx)
  have hdY := hy.fderiv hx (by norm_num)
  have hg₁ : ContDiffAt ℝ 2
      (Function.uncurry (fun t : Data => fun y => F y t.2.2)) (q,q.2.1) :=
    hf.comp (f := fun p : Data × E3 => (p.2,p.1.2.2)) (q,q.2.1)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd)
  have hg₂ : ContDiffAt ℝ 2
      (Function.uncurry (fun t : Data => F t.2.1)) (q,q.2.2) :=
    hf.comp (f := fun p : Data × E3 => (p.1.2.1,p.2)) (q,q.2.2)
      (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd)
  have hd₁ := hg₁.fderiv hx (by norm_num)
  have hd₂ := hg₂.fderiv hn (by norm_num)
  have hF : ContDiffAt ℝ 1 (fun t : Data => F t.2.1 t.2.2) q :=
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp q contDiffAt_snd
  have hsum : ContDiffAt ℝ 1 (fun t : Data => ∑ i : Fin 3,
      (F t.2.1 t.2.2 * ⟪b₃ i,D (Y t) t.2.1 (b₃ i)⟫ -
        ⟪t.2.2,D (Y t) t.2.1 (b₃ i)⟫ * D (F t.2.1) t.2.2 (b₃ i))) q := by
    refine ContDiffAt.sum fun i _ => ?_
    have hi := hdY.clm_apply (contDiffAt_const (c := b₃ i))
    exact (hF.mul (contDiffAt_const.inner ℝ hi)).sub
      ((hn.inner ℝ hi).mul (hd₂.clm_apply contDiffAt_const))
  exact (hd₁.clm_apply hY).add hsum

/-- With the height gradient and Hessian held fixed, the derivative of
the density in position and surface normal has one common bound. -/
theorem tube_jet_bound (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n)
    (hh : ∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E3, ‖v‖ ∈ Icc (1 : ℝ) 2 →
      ∀ L : E3 →L[ℝ] E3, ‖L‖ ≤ M → ∀ p : E3 × E3, p.1 ∈ K →
        ‖p.2‖ ∈ Icc (1 / 2 : ℝ) 1 →
          DifferentiableAt ℝ (tubeJet F v L) p ∧ ‖D (tubeJet F v L) p‖ ≤ C := by
  let V := closedBall (0 : E3) 2 ∩ {v : E3 | 1 ≤ ‖v‖}
  let N := closedBall (0 : E3) 1 ∩ {n : E3 | (1 / 2 : ℝ) ≤ ‖n‖}
  let T := (V ×ˢ closedBall (0 : E3 →L[ℝ] E3) M) ×ˢ (K ×ˢ N)
  have hc : IsCompact T := by
    have hv : IsCompact V :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    have hn : IsCompact N :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    exact (hv.prod (isCompact_closedBall _ _)).prod ((isCompact_closedBall _ _).prod hn)
  have hpos (x) (hx : x ∈ B) (z : E3) (hz : z ≠ 0) : 0 < F x z := by
    have h := hh x hx (normalize z) ‖z‖
    rw [norm_smul_normalize, abs_of_nonneg (norm_nonneg _)] at h
    rw [h]
    exact mul_pos (norm_pos_iff.mpr hz) (hl.trans_le (hb x hx _ (norm_normalize hz)))
  let J := fun t : Data => tubeJet F t.1.1 t.1.2 t.2
  have hj : ∀ q ∈ T, ContDiffAt ℝ 1 J q := by
    rintro ⟨⟨v,L⟩,x,n⟩ ⟨⟨⟨_,hv⟩,_⟩,hx,_,hn⟩
    have hx' : x ∈ B := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
    have hv' : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hv)
    have hu := norm_ne_zero_iff.mp ((norm_normalize hv').trans_ne one_ne_zero)
    have hn' : n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hn)
    exact tube_jet_joint ((hf x hx' n hn').of_le (by norm_num))
      (tube_generator_smooth hv' (hpos x hx' _ hu).ne' (hf x hx' _ hu))
  let A := fun t : Data => D (tubeJet F t.1.1 t.1.2) t.2
  have ha : ContinuousOn A T := by
    intro q hq
    exact (tube_jet_partial (j := 0) (hj q hq)).continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (f := A) ha
  refine ⟨max (M + 1) R, (add_pos_of_nonneg_of_pos hM zero_lt_one).trans_le
    (le_max_left _ _), ?_⟩
  intro v hv L hL p hx hn
  have hm : ((v,L),p) ∈ T :=
    ⟨⟨⟨mem_closedBall_zero_iff.mpr hv.2,hv.1⟩,mem_closedBall_zero_iff.mpr hL⟩,
      hx,mem_closedBall_zero_iff.mpr hn.2,hn.1⟩
  have hw : ContDiffAt ℝ 1 (tubeJet F v L) p :=
    (hj _ hm).comp (f := fun z => ((v,L),z)) p (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hw.differentiableAt one_ne_zero, (hR _ hm).trans (le_max_right _ _)⟩

end RemovableSingularityLean.OneSidedCurvature
