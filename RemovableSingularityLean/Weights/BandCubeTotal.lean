/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeSelection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Summing the operator estimates and restoring the omitted set

§6. The charge on the faces is integrated against the
current inverse square moment. The omitted centers cost only the
mass of the discarded region in that same measure.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria
local notation "μ" => surfaceMeasure E3

theorem band_cube_total {S : Set E3} (hs : embedded_surface S)
    (p t : ℝ) (u : Fin 3 → ℝ) (s : Finset (ℤ × (Fin 3 → ℤ)))
    {B : Set E3} (hB : MeasurableSet B)
    (w X O M r : E3 → ℝ) {α β C G ε : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε) :
    let Q := bandCube p t u
    let V := {z | Q z ∈ s}
    let D := fun l => S ∩ {z | Q z = l}
    let E := fun x => ((C+2)*ε + B.indicator (fun _ => G*C) x)*r x
    let W := fun (f : E3 → ℝ) x => w x * f x
    let A := fun U f => ∫ x in U, W f x ∂μ
    let H := (C+2)*ε*A S r + G*C*A (S ∩ B) r
    let L := C*A (S \ V) r
    IntegrableOn (W X) S μ → IntegrableOn (W O) S μ → IntegrableOn (W M) S μ →
    IntegrableOn (W r) S μ →
    (∀ x ∈ S, 0 ≤ w x ∧ 0 ≤ X x ∧ 0 ≤ r x) →
    (∀ x ∈ S \ V, O x ≤ C*r x ∧ M x ≤ C*r x) →
    (∀ l ∈ s, A (D l) O ≤ α * (A (D l) X + A (D l) E) + A (D l) E ∧
      A (D l) M ≤ β * (4 * A (D l) r + A (D l) E) + A (D l) E) →
    A S O ≤ α * (A S X + H) + H + L ∧
    A S M ≤ β * (4 * A S r + H) + H + L := by
  intro Q V D E W A H L hX hO hM hr hw hb hl
  have hS := measurableSet_gap_surface hs
  have hv : MeasurableSet V := (band_cube_measurable p t u) s.measurableSet
  have hd (l) (_ : l ∈ s) : MeasurableSet (D l) :=
    hS.inter (measurableSet_eq_fun (band_cube_measurable p t u) measurable_const)
  have hdis : (s : Set (ℤ × (Fin 3 → ℤ))).PairwiseDisjoint D := by
    intro l _ k _ hne
    exact disjoint_left.mpr fun _ hl hk => hne (Eq.trans hl.2.symm hk.2)
  have heq : S ∩ V = ⋃ l ∈ s, D l := by
    ext x
    simp only [D,V,mem_inter_iff,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun h => ⟨Q x,h.2,h.1,rfl⟩,fun ⟨l,hl,hx,he⟩ => ⟨hx,he.symm ▸ hl⟩⟩
  have sum (f) (hf : IntegrableOn (W f) S μ) :
      A (S ∩ V) f = ∑ l ∈ s, A (D l) f := by
    unfold A
    rw [heq,integral_biUnion_finset s hd hdis (fun _ _ => hf.mono_set inter_subset_left)]
  have he : W E = fun x =>
      ((C+2)*ε)*W r x + G*C*(B.indicator (W r) x) := by
    funext x
    by_cases hx : x ∈ B
    · simp only [W,E,indicator_of_mem hx]
      ring
    simp only [W,E,indicator_of_notMem hx]
    ring
  have he' : IntegrableOn (W E) S μ := by
    rw [he]
    exact (hr.const_mul _).add ((hr.indicator hB).const_mul _)
  have hcost : A S E = H := by
    unfold A
    rw [he,integral_add (hr.const_mul _) ((hr.indicator hB).const_mul _),
      integral_const_mul,integral_const_mul,setIntegral_indicator hB]
  have sub (f) (hf : IntegrableOn (W f) S μ) (hn : ∀ x ∈ S, 0 ≤ f x) :
      A (S ∩ V) f ≤ A S f := by
    have hz : 0 ≤ A (S \ V) f :=
      setIntegral_nonneg (hS.diff hv) (fun x hx => mul_nonneg (hw x hx.1).1 (hn x hx.1))
    exact (le_add_of_nonneg_right hz).trans_eq (integral_inter_add_sdiff hv hf)
  have h₁ := sub X hX (fun x hx => (hw x hx).2.1)
  have h₂ := sub r hr (fun x hx => (hw x hx).2.2)
  have h₃ : A (S ∩ V) E ≤ H := by
    rw [← hcost]
    refine sub E he' fun x hx => mul_nonneg (add_nonneg (by positivity)
      (indicator_nonneg (fun _ _ => mul_nonneg hG hC) _)) (hw x hx).2.2
  have omitted (f) (hf : IntegrableOn (W f) S μ) (h : ∀ x ∈ S \ V, f x ≤ C*r x) :
      A S f ≤ A (S ∩ V) f + L := by
    rw [← show A (S ∩ V) f + A (S \ V) f = A S f from integral_inter_add_sdiff hv hf]
    refine add_le_add le_rfl ?_
    unfold L A
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hf.mono_set sdiff_subset) ((hr.mono_set sdiff_subset).const_mul C)
      (hS.diff hv) fun x hx => ?_
    exact (mul_le_mul_of_nonneg_left (h x hx) (hw x hx.1).1).trans_eq (mul_left_comm _ _ _)
  have h₄ := Finset.sum_le_sum (s := s) fun l hl' => (hl l hl').1
  have h₅ := Finset.sum_le_sum (s := s) fun l hl' => (hl l hl').2
  rw [← sum O hO,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← sum X hX,← sum E he'] at h₄
  rw [← sum M hM,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,← sum r hr,← sum E he'] at h₅
  refine ⟨(omitted O hO (fun x hx => (hb x hx).1)).trans ?_,
    (omitted M hM (fun x hx => (hb x hx).2)).trans ?_⟩
  · exact add_le_add (h₄.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add h₁ h₃) hα) h₃)) le_rfl
  exact add_le_add (h₅.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h₃) hβ) h₃)) le_rfl

end RemovableSingularityLean.Weights
