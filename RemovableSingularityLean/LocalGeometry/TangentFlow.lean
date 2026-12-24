/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentFlowBounds
import RemovableSingularityLean.LocalGeometry.GraphSegmentFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# Existence on the full velocity disk of a tangent graph

§2. On the unit time interval the phase curve stays in the closed
ball of radius equal to its initial speed. The local graph flow has a
common time window for this compact set of restart points. The resulting
family agrees locally with the C¹ flow along each compact segment.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter
open scoped Topology

section Restart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : F → F} {D : Set F} {x : F} {a b : ℝ}

/-- Join a solution to another one with its clock started at the joining point. -/
private theorem exists_integralCurveOn_join (ha : 0 ≤ a) (hb : a ≤ b) {z w : ℝ → F}
    (he : z 0 = x) (hz : IsIntegralCurveOn z (fun _ => V) (Icc 0 a))
    (hm : MapsTo z (Icc 0 a) D)
    (hw0 : w 0 = z a) (hw : IsIntegralCurveOn w (fun _ => V) (Icc 0 (b - a)))
    (hn : MapsTo w (Icc 0 (b - a)) D) :
    ∃ y : ℝ → F, y 0 = x ∧ IsIntegralCurveOn y (fun _ => V) (Icc 0 b) ∧
      MapsTo y (Icc 0 b) D := by
  let y := fun t => if t ≤ a then z t else w (t - a)
  have hl (t : ℝ) (ht : t ∈ Icc 0 a) : y t = z t := ite_eq_left ht.2
  have hr (t : ℝ) (ht : t ∈ Icc a b) : y t = w (t - a) := by
    rcases ht.1.eq_or_lt with rfl | h
    · simp only [y, le_refl, ite_true, sub_self, hw0]
    · exact ite_eq_right h.not_ge
  have hs : MapsTo (fun t => t - a) (Icc a b) (Icc 0 (b - a)) :=
    fun _ h => ⟨sub_nonneg.mpr h.1, sub_le_sub h.2 le_rfl⟩
  have dl (t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivWithinAt y (V (y t)) (Icc 0 a) t :=
    ((hz t ht).congr_of_mem hl ht).congr_deriv (congrArg V (hl t ht).symm)
  have dr (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt y (V (y t)) (Icc a b) t := by
    have d := (hw (t - a) (hs ht)).scomp t
      ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt hs
    exact (d.congr_of_mem hr ht).congr_deriv ((one_smul _ _).trans (congrArg V (hr t ht).symm))
  refine ⟨y, (hl 0 (left_mem_Icc.mpr ha)).trans he, ?_, ?_⟩
  · intro t ht
    rcases lt_trichotomy t a with h | rfl | h
    · apply (dl t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio a, Iio_mem_nhds h, fun _ hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩
    · rw [← Icc_union_Icc_eq_Icc ha hb]
      exact (dl t (right_mem_Icc.mpr ha)).union (dr t (left_mem_Icc.mpr hb))
    · apply (dr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi a, Ioi_mem_nhds h, fun _ hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩
  · intro t ht
    rcases le_total t a with h | h
    · rw [hl t ⟨ht.1, h⟩]
      exact hm ⟨ht.1, h⟩
    · rw [hr t ⟨h, ht.2⟩]
      exact hn (hs ⟨h, ht.2⟩)

/-- A uniform time window on a set containing every possible endpoint
before time one suffices to reach time one. -/
private theorem exists_integralCurveOn_of_restart {K : Set F} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ K)
    (hstep : ∀ p ∈ K, ∃ z : ℝ → F, z 0 = p ∧ IsIntegralCurveOn z (fun _ => V) (Icc 0 r) ∧
      MapsTo z (Icc 0 r) D)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ → F, z 0 = x →
      IsIntegralCurveOn z (fun _ => V) (Icc 0 t) → MapsTo z (Icc 0 t) D → z t ∈ K) :
    ∃ z : ℝ → F, z 0 = x ∧ IsIntegralCurveOn z (fun _ => V) (Icc 0 1) ∧
      MapsTo z (Icc 0 1) D := by
  have reach (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (htn : t ≤ n * r) :
      ∃ z : ℝ → F, z 0 = x ∧ IsIntegralCurveOn z (fun _ => V) (Icc 0 t) ∧
        MapsTo z (Icc 0 t) D := by
    induction n generalizing t with
    | zero =>
      obtain ⟨z, he, hz, hm⟩ := hstep x hx
      have hs : Icc 0 t ⊆ Icc 0 r := Icc_subset_Icc le_rfl (htn.trans
        (by simpa using hr.le))
      exact ⟨z, he, hz.mono hs, hm.mono_left hs⟩
    | succ n ih =>
      let a := max 0 (t - r)
      have ha : a ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one ((sub_le_self t hr.le).trans ht.2)⟩
      have hat : a ≤ t := max_le ht.1 (sub_le_self t hr.le)
      have han : a ≤ n * r := by
        rw [Nat.cast_succ, add_mul, one_mul] at htn
        exact max_le (by positivity) (sub_le_iff_le_add.mpr htn)
      obtain ⟨z, he, hz, hm⟩ := ih a ha han
      obtain ⟨w, hw0, hw, hn⟩ := hstep (z a) (hstay a ha z he hz hm)
      have hs : Icc 0 (t - a) ⊆ Icc 0 r :=
        Icc_subset_Icc le_rfl (sub_le_comm.mp (le_max_right 0 (t - r)))
      exact exists_integralCurveOn_join ha.1 hat he hz hm hw0 (hw.mono hs) (hn.mono_left hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  exact reach n 1 (right_mem_Icc.mpr zero_le_one) ((div_lt_iff₀ hr).mp hn).le

end Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {R : ℝ}

local notation "B" => ball (0 : E) R
local notation "I" => Icc (0 : ℝ) 1

/-- An initial velocity shorter than the radius reaches time one inside the graph. -/
theorem exists_tangent_graph_segment (hd : Module.finrank ℝ E = 2)
    (hu : ContDiffOn ℝ 2 u B) (h0 : fderiv ℝ u 0 = 0) {v : E} (hv : v ∈ B) :
    ∃ z : ℝ → E × E, z 0 = (0, v) ∧ IsIntegralCurveOn z (fun _ => graphSpray u) I ∧
      ∀ t ∈ I, (z t).1 ∈ B := by
  let K := closedBall (0 : E × E) ‖v‖
  let D : Set (E × E) := Prod.fst ⁻¹' B
  have hk : MapsTo Prod.fst K B := by
    intro y hy
    have h := mem_closedBall_zero_iff.mp hy
    rw [Prod.norm_def] at h
    exact mem_ball_zero_iff.mpr ((max_le_iff.mp h).1.trans_lt (mem_ball_zero_iff.mp hv))
  obtain ⟨W, M, r, Ψ, _, hKW, _, _, hMB, hr, hΨ, hsol, hstay, _⟩ :=
    exists_local_graph_flow hd isOpen_ball hu (isCompact_closedBall _ _) hk
  have hx : ((0 : E), v) ∈ K :=
    mem_closedBall_zero_iff.mpr (by simp only [Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg v), le_refl])
  have hstep (p : E × E) (hp : p ∈ K) :
      ∃ z : ℝ → E × E, z 0 = p ∧ IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 r) ∧
        MapsTo z (Icc 0 r) D := by
    have hs : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc (neg_nonpos.mpr hr.le) le_rfl
    exact ⟨fun t => Ψ t p, hΨ p (hKW hp), (hsol p (hKW hp)).mono hs,
      fun _ ht => hMB (hstay p (hKW hp) (hs ht))⟩
  have hend (t : ℝ) (ht : t ∈ I) (z : ℝ → E × E) (he : z 0 = (0, v))
      (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 t))
      (hm : MapsTo z (Icc 0 t) D) : z t ∈ K := by
    obtain ⟨hv', hp⟩ := tangent_graph_flow_bounds isOpen_ball hu h0 he hz
      (fun _ h => hm h) (right_mem_Icc.mpr ht.1)
    apply mem_closedBall_zero_iff.mpr
    rw [Prod.norm_def]
    exact max_le (hp.trans (mul_le_of_le_one_right (norm_nonneg _) ht.2)) hv'
  obtain ⟨z, he, hz, hm⟩ := exists_integralCurveOn_of_restart hr hx hstep hend
  exact ⟨z, he, hz, fun _ h => hm h⟩

/-- Joint C¹ regularity on the full product domain for any such choice of trajectories. -/
theorem contDiffOn_tangent_graph_flow (hd : Module.finrank ℝ E = 2)
    (hu : ContDiffOn ℝ 2 u B) {z : E → ℝ → E × E}
    (hz : ∀ v ∈ B, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
      ∀ t ∈ I, (z v t).1 ∈ B) :
    ContDiffOn ℝ 1 (Function.uncurry z) (B ×ˢ I) := by
  rintro ⟨v, t⟩ ⟨hv, ht⟩
  obtain ⟨he, hsol, hm⟩ := hz v hv
  have hI : uIcc (0 : ℝ) 1 = I := uIcc_of_le zero_le_one
  obtain ⟨A, N, W, r, n, Ψ, P, Z, hA, hs, hN, hx, _, _, _, _, _, h0, _, hΦ, hstay, hc, _⟩ :=
    exists_graph_segment_flow (T := 1) (z := z v) hd isOpen_ball hu
      (by rw [hI]; exact hsol) (by rw [hI]; exact hm)
  rw [hI] at hs
  rw [he] at hx
  let Φ := fun (s : ℝ) (p : E × E) => (Ψ (s / n))^[n] p
  let f := fun y : E × ℝ => (y.2, ((0 : E), y.1))
  have hf : ContDiff ℝ 1 f := contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)
  have ha : f (v, t) ∈ A ×ˢ N := ⟨hs ht, hx⟩
  have hreg : ContDiffAt ℝ 1 (Function.uncurry Φ ∘ f) (v, t) :=
    (hc.contDiffAt ((hA.prod hN).mem_nhds ha)).comp _ hf.contDiffAt
  refine hreg.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨hv, ht⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hf.continuous.continuousAt
      ((hA.prod hN).mem_nhds ha))] with y hy hfy
  have hyN : ((0 : E), y.1) ∈ N := hfy.2
  obtain ⟨he', hsol', hm'⟩ := hz y.1 hy.1
  exact eqOn_graph_integralCurve hd isOpen_ball hu (convex_Icc 0 1) hsol'
    ((hΦ _ hyN).mono hs) hm' (fun s h => hstay s (hs h) _ hyN)
    (left_mem_Icc.mpr zero_le_one) (he'.trans (h0 _ hyN).symm) hy.2

/-- A single family on the open velocity disk whose endpoint map is C¹. -/
theorem exists_tangent_graph_flow (hd : Module.finrank ℝ E = 2)
    (hu : ContDiffOn ℝ 2 u B) (h0 : fderiv ℝ u 0 = 0) :
    ∃ z : E → ℝ → E × E,
      (∀ v ∈ B, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
        ∀ t ∈ I, (z v t).1 ∈ B) ∧
      ContDiffOn ℝ 1 (fun v => (z v 1).1) B := by
  choose! z he hsol hm using fun v hv => exists_tangent_graph_segment hd hu h0 (v := v) hv
  have hz := fun v hv => And.intro (he v hv) (And.intro (hsol v hv) (hm v hv))
  have hc := contDiffOn_tangent_graph_flow hd hu hz
  have hf : ContDiff ℝ 1 (fun v : E => (v, (1 : ℝ))) := contDiff_id.prodMk contDiff_const
  exact ⟨z, hz, (hc.comp hf.contDiffOn (fun _ hv => ⟨hv, right_mem_Icc.mpr zero_le_one⟩)).fst⟩

end RemovableSingularityLean.LocalGeometry
