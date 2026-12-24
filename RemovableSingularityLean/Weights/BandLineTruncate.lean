/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.OrderedLine.WeightRadius
public import RemovableSingularityLean.OrderedLine.PerturbPath

/-!
# Removing the inactive normal intersections

§6. After moving the whole vertical list to
the normal, keep the same fields and masses and restrict to the
actual count window. This also handles a first crossing at the cap.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Real MeasureTheory

theorem band_line_truncate {s r : Finset ℝ} {m k : ℝ → ℝ} {θ T L J : ℝ}
    (hm : ∀ y ∈ s, 0 < m y) (hn : ∀ y ∈ r, 0 < m y)
    (hs : 0 ∈ s) (hr : 0 ∈ r) (he : ∀ y, |y| ≤ T → (y ∈ s ↔ y ∈ r))
    (hθ : 0 < θ) (hT : 0 < T) (hk : Continuous k)
    (hsub : Function.support k ⊆ Set.Icc (L-J) (L+J)) (V Y : ℝ → E3) :
    logAverage hm hs hθ (WithTop.coe_pos.mpr hT) hk hsub =
      logAverage hn hr hθ (WithTop.coe_pos.mpr hT) hk hsub ∧
    interiorAverage s m k θ T V 0 = interiorAverage r m k θ T V 0 ∧
    edgeAverage s m k θ T (fun _ _ => Y) V 0 = edgeAverage r m k θ T (fun _ _ => Y) V 0 := by
  have H (u : Bias) (y : ℝ) (hy : entryTime 0 y u ≤ T) : y ∈ s ↔ y ∈ r :=
    he y (by simpa only [zero_sub,abs_neg] using (abs_sub_le_entryTime 0 y u).trans hy)
  have heq (u : Bias) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) :
      s.filter (fun y => 0 - (u:ℝ)*t ≤ y ∧ y ≤ 0+(1-u.val)*t) =
      r.filter (fun y => 0 - (u:ℝ)*t ≤ y ∧ y ≤ 0+(1-u.val)*t) := by
    ext y
    rw [Finset.mem_filter,Finset.mem_filter,← entryTime_le_iff _ _ _ ht]
    exact ⟨fun h => ⟨(H u y (h.2.trans ht')).mp h.1,h.2⟩,
      fun h => ⟨(H u y (h.2.trans ht')).mpr h.1,h.2⟩⟩
  have hcap (u : Bias) (v : ℝ) :
      capLength T (firstCrossing hm hs hθ u v) = capLength T (firstCrossing hn hr hθ u v) := by
    have hc (t) (ht : 0 < t) (ht' : t ≤ T) :
        firstCrossing hm hs hθ u v ≤ t ↔ firstCrossing hn hr hθ u v ≤ t := by
      rw [firstCrossing_le_iff,firstCrossing_le_iff,intervalMass,intervalMass,heq u t ht.le ht']
    rw [capLength_coe,capLength_coe]
    refine le_antisymm (le_min ?_ (min_le_right _ _)) (le_min ?_ (min_le_right _ _))
    · rcases le_total (firstCrossing hn hr hθ u v) T with h|h
      · exact (min_le_left _ _).trans ((hc _ (firstCrossing_pos hn hr hθ u v) h).mpr le_rfl)
      exact (min_le_right _ _).trans h
    rcases le_total (firstCrossing hm hs hθ u v) T with h|h
    · exact (min_le_left _ _).trans ((hc _ (firstCrossing_pos hm hs hθ u v) h).mp le_rfl)
    exact (min_le_right _ _).trans h
  have hp (u : Bias) (y) (hy : entryTime 0 y u < T) : preceding s 0 y u = preceding r 0 y u := by
    ext z
    rw [preceding,preceding,Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun h => ⟨(H u z (h.2.trans hy).le).mp h.1,h.2⟩,
      fun h => ⟨(H u z (h.2.trans hy).le).mpr h.1,h.2⟩⟩
  refine ⟨by simp only [logAverage,hcap],?_,?_⟩
  · rw [interiorAverage,interiorAverage,lengthRange_coe]
    apply congrArg (θ • ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [intervalMass,heq u t ht.1.le ht.2.le]
  unfold edgeAverage
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hf : s.filter (fun y => y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < T) =
      r.filter (fun y => y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < T) := by
    ext y
    rw [Finset.mem_filter,Finset.mem_filter,WithTop.coe_lt_coe]
    exact ⟨fun h => ⟨(H u y h.2.2.le).mp h.1,h.2⟩,fun h => ⟨(H u y h.2.2.le).mpr h.1,h.2⟩⟩
  refine Finset.sum_congr hf fun y hy => ?_
  have h := hp u y (WithTop.coe_lt_coe.mp (Finset.mem_filter.mp hy).2.2)
  simp only [entryDensity,entryMean,entryMass,h]

end RemovableSingularityLean.Weights
