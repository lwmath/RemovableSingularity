/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMomentInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior moments from bounded mean oscillation

§2. On an interior disk the first moment and the
bound on the mean oscillation at small scales give every finite integer
moment, uniformly over the functions. In particular no uniform modulus
of continuity is needed for a family of difference quotients.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)


/-- Local moment form of the John–Nirenberg estimate in the plane.
All radii, the oscillation bound and the order precede the function. -/
theorem graph_moment_bound {r R d M : ℝ} (hr : 0 < r) (hrR : r < R) (hd : 0 < d)
    (hM : 0 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Plane → ℝ, ContinuousOn F (ball 0 R) →
      (∫ y in ball 0 R, |F y|) ≤ M → IntegrableOn F (ball 0 R) →
      (∀ x ∈ ball (0 : Plane) R, ∀ s : ℝ, 0 < s → s ≤ d → ball x s ⊆ ball 0 R →
        ∃ a : ℝ, (∫ y in ball x s, |F y - a|) ≤ M * s ^ 2) →
      (∫ y in ball 0 r, |F y| ^ n) ≤ C := by
  let s := min r (min (d / 2) ((R - r) / 4))
  have hs : 0 < s := lt_min hr (lt_min (by positivity) (by linarith))
  have hsd : 2 * s ≤ d := by
    have h : s ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hsr : r + 2 * s < R := by
    have h : s ≤ (R - r) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let Ω := closedBall (0 : Plane) (r + 2 * s)
  have hΩ : IsCompact Ω := isCompact_closedBall _ _
  have hsub : Ω ⊆ ball 0 R := closedBall_subset_ball hsr
  have hcover : closedBall (0 : Plane) r ⊆ ⋃ x ∈ closedBall (0 : Plane) r, ball x s :=
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hs⟩
  obtain ⟨u, hu, hf, he⟩ := (isCompact_closedBall (0 : Plane) r).elim_finite_subcover_image
    (fun _ _ => isOpen_ball) hcover
  let t := hf.toFinset
  have hut : (t : Set Plane) ⊆ closedBall (0 : Plane) r := by simpa [t] using hu
  have het : ball (0 : Plane) r ⊆ ⋃ x ∈ t, ball x s := by
    apply ball_subset_closedBall.trans
    simpa [t] using he
  have ht (x : Plane) (hx : x ∈ t) : closedBall x (2 * s) ⊆ Ω := by
    have := mem_closedBall.mp (hut hx)
    exact closedBall_subset_closedBall' (by linarith : 2 * s + dist x 0 ≤ r + 2 * s)
  obtain ⟨E, hE, hcent⟩ := graph_centered_moment_bound hM n
  let K := M / (2 * s) ^ 2 + M
  let L := 2 ^ (n - 1) * (E + Real.pi * K ^ n) * s ^ 2
  refine ⟨(t.card : ℝ) * L, by unfold L K; positivity, ?_⟩
  intro F hc hb hi hosc
  have hc' := hc.mono hsub
  have hΩosc (x : Plane) (b : ℝ) (hb : 0 < b) (hd : b ≤ d) (hx : closedBall x b ⊆ Ω) :
      ∃ a : ℝ, (∫ y in ball x b, |F y - a|) ≤ M * b ^ 2 :=
    hosc x (hsub (hx (mem_closedBall_self hb.le))) b hb hd
      (ball_subset_closedBall.trans (hx.trans hsub))
  have hlocal (x : Plane) (hx : x ∈ t) : (∫ y in ball x s, |F y| ^ n) ≤ L := by
    have hpos : 0 < 2 * s := by positivity
    obtain ⟨a, ha⟩ := hΩosc x _ hpos hsd (ht x hx)
    have hcs := hcent Ω d F hΩ hc' hΩosc x s a hs hsd (ht x hx) ha
    have hR : ball x (2 * s) ⊆ ball 0 R :=
      ball_subset_closedBall.trans ((ht x hx).trans hsub)
    have h0 : (∫ y in ball x (2 * s), |F y - 0|) ≤ M / (2 * s) ^ 2 * (2 * s) ^ 2 := by
      simp only [sub_zero, div_mul_cancel₀ _ (show (2 * s) ^ 2 ≠ 0 by positivity)]
      exact (setIntegral_mono_set hi.abs (ae_of_all _ (fun y => abs_nonneg _))
        (ae_of_all _ hR)).trans hb
    have ha' := graph_moment_centers hpos (hi.mono_set hR) h0 ha
    have hc'' := (hc'.mono (ht x hx)).mono (closedBall_subset_closedBall
      (by linarith : s ≤ 2 * s))
    simpa only [sub_zero] using graph_moment_translate hs hc'' ha' hcs
  have hi' (x : Plane) (hx : x ∈ t) : IntegrableOn (fun y => |F y| ^ n) (ball x s) :=
    ((hc'.abs.pow n).integrableOn_compact hΩ).mono_set
      (ball_subset_closedBall.trans ((closedBall_subset_closedBall
        (by linarith : s ≤ 2 * s)).trans (ht x hx)))
  calc
    _ ≤ ∫ y in ⋃ x ∈ t, ball x s, |F y| ^ n :=
      setIntegral_mono_set (integrableOn_finset_iUnion.mpr hi')
        (ae_of_all _ (fun y => pow_nonneg (abs_nonneg _) n)) (ae_of_all _ het)
    _ ≤ ∑ x ∈ t, ∫ y in ball x s, |F y| ^ n :=
      graph_integral_union_le (fun y => pow_nonneg (abs_nonneg _) n) t
        (fun _ _ => measurableSet_ball) hi'
    _ ≤ _ := by simpa [nsmul_eq_mul] using t.sum_le_card_nsmul _ L hlocal

end RemovableSingularityLean.LocalGeometry
