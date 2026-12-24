/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Jacobi fields on a common time interval

§2. In a parallel frame the pair of the field and its
covariant derivative satisfies a first order system. Bound the pair
for either sign of time and estimate its dependence on the curvature
operator and the two initial values.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T t K b ε : ℝ} {f g : ℝ → F}

private theorem norm_bound_forward (hd : ∀ s ∈ Icc 0 T, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ K * ‖f s‖ + ε) (hb : ‖f 0‖ ≤ b) (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ gronwallBound b K ε t := by
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f) (f' := g) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    hb (fun s hs => hg s (Ico_subset_Icc_self hs)) t ht

/-- Apply Grönwall from the initial time zero in either time direction. -/
theorem norm_le_gronwallBound_both (hd : ∀ s ∈ Icc (-T) T, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc (-T) T, ‖g s‖ ≤ K * ‖f s‖ + ε)
    (hb : ‖f 0‖ ≤ b) (ht : t ∈ Icc (-T) T) :
    ‖f t‖ ≤ gronwallBound b K ε |t| := by
  have hT := (abs_nonneg t).trans (abs_le.mpr ht)
  rcases le_total 0 t with hp | hn
  · rw [abs_of_nonneg hp]
    have hsub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (neg_nonpos.mpr hT) le_rfl
    exact norm_bound_forward (fun s hs => hd s (hsub hs)) (fun s hs => hg s (hsub hs)) hb
      ⟨hp, ht.2⟩
  · have hm (s : ℝ) (hs : s ∈ Icc 0 T) : -s ∈ Icc (-T) T :=
      ⟨neg_le_neg hs.2, (neg_nonpos.mpr hs.1).trans hT⟩
    have hneg (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt (fun r => f (-r)) (-g (-s)) s := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hd (-s) (hm s hs)).scomp s (hasDerivAt_id' s).neg
    have h := norm_bound_forward hneg
      (fun s hs => by rw [norm_neg]; exact hg _ (hm s hs)) (by simpa using hb)
      (show -t ∈ Icc 0 T from ⟨neg_nonneg.mpr hn, neg_le.mpr ht.1⟩)
    simpa only [abs_of_nonpos hn, neg_neg] using h

variable {A B : ℝ → F →L[ℝ] F} {X Y U V : ℝ → F}

/-- The norm on the pair is the maximum of the two norms. The common
bound for the curvature operator may be enlarged to at least one. -/
theorem norm_jacobi_pair_le (hK : 1 ≤ K)
    (hA : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ K)
    (hx : ∀ s ∈ Icc (-T) T, HasDerivAt X (Y s) s)
    (hy : ∀ s ∈ Icc (-T) T, HasDerivAt Y (-(A s) (X s)) s)
    (h0 : ‖(X 0, Y 0)‖ ≤ b) (ht : t ∈ Icc (-T) T) :
    ‖(X t, Y t)‖ ≤ b * Real.exp (K * |t|) := by
  rw [← gronwallBound_ε0]
  refine norm_le_gronwallBound_both (fun s hs => (hx s hs).prodMk (hy s hs)) ?_ h0 ht
  intro s hs
  rw [add_zero, Prod.norm_def, Prod.norm_def, norm_neg]
  exact max_le ((le_max_right _ _).trans
    (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) hK))
    (((A s).le_opNorm _).trans (mul_le_mul (hA s hs) (le_max_left _ _)
      (norm_nonneg _) (zero_le_one.trans hK)))

/-- The comparison uses a bound on just one of the two Jacobi pairs.
The error term is the operator difference acting on that pair. -/
theorem norm_sub_jacobi_pair_le {a δ : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hA : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ K)
    (hAB : ∀ s ∈ Icc (-T) T, ‖A s - B s‖ ≤ δ)
    (hx : ∀ s ∈ Icc (-T) T, HasDerivAt X (Y s) s)
    (hy : ∀ s ∈ Icc (-T) T, HasDerivAt Y (-(A s) (X s)) s)
    (hu : ∀ s ∈ Icc (-T) T, HasDerivAt U (V s) s)
    (hv : ∀ s ∈ Icc (-T) T, HasDerivAt V (-(B s) (U s)) s)
    (hU : ∀ s ∈ Icc (-T) T, ‖U s‖ ≤ b)
    (h0 : ‖(X 0, Y 0) - (U 0, V 0)‖ ≤ a) (ht : t ∈ Icc (-T) T) :
    ‖(X t, Y t) - (U t, V t)‖ ≤ gronwallBound a K (δ * b) |t| := by
  refine norm_le_gronwallBound_both
    (fun s hs => ((hx s hs).prodMk (hy s hs)).sub ((hu s hs).prodMk (hv s hs))) ?_ h0 ht
  intro s hs
  have hb := (norm_nonneg _).trans (hU s hs)
  have he : -(A s) (X s) - -(B s) (U s) =
      -(A s) (X s - U s) - (A s - B s) (U s) := by
    rw [sub_apply, map_sub]
    abel
  simp only [Prod.mk_sub_mk, Prod.norm_def, he]
  refine max_le (((le_max_right _ _).trans
    (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) hK)).trans
      (le_add_of_nonneg_right (mul_nonneg hδ hb))) ?_
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact ((A s).le_opNorm _).trans (mul_le_mul (hA s hs) (le_max_left _ _)
      (norm_nonneg _) (zero_le_one.trans hK))
  · exact ((A s - B s).le_opNorm _).trans (mul_le_mul (hAB s hs) (hU s hs) (norm_nonneg _) hδ)

end RemovableSingularityLean.LocalGeometry
