/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Lifting a disk by local inverses of a projection

§2 of `p:flow`. Continue straight lifts using compactness of the
bounded-speed curves with values in a compact part of the surface.
Uniqueness for continuous paths identifies their endpoints, gives
continuous dependence and captures the short intrinsic paths.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter OneSidedCurvature
open scoped Topology ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S K : Set E3} {x : E3} {P : E3 → E} {R : ℝ}

private theorem lipschitzWith_join {γ : ℝ → E3} {u : ℝ} {k : ℝ≥0}
    (hl : LipschitzOnWith k γ (Iic u)) (hr : LipschitzOnWith k γ (Ici u)) :
    LipschitzWith k γ := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, dist_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases le_or_gt b u with hb | hb
  · exact hl.dist_le_mul _ (hab.trans hb) _ hb
  rcases le_or_gt u a with ha | ha
  · exact hr.dist_le_mul _ ha _ (ha.trans hab)
  refine (dist_triangle _ (γ u) _).trans ((add_le_add
    (hl.dist_le_mul _ ha.le _ le_rfl) (hr.dist_le_mul _ le_rfl _ hb.le)).trans ?_)
  rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr ha.le), abs_of_nonpos (sub_nonpos.mpr hb.le),
    abs_of_nonpos (sub_nonpos.mpr hab), ← neg_add, sub_add_sub_cancel]

private theorem lipschitzOnWith_stopped {g : E → E3} {U : Set E}
    {y : E} {u s : ℝ} (hy : y ∈ ball 0 (R / 4))
    (hg : LipschitzOnWith 2 g U) (hm : ∀ t ≥ u, min t s • y ∈ U) :
    LipschitzOnWith (R / 2).toNNReal (fun t => g (min t s • y)) (Ici u) := by
  rw [mem_ball, dist_zero_right] at hy
  have hR : 0 ≤ R / 2 := by linarith only [norm_nonneg y, hy]
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  have hmin : dist (min a s) (min b s) ≤ dist a b := by
    simpa only [id_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.id.min_const s).dist_le_mul a b
  refine (hg.dist_le_mul _ (hm a ha) _ (hm b hb)).trans ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_two,
    Real.coe_toNNReal _ hR, mul_comm (dist _ _), ← mul_assoc]
  exact mul_le_mul (by linarith only [hy]) hmin dist_nonneg hR

/-- Curves with the common speed bound for lifting radii shorter than `R / 4`. -/
private def liftCurves (K : Set E3) (x : E3) (R : ℝ) : Set (ℝ → E3) :=
  {γ | (∀ t, γ t ∈ K) ∧ LipschitzWith (R / 2).toNNReal γ ∧ γ 0 = x}

private theorem isCompact_liftCurves (hK : IsCompact K) :
    IsCompact (liftCurves K x R) := by
  have hc : IsCompact {γ : ℝ → E3 | ∀ t, γ t ∈ K} :=
    isCompact_pi_infinite (s := fun _ : ℝ => K) fun _ => hK
  exact hc.inter_right ((isClosed_setOfPred_lipschitzWith _).inter
    (isClosed_eq (continuous_apply 0) continuous_const))

private theorem intrinsic_lt_of_speed (hR : 0 < R) {γ : ℝ → E3}
    (hγ : ∀ t, γ t ∈ S) (hl : LipschitzWith (R / 2).toNNReal γ) (h0 : γ 0 = x)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    intrinsicEDist S x (γ t) < ENNReal.ofReal R := by
  rw [← h0]
  refine (intrinsicEDist_le_of_lipschitzOnWith ht.1 (fun t _ => hγ t)
    hl.lipschitzOnWith).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr ?_)
  rw [Real.coe_toNNReal _ (half_pos hR).le]
  exact (mul_le_of_le_one_right (half_pos hR).le ht.2).trans_lt (half_lt_self hR)

omit [NormedSpace ℝ E] in
private theorem projected_curves_closed {A : Set (ℝ → E3)} (hA : IsCompact A)
    (hP : Continuous P) :
    IsClosed ((fun γ : ℝ → E3 => fun t : Icc (0 : ℝ) 1 => P (γ t)) '' A) :=
  (hA.image (continuous_pi fun t : Icc (0 : ℝ) 1 =>
    hP.comp (continuous_apply t.val))).isClosed

private theorem extend_stopped_lift (hR : 0 < R) (hKS : K ⊆ S)
    (hc : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R → q ∈ K)
    {γ : ℝ → E3} (hγ : γ ∈ liftCurves K x R) {y : E} (hy : y ∈ ball 0 (R / 4))
    {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : s ≤ 1)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, P (γ t) = min t u • y)
    {g : E → E3} {U : Set E} (hg : LipschitzOnWith 2 g U) (hm : MapsTo g U S)
    (hr : ∀ z ∈ U, P (g z) = z) (hl : g (u • y) = γ u) (hU : ∀ t ∈ Icc u s, t • y ∈ U) :
    ∃ η ∈ liftCurves K x R, ∀ t ∈ Icc (0 : ℝ) 1, P (η t) = min t s • y := by
  let η := fun t => if t ≤ u then γ t else g (min t s • y)
  have he (t : ℝ) (ht : t ≤ u) : η t = γ t := ite_eq_left ht
  have he' (t : ℝ) (ht : u ≤ t) : η t = g (min t s • y) := by
    rcases ht.eq_or_lt with rfl | h
    · rw [he _ le_rfl, min_eq_left hus, hl]
    · exact ite_eq_right h.not_ge
  have hmin (t : ℝ) (ht : u ≤ t) : min t s • y ∈ U :=
    hU _ ⟨le_min ht hus, min_le_right _ _⟩
  have hlip : LipschitzWith (R / 2).toNNReal η := by
    apply lipschitzWith_join (u := u)
    · intro a ha b hb
      rw [he _ ha, he _ hb]
      exact hγ.2.1 a b
    · intro a ha b hb
      rw [he' _ ha, he' _ hb]
      exact lipschitzOnWith_stopped hy hg hmin ha hb
  have h0 := (he 0 hu).trans hγ.2.2
  have hS (t : ℝ) : η t ∈ S := by
    rcases le_or_gt t u with ht | ht
    · rw [he _ ht]
      exact hKS (hγ.1 t)
    · rw [he' _ ht.le]
      exact hm (hmin _ ht.le)
  refine ⟨η, ⟨?_, hlip, h0⟩, ?_⟩
  · intro t
    rcases le_or_gt t u with ht | ht
    · rw [he _ ht]
      exact hγ.1 t
    have hu' := le_min ht.le hus
    have heq : η t = η (min t s) := by
      rw [he' _ ht.le, he' _ hu', min_eq_left (min_le_right t s)]
    rw [heq]
    exact hc _ (hS _) (intrinsic_lt_of_speed hR hS hlip h0
      ⟨hu.trans hu', (min_le_right _ _).trans hs⟩)
  · intro t ht
    rcases le_or_gt t u with h | h
    · rw [he _ h, hp t ht, min_eq_left h, min_eq_left (h.trans hus)]
    · rw [he' _ h.le, hr _ (hmin _ h.le)]

variable (hloc : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R →
    ∃ (g : E → E3) (r : ℝ), 0 < r ∧ LipschitzOnWith 2 g (ball (P q) r) ∧
      MapsTo g (ball (P q) r) S ∧ (∀ y ∈ ball (P q) r, P (g y) = y) ∧
      (∀ᶠ z in 𝓝[S] q, g (P z) = z))

include hloc in
private theorem exists_straight_lift (hx : x ∈ S) (hR : 0 < R) (hP : Continuous P)
    (hPx : P x = 0) (hK : IsCompact K) (hKS : K ⊆ S)
    (hc : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R → q ∈ K)
    {y : E} (hy : y ∈ ball 0 (R / 4)) :
    ∃ γ ∈ liftCurves K x R, ∀ t ∈ Icc (0 : ℝ) 1, P (γ t) = t • y := by
  -- A stop at time u leaves the projection fixed from u onwards. This makes
  -- the liftable times a closed set by compactness in the pointwise topology.
  let T := {u : ℝ | ∃ γ ∈ liftCurves K x R, ∀ t ∈ Icc (0 : ℝ) 1, P (γ t) = min t u • y}
  have hT : IsClosed T := by
    let f := fun u : ℝ => fun t : Icc (0 : ℝ) 1 => min t.val u • y
    have hf : Continuous f :=
      continuous_pi fun _ => (continuous_const.min continuous_id).smul continuous_const
    have hh := (projected_curves_closed
      (isCompact_liftCurves (x := x) (R := R) hK) hP).preimage hf
    convert hh using 1
    ext u
    constructor
    · rintro ⟨γ, hγ, hp⟩
      exact ⟨γ, hγ, funext fun t => hp _ t.property⟩
    · rintro ⟨γ, hγ, hp⟩
      exact ⟨γ, hγ, fun t ht => congrFun hp ⟨t, ht⟩⟩
  have h0 : 0 ∈ T := by
    have hxK := hc _ hx (by rw [intrinsicEDist_self hx]; exact ENNReal.ofReal_pos.mpr hR)
    refine ⟨fun _ => x, ⟨fun _ => hxK, LipschitzWith.const' _, rfl⟩, fun t ht => ?_⟩
    rw [min_eq_right ht.1, zero_smul, hPx]
  have hsub : Icc 0 1 ⊆ T := by
    apply (hT.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0
    rintro u ⟨⟨γ, hγ, hp⟩, hu, hu1⟩
    have hq := hKS (hγ.1 u)
    have hd := intrinsic_lt_of_speed hR (fun t => hKS (hγ.1 t))
      hγ.2.1 hγ.2.2 ⟨hu, hu1.le⟩
    obtain ⟨g, r, hr, hg, hm, hi, he⟩ := hloc _ hq hd
    have hpu : P (γ u) = u • y := by rw [hp u ⟨hu, hu1.le⟩, min_self]
    have hnb : (fun t : ℝ => t • y) ⁻¹' ball (P (γ u)) r ∈ 𝓝 u :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by rw [hpu]; exact ball_mem_nhds _ hr)
    obtain ⟨a, b, hab, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnb
    refine mem_of_superset (inter_mem (Icc_mem_nhdsGT hu1)
      (nhdsWithin_le_nhds (Iio_mem_nhds hab.2))) ?_
    rintro s ⟨⟨hus, hs⟩, hsb⟩
    exact extend_stopped_lift hR hKS hc hγ hy hu hus hs hp hg hm hi
      (by rw [← hpu]; exact he.self_of_nhdsWithin hq)
      (fun t ht => h ⟨hab.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  obtain ⟨γ, hγ, hp⟩ := hsub (right_mem_Icc.mpr zero_le_one)
  exact ⟨γ, hγ, fun t ht => by rw [hp t ht, min_eq_left ht.2]⟩

omit [NormedSpace ℝ E] in
include hloc in
private theorem eq_of_lifts {γ η : ℝ → E3}
    (hγ : ContinuousOn γ (Icc 0 1)) (hη : ContinuousOn η (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) S) (hn : MapsTo η (Icc 0 1) S)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, intrinsicEDist S x (γ t) < ENNReal.ofReal R)
    (h0 : γ 0 = η 0) (hp : ∀ t ∈ Icc (0 : ℝ) 1, P (γ t) = P (η t)) :
    γ 1 = η 1 := by
  let T := {t | γ t = η t}
  have hT : IsClosed (T ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hγ hη
  suffices Icc (0 : ℝ) 1 ⊆ T from this (right_mem_Icc.mpr zero_le_one)
  apply hT.Icc_subset_of_forall_mem_nhdsWithin h0
  rintro t ⟨he, ht0, ht1⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
  obtain ⟨g, _, _, _, _, _, hl⟩ := hloc _ (hm ht) (hd _ ht)
  have hl' : ∀ᶠ z in 𝓝[S] (η t), g (P z) = z := (show γ t = η t from he) ▸ hl
  have hi : 𝓝[>] t ≤ 𝓝[Icc 0 1] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Icc_mem_nhdsGT ht1) (Icc_subset_Icc_left ht0)))
  apply hi
  show ∀ᶠ a in 𝓝[Icc 0 1] t, γ a = η a
  filter_upwards [((hγ t ht).tendsto_nhdsWithin hm).eventually hl,
    ((hη t ht).tendsto_nhdsWithin hn).eventually hl', self_mem_nhdsWithin] with a ha hb hc
  exact ha.symm.trans ((congrArg g (hp a hc)).trans hb)

include hloc in
private theorem continuousOn_lift_endpoints (hR : 0 < R) (hP : Continuous P)
    (hK : IsCompact K) (hKS : K ⊆ S) {γ : E → ℝ → E3}
    (hγ : ∀ y ∈ ball 0 (R / 4), γ y ∈ liftCurves K x R)
    (hp : ∀ y ∈ ball 0 (R / 4), ∀ t ∈ Icc (0 : ℝ) 1, P (γ y t) = t • y) :
    ContinuousOn (fun y => γ y 1) (ball 0 (R / 4)) := by
  rw [continuousOn_iff_isClosed]
  intro A hA
  -- Project all admissible curves ending in A. Uniqueness identifies
  -- their straight projections with the inverse image of A on the disk.
  let U := liftCurves K x R ∩ {η | η 1 ∈ A}
  have hU : IsCompact U :=
    (isCompact_liftCurves hK).inter_right (hA.preimage (continuous_apply 1))
  let f := fun y : E => fun t : Icc (0 : ℝ) 1 => t.val • y
  have hf : Continuous f := continuous_pi fun _ => continuous_const.smul continuous_id
  refine ⟨_, (projected_curves_closed hU hP).preimage hf, ?_⟩
  ext y
  constructor
  · rintro ⟨hyA, hy⟩
    exact ⟨⟨γ y, ⟨hγ y hy, hyA⟩, funext fun t => hp _ hy _ t.property⟩, hy⟩
  · rintro ⟨⟨η, ⟨hη, hηA⟩, he⟩, hy⟩
    have hg := hγ y hy
    have heq : γ y 1 = η 1 :=
      eq_of_lifts hloc hg.2.1.continuous.continuousOn hη.2.1.continuous.continuousOn
        (fun t _ => hKS (hg.1 t)) (fun t _ => hKS (hη.1 t))
        (fun _ ht => intrinsic_lt_of_speed hR (fun t => hKS (hg.1 t)) hg.2.1 hg.2.2 ht)
        (hg.2.2.trans hη.2.2.symm)
        (fun t ht => (hp _ hy _ ht).trans (congrFun he ⟨t, ht⟩).symm)
    exact ⟨show γ y 1 ∈ A from heq.symm ▸ hηA, hy⟩

omit [NormedSpace ℝ E] in
include hloc in
private theorem eq_of_short_path (hR : 0 < R) (hP : LipschitzWith 1 P) (hPx : P x = 0)
    {F : E → E3} (h0 : F 0 = x) (hF : ContinuousOn F (ball 0 (R / 4)))
    (hs : ∀ y ∈ ball 0 (R / 4), F y ∈ S ∧ P (F y) = y ∧
      intrinsicEDist S x (F y) < ENNReal.ofReal R)
    {q : E3} (hq : intrinsicEDist S x q < ENNReal.ofReal (R / 4)) :
    F (P q) = q := by
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hq
  obtain ⟨hm, hv⟩ := iInf_lt_iff.mp hp
  have hm' : MapsTo p.extend (Icc 0 1) S := by
    intro t ht
    rw [p.extend_apply ht]
    exact hm (mem_range_self _)
  have hproj : MapsTo (P ∘ p.extend) (Icc 0 1) (ball 0 (R / 4)) := by
    intro t ht
    have h := (eVariationOn.edist_le p.extend ht (left_mem_Icc.mpr zero_le_one)).trans_lt hv
    rw [p.extend_zero, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
    rw [Function.comp_apply, mem_ball, ← hPx]
    exact (by simpa only [NNReal.coe_one, one_mul] using hP.dist_le_mul (p.extend t) x :
      dist (P (p.extend t)) (P x) ≤ dist (p.extend t) x).trans_lt h
  have he := eq_of_lifts hloc
    (hF.comp (hP.continuous.comp p.continuous_extend).continuousOn hproj)
    p.continuous_extend.continuousOn (fun _ ht => (hs _ (hproj ht)).1) hm'
    (fun _ ht => (hs _ (hproj ht)).2.2)
    (by simp only [Function.comp_apply, p.extend_zero, hPx, h0])
    (fun _ ht => (hs _ (hproj ht)).2.1)
  simpa only [Function.comp_apply, p.extend_one] using he

/-- §2, the lifting step. Local two-sided inverses of a nonexpanding
projection with inverse Lipschitz constant two give a continuous section
on the quarter disk. It contains every point at intrinsic distance less
than a quarter of the original radius. -/
theorem exists_tangentLiftSection (hx : x ∈ S) (hR : 0 < R) (hP : LipschitzWith 1 P)
    (hPx : P x = 0) (hK : IsCompact K) (hKS : K ⊆ S)
    (hc : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R → q ∈ K)
    (hloc : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R →
      ∃ (g : E → E3) (r : ℝ), 0 < r ∧ LipschitzOnWith 2 g (ball (P q) r) ∧
        MapsTo g (ball (P q) r) S ∧ (∀ y ∈ ball (P q) r, P (g y) = y) ∧
        (∀ᶠ z in 𝓝[S] q, g (P z) = z)) :
    ∃ F : E → E3, F 0 = x ∧ ContinuousOn F (ball 0 (R / 4)) ∧
      (∀ y ∈ ball 0 (R / 4), F y ∈ S ∧ P (F y) = y ∧
        intrinsicEDist S x (F y) < ENNReal.ofReal R) ∧
      (∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal (R / 4) → F (P q) = q) := by
  choose! γ hγ hp using fun y (hy : y ∈ ball 0 (R / 4)) =>
    exists_straight_lift hloc hx hR hP.continuous hPx hK hKS hc hy
  have hd (y : E) (hy : y ∈ ball 0 (R / 4)) (t : ℝ) (ht : t ∈ Icc 0 1) :
      intrinsicEDist S x (γ y t) < ENNReal.ofReal R :=
    intrinsic_lt_of_speed hR (fun s => hKS ((hγ y hy).1 s))
      (hγ y hy).2.1 (hγ y hy).2.2 ht
  have hz : (0 : E) ∈ ball 0 (R / 4) := mem_ball_self (by positivity)
  have h0 : γ 0 1 = x := eq_of_lifts (γ := γ 0) (η := fun _ => x) hloc
    (hγ _ hz).2.1.continuous.continuousOn continuousOn_const
    (fun t _ => hKS ((hγ _ hz).1 t)) (fun _ _ => hx) (hd _ hz)
    (hγ _ hz).2.2 (fun t ht => by rw [hp _ hz t ht, smul_zero, hPx])
  have hcont := continuousOn_lift_endpoints hloc hR hP.continuous hK hKS hγ hp
  have hs (y : E) (hy : y ∈ ball 0 (R / 4)) :
      γ y 1 ∈ S ∧ P (γ y 1) = y ∧ intrinsicEDist S x (γ y 1) < ENNReal.ofReal R :=
    ⟨hKS ((hγ _ hy).1 1), (hp _ hy _ (right_mem_Icc.mpr zero_le_one)).trans (one_smul _ _),
      hd _ hy _ (right_mem_Icc.mpr zero_le_one)⟩
  exact ⟨fun y => γ y 1, h0, hcont, hs, fun _ _ hq =>
    eq_of_short_path hloc hR hP hPx h0 hcont hs hq⟩

end RemovableSingularityLean.LocalGeometry
