/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Implicit heights of comparison disks

§3. In a local frame, q = (x, e), z q = ⟪e,x⟫ and
V (q, t) = v_t(y_e(x)). Thus V includes the motion of the frame. The
existence and estimates for the comparison disks are separate inputs.
-/

public section

open Set Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {P : Type*} {V : P × ℝ → ℝ} {z : P → ℝ} {a b : ℝ} {q : P}

/-- Recover the disk label by inverting the graph at a fixed point.
Only values in the range of the indicated interval will be used. -/
@[expose] noncomputable def graphHeight (V : P × ℝ → ℝ) (z : P → ℝ)
    (a b : ℝ) (q : P) : ℝ :=
  Function.invFunOn (fun t => V (q, t)) (Icc a b) (z q)

/-- A graph with positive parameter derivative reaches every intermediate
height on exactly one disk, including uniqueness against the endpoints. -/
theorem graphHeight_spec (hab : a ≤ b)
    (hc : ContinuousOn (fun t => V (q, t)) (Icc a b))
    (hp : ∀ t ∈ Ioo a b, 0 < deriv (fun s => V (q, s)) t)
    (hz : z q ∈ Ioo (V (q, a)) (V (q, b))) :
    graphHeight V z a b q ∈ Ioo a b ∧ V (q, graphHeight V z a b q) = z q ∧
      ∀ t ∈ Icc a b, V (q, t) = z q ↔ graphHeight V z a b q = t := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc a b) hc (by
    rw [interior_Icc]
    exact hp)
  obtain ⟨s, hs, he⟩ := intermediate_value_Ioo hab hc hz
  have hu : graphHeight V z a b q = s := by
    unfold graphHeight
    rw [← he]
    exact hm.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self hs)
  rw [hu]
  refine ⟨hs, he, fun t ht => ⟨fun h => ?_, fun h => h ▸ he⟩⟩
  exact hm.injOn (Ioo_subset_Icc_self hs) ht (he.trans h.symm)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem contDiffAt_leaf_inverse {s : ℝ} (hs : s ∈ Ioo a b)
    (hc : ContDiffAt ℝ 1 V (q, s))
    (hp : 0 < fderiv ℝ V (q, s) (0, 1))
    (hi : ∀ᶠ p in 𝓝 q, InjOn (fun t => V (p, t)) (Icc a b)) :
    ContDiffAt ℝ 1 (fun w : P × ℝ =>
      (w.1, Function.invFunOn (fun t => V (w.1, t)) (Icc a b) w.2)) (q, V (q, s)) := by
  let F : P × ℝ → P × ℝ := fun w => (w.1, V w)
  let L := (ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ V (q, s))
  have hd : HasFDerivAt F L (q, s) :=
    hasFDerivAt_fst.prodMk (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hinj : Function.Injective L := by
    suffices hk : ∀ w, L w = 0 → w = 0 by
      exact fun v w h => sub_eq_zero.mp (hk (v - w) (by rw [map_sub, h, sub_self]))
    rintro ⟨p, t⟩ he
    have h₁ : p = 0 := congrArg Prod.fst he
    subst p
    have h₂ : fderiv ℝ V (q, s) (0, t) = 0 := congrArg Prod.snd he
    rw [show ((0, t) : P × ℝ) = t • ((0, 1) : P × ℝ) by simp, map_smul, smul_eq_mul] at h₂
    rw [(mul_eq_zero.mp h₂).resolve_right hp.ne']
    rfl
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let A := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hA : HasFDerivAt F (A : P × ℝ →L[ℝ] P × ℝ) (q, s) := hd
  have hF : ContDiffAt ℝ 1 F (q, s) := contDiffAt_fst.prodMk hc
  refine (hF.to_localInverse hA one_ne_zero).congr_of_eventuallyEq
    ((hF.hasStrictFDerivAt hA one_ne_zero).localInverse_unique ?_)
  filter_upwards [(continuous_fst.tendsto (q, s)).eventually hi,
    (continuous_snd.tendsto (q, s)).eventually (isOpen_Ioo.eventually_mem hs)] with w hw ht
  exact Prod.ext rfl (hw.leftInvOn_invFunOn (Ioo_subset_Icc_self ht))

omit [FiniteDimensional ℝ P] in
private theorem deriv_disk_label {s : ℝ} (hc : ContDiffAt ℝ 1 V (q, s)) :
    deriv (fun t => V (q, t)) s = fderiv ℝ V (q, s) (0, 1) := by
  have hd : HasDerivAt (fun t => V (q, t)) (fderiv ℝ V (q, s) (0, 1)) s :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s q).prodMk (hasDerivAt_id s))
  exact hd.deriv

omit [FiniteDimensional ℝ P] in
/-- The joint differential of an implicit height, with the disk label
held fixed in the numerator. The input equality is local. -/
theorem fderiv_implicit_height {u : P → ℝ}
    (hu : DifferentiableAt ℝ u q) (hz : DifferentiableAt ℝ z q)
    (hV : DifferentiableAt ℝ V (q, u q))
    (hp : fderiv ℝ V (q, u q) (0, 1) ≠ 0)
    (he : ∀ᶠ p in 𝓝 q, V (p, u p) = z p) :
    fderiv ℝ u q = (fderiv ℝ V (q, u q) (0, 1))⁻¹ •
      fderiv ℝ (fun p => z p - V (p, u q)) q := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) q
  have hd := hV.hasFDerivAt.comp q (hi.prodMk hu.hasFDerivAt)
  have hc := hV.hasFDerivAt.comp q (hi.prodMk (hasFDerivAt_const (u q) q))
  have hg : (fun p => V (p, u p)) =ᶠ[𝓝 q] z := he
  have hj := hd.unique (hg.hasFDerivAt_iff.mpr hz.hasFDerivAt)
  ext w
  have hw : fderiv ℝ V (q, u q) (w, fderiv ℝ u q w) = fderiv ℝ z q w :=
    DFunLike.congr_fun hj w
  rw [show (w, fderiv ℝ u q w) = (w, 0) + fderiv ℝ u q w • ((0, 1) : P × ℝ) by simp,
    map_add, map_smul, smul_eq_mul] at hw
  rw [smul_apply]
  erw [(hz.hasFDerivAt.sub hc).fderiv]
  change fderiv ℝ u q w = (fderiv ℝ V (q, u q) (0, 1))⁻¹ *
    (fderiv ℝ z q w - fderiv ℝ V (q, u q) (w, 0))
  rw [← hw, add_sub_cancel_left, mul_comm (fderiv ℝ u q w), inv_mul_cancel_left₀ hp]

/-- Joint regularity in all point and frame variables. The endpoint
inequalities and slope condition can be checked on any open common domain. -/
theorem graphHeight_regular (hab : a ≤ b) (hz : ContDiffAt ℝ 1 z q)
    (hV : ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 V (p, t) ∧
      0 < fderiv ℝ V (p, t) (0, 1))
    (hr : z q ∈ Ioo (V (q, a)) (V (q, b))) :
    let u := graphHeight V z a b
    u q ∈ Ioo a b ∧ V (q, u q) = z q ∧ ContDiffAt ℝ 1 u q ∧
      fderiv ℝ u q = (fderiv ℝ V (q, u q) (0, 1))⁻¹ •
        fderiv ℝ (fun p => z p - V (p, u q)) q := by
  let u := graphHeight V z a b
  have h := hV.self_of_nhds
  have h₁ := (h a (left_mem_Icc.mpr hab)).1.continuousAt.comp (f := fun p => (p, a))
    (continuousAt_id.prodMk continuousAt_const)
  have h₂ := (h b (right_mem_Icc.mpr hab)).1.continuousAt.comp (f := fun p => (p, b))
    (continuousAt_id.prodMk continuousAt_const)
  have hs : ∀ᶠ p in 𝓝 q, u p ∈ Ioo a b ∧ V (p, u p) = z p ∧
      InjOn (fun t => V (p, t)) (Icc a b) := by
    filter_upwards [hV, h₁.eventually_lt hz.continuousAt hr.1,
      hz.continuousAt.eventually_lt h₂ hr.2] with p hv hl hu
    have hc : ContinuousOn (fun t => V (p, t)) (Icc a b) :=
      fun t ht => ((hv t ht).1.continuousAt.comp (f := fun s => (p, s))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hp : ∀ t ∈ Ioo a b, 0 < deriv (fun s => V (p, s)) t := by
      intro t ht
      obtain ⟨hc', hp⟩ := hv t (Ioo_subset_Icc_self ht)
      rw [deriv_disk_label hc']
      exact hp
    obtain ⟨hm, he, _⟩ := graphHeight_spec (z := z) hab hc hp ⟨hl, hu⟩
    exact ⟨hm, he, (strictMonoOn_of_deriv_pos (convex_Icc a b) hc (by
      rw [interior_Icc]
      exact hp)).injOn⟩
  obtain ⟨hm, he, _⟩ := hs.self_of_nhds
  obtain ⟨hc, hp⟩ := h (u q) (Ioo_subset_Icc_self hm)
  have hinv := contDiffAt_leaf_inverse hm hc hp (hs.mono fun _ hw => hw.2.2)
  rw [he] at hinv
  have hu : ContDiffAt ℝ 1 u q :=
    (hinv.comp q (f := fun p => (p, z p)) (contDiffAt_id.prodMk hz)).snd
  exact ⟨hm, he, hu, fderiv_implicit_height (hu.differentiableAt one_ne_zero)
    (hz.differentiableAt one_ne_zero) (hc.differentiableAt one_ne_zero) hp.ne'
    (hs.mono fun _ hw => hw.2.1)⟩

omit [FiniteDimensional ℝ P] in
/-- Derivative control for a quantity evaluated on the implicit disk.
For the direction estimate take g to be the spatial graph gradient at
fixed x. This keeps track of the contribution of the moving label. -/
theorem derivative_on_implicit_disk_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : P → ℝ} {g : P × ℝ → F} (hu : DifferentiableAt ℝ u q)
    (hz : DifferentiableAt ℝ z q) (hV : DifferentiableAt ℝ V (q, u q))
    (hp : 0 < fderiv ℝ V (q, u q) (0, 1)) (he : ∀ᶠ p in 𝓝 q, V (p, u p) = z p)
    (hg : DifferentiableAt ℝ g (q, u q)) :
    ‖fderiv ℝ (fun p => g (p, u p)) q‖ ≤ ‖fderiv ℝ g (q, u q)‖ *
      max 1 (‖fderiv ℝ (fun p => z p - V (p, u q)) q‖ / fderiv ℝ V (q, u q) (0, 1)) := by
  have hd := hg.hasFDerivAt.comp q
    ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk hu.hasFDerivAt)
  erw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, fderiv_implicit_height hu hz hV hp.ne' he,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, div_eq_inv_mul]
  exact max_le_max ContinuousLinearMap.norm_id_le le_rfl

section Disks

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {W : (E × D) × ℝ → ℝ} {e : D → E} {x : E} {θ : D} {U : Set D}

private theorem shift_disk_label {α : D → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 1 α θ)
    (hc : ContDiffAt ℝ 1 W ((x, θ), t + α θ)) :
    let V := fun p : (E × D) × ℝ => W (p.1, p.2 + α p.1.2)
    ContDiffAt ℝ 1 V ((x, θ), t) ∧ fderiv ℝ V ((x, θ), t) (0, 1) =
      fderiv ℝ W ((x, θ), t + α θ) (0, 1) := by
  let p := ((x, θ), t)
  let A : (E × D) × ℝ → ℝ := fun w => α w.1.2
  have hA : ContDiffAt ℝ 1 A p := ha.comp p (f := fun w => w.1.2) contDiffAt_fst.snd
  refine ⟨hc.comp p (f := fun w => (w.1, w.2 + A w))
    (contDiffAt_fst.prodMk (contDiffAt_snd.add hA)), ?_⟩
  have hd := (ha.differentiableAt one_ne_zero).hasFDerivAt.comp p
    (f := fun w => w.1.2) hasFDerivAt_fst.snd
  have hj := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp p
    (f := fun w => (w.1, w.2 + A w)) (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fun_add hd))
  erw [hj.fderiv]
  simp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]

/-- Translate the disk through the origin to label zero. An error below
1/8 before translation leaves error below 1/4 on the half interval.
The input W already includes the horizontal projection in the moving frame. -/
theorem center_disk_family (hU : IsOpen U)
    (hW : ∀ p ∈ Metric.ball (0 : E) (1 / 4) ×ˢ U, ∀ t ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
      ContDiffAt ℝ 1 W (p, t) ∧ 0 < fderiv ℝ W (p, t) (0, 1) ∧ |W (p, t) - t| < 1 / 8) :
    ∃ α : D → ℝ, (∀ d ∈ U, ContDiffAt ℝ 1 α d ∧ |α d| < 1 / 8) ∧
      let V := fun p : (E × D) × ℝ => W (p.1, p.2 + α p.1.2)
      (∀ d ∈ U, V ((0, d), 0) = 0) ∧
      ∀ p ∈ Metric.ball (0 : E) (1 / 4) ×ˢ U, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        ContDiffAt ℝ 1 V (p, t) ∧ 0 < fderiv ℝ V (p, t) (0, 1) ∧ |V (p, t) - t| < 1 / 4 := by
  let u := graphHeight W (fun _ => 0) (-(3 / 4)) (3 / 4)
  let α : D → ℝ := fun d => u (0, d)
  have hc (d : D) (hd : d ∈ U) :
      ContDiffAt ℝ 1 α d ∧ |α d| < 1 / 8 ∧ W ((0, d), α d) = 0 := by
    have hm : (0, d) ∈ Metric.ball (0 : E) (1 / 4) ×ˢ U :=
      ⟨Metric.mem_ball_self (by norm_num), hd⟩
    have hp : ∀ᶠ p in 𝓝 ((0 : E), d), ∀ t ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
        ContDiffAt ℝ 1 W (p, t) ∧ 0 < fderiv ℝ W (p, t) (0, 1) := by
      filter_upwards [(Metric.isOpen_ball.prod hU).mem_nhds hm] with p hpm t ht
      exact ⟨(hW p hpm t ht).1, (hW p hpm t ht).2.1⟩
    have hr : (0 : ℝ) ∈ Ioo (W ((0, d), -(3 / 4))) (W ((0, d), 3 / 4)) := by
      have hl := abs_lt.mp (hW _ hm (-(3 / 4)) (by constructor <;> norm_num)).2.2
      have hu := abs_lt.mp (hW _ hm (3 / 4) (by constructor <;> norm_num)).2.2
      constructor <;> linarith
    obtain ⟨ht, he, hu, _⟩ := graphHeight_regular (z := fun _ => 0) (by norm_num)
      contDiffAt_const hp hr
    refine ⟨hu.comp d (f := fun y => (0, y)) (contDiffAt_const.prodMk contDiffAt_id), ?_, he⟩
    have hs := (hW _ hm _ (Ioo_subset_Icc_self ht)).2.2
    rw [he, zero_sub, abs_neg] at hs
    exact hs
  refine ⟨α, fun d hd => ⟨(hc d hd).1, (hc d hd).2.1⟩, ?_, ?_⟩
  · intro d hd
    simpa only [zero_add] using (hc d hd).2.2
  rintro ⟨x, d⟩ hxd t ⟨hl, hu⟩
  obtain ⟨ha, he, _⟩ := hc d hxd.2
  have ht : t + α d ∈ Icc (-(3 / 4) : ℝ) (3 / 4) := by constructor <;> linarith [abs_lt.mp he]
  obtain ⟨hw, hp, hb⟩ := hW _ hxd _ ht
  obtain ⟨hj, heq⟩ := shift_disk_label (x := x) (t := t) ha hw
  refine ⟨hj, hp.trans_eq heq.symm, ?_⟩
  change |W ((x, d), t + α d) - t| < 1 / 4
  apply abs_lt.mpr
  constructor <;> linarith [abs_lt.mp hb, abs_lt.mp he]

/-- A common ball for the centered comparison disks. Each level coincides
with its graph throughout the ball. The differential is simultaneous in
the point and local direction coordinates. -/
theorem graphHeight_on_ball (hU : IsOpen U)
    (he : ∀ d ∈ U, ContDiffAt ℝ 1 e d ∧ ‖e d‖ = 1)
    (h0 : ∀ d ∈ U, W ((0, d), 0) = 0)
    (hW : ∀ p ∈ Metric.ball (0 : E) (1 / 4) ×ˢ U, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      ContDiffAt ℝ 1 W (p, t) ∧ 0 < fderiv ℝ W (p, t) (0, 1) ∧ |W (p, t) - t| < 1 / 4) :
    let z := fun p : E × D => ⟪e p.2, p.1⟫
    let u := graphHeight W z (-(1 / 2)) (1 / 2)
    (∀ d ∈ U, u (0, d) = 0) ∧ ∀ p ∈ Metric.ball (0 : E) (1 / 4) ×ˢ U,
      u p ∈ Ioo (-(1 / 2)) (1 / 2) ∧ W (p, u p) = z p ∧
      (∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), W (p, t) = z p ↔ u p = t) ∧
      ContDiffAt ℝ 1 u p ∧ fderiv ℝ u p = (fderiv ℝ W (p, u p) (0, 1))⁻¹ •
        fderiv ℝ (fun r => z r - W (r, u p)) p := by
  let z : E × D → ℝ := fun p => ⟪e p.2, p.1⟫
  let u := graphHeight W z (-(1 / 2)) (1 / 2)
  have heq (p) (hp : p ∈ Metric.ball (0 : E) (1 / 4) ×ˢ U) (t : ℝ)
      (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hv : W (p, t) = z p) : u p = t := by
    have hc : ContinuousOn (fun s => W (p, s)) (Icc (-(1 / 2)) (1 / 2)) :=
      fun s hs => ((hW p hp s hs).1.continuousAt.comp (f := fun r => (p, r))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hi := strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by
      rw [interior_Icc]
      intro s hs
      obtain ⟨hc', hp', _⟩ := hW p hp s (Ioo_subset_Icc_self hs)
      rw [deriv_disk_label hc']
      exact hp')
    unfold u graphHeight
    rw [← hv]
    exact hi.injOn.leftInvOn_invFunOn ht
  constructor
  · intro d hd
    exact heq (0, d) ⟨Metric.mem_ball_self (by norm_num), hd⟩ 0 (by constructor <;> norm_num)
      (by simp [z, h0 d hd])
  intro p hp
  obtain ⟨hd, hn⟩ := he p.2 hp.2
  have hz : ContDiffAt ℝ 1 z p :=
    (hd.comp p (f := Prod.snd) contDiffAt_snd).inner ℝ contDiffAt_fst
  have hr : z p ∈ Ioo (W (p, -(1 / 2))) (W (p, 1 / 2)) := by
    have hb : |z p| < 1 / 4 := by
      apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
      rw [hn, one_mul]
      simpa only [Metric.mem_ball, dist_zero_right] using hp.1
    have hl := abs_lt.mp (hW _ hp (-(1 / 2)) (by constructor <;> norm_num)).2.2
    have hu := abs_lt.mp (hW _ hp (1 / 2) (by constructor <;> norm_num)).2.2
    constructor <;> linarith [abs_lt.mp hb]
  have hw : ∀ᶠ r in 𝓝 p, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      ContDiffAt ℝ 1 W (r, t) ∧ 0 < fderiv ℝ W (r, t) (0, 1) := by
    filter_upwards [(Metric.isOpen_ball.prod hU).mem_nhds hp] with r hr t ht
    exact ⟨(hW _ hr t ht).1, (hW _ hr t ht).2.1⟩
  obtain ⟨ht, hv, hc, hd'⟩ := graphHeight_regular (by norm_num) hz hw hr
  exact ⟨ht, hv, fun t h => ⟨heq p hp t h, fun h' => h' ▸ hv⟩, hc, hd'⟩

end Disks

section Direction

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {x : E} {θ : D} {S : Set E} {U : Set D}

/-- The mixed estimate in §3 only needs the direction derivative
of the spatial differential. Two mean-value inequalities avoid interchanging
partial derivatives of a merely C¹ family. -/
theorem parameter_derivative_le {v : E → D → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hS : Convex ℝ S) (h0 : (0 : E) ∈ S) (hx : x ∈ S)
    (hU : Convex ℝ U) (hθ : U ∈ 𝓝 θ) (hv : ∀ d ∈ U, v 0 d = 0)
    (hc : ∀ y ∈ S, ∀ d ∈ U, DifferentiableAt ℝ (fun r => v r d) y)
    (hm : ∀ y ∈ S, ∀ d ∈ U, DifferentiableAt ℝ (fun b =>
      fderiv ℝ (fun r => v r b) y) d ∧
        ‖fderiv ℝ (fun b => fderiv ℝ (fun r => v r b) y) d‖ ≤ η) :
    ‖fderiv ℝ (v x) θ‖ ≤ η * ‖x‖ := by
  apply norm_fderiv_le_of_lip' ℝ (mul_nonneg hη (norm_nonneg _))
  filter_upwards [hθ] with d hd
  have ht := mem_of_mem_nhds hθ
  have hb (y : E) (hy : y ∈ S) :
      ‖fderiv ℝ (fun r => v r d - v r θ) y‖ ≤ η * ‖d - θ‖ := by
    rw [((hc y hy d hd).hasFDerivAt.fun_sub (hc y hy θ ht).hasFDerivAt).fderiv]
    exact hU.norm_image_sub_le_of_norm_fderiv_le
      (fun b hb => (hm y hy b hb).1) (fun b hb => (hm y hy b hb).2) ht hd
  have hj := hS.norm_image_sub_le_of_norm_fderiv_le (f := fun r => v r d - v r θ)
    (fun y hy => (hc y hy d hd).sub (hc y hy θ ht)) hb h0 hx
  rw [hv d hd, hv θ ht, sub_self, sub_zero, sub_zero, mul_right_comm] at hj
  exact hj

private theorem projected_test {e : E} (he : ‖e‖ = 1) {L : D →L[ℝ] E}
    (hL : ∀ y : E, ⟪e, y⟫ = 0 → ∃ w, L w = y ∧ ‖w‖ ≤ ‖y‖) (x : E) :
    ∃ w : D, ‖w‖ ≤ ‖x‖ ∧ ⟪L w, x⟫ = ‖x‖ ^ 2 - ⟪e, x⟫ ^ 2 := by
  let y := x - ⟪e, x⟫ • e
  have hy : ⟪e, y⟫ = 0 := by
    simp [y, inner_sub_right, real_inner_smul_right, he]
  obtain ⟨w, hw, hn⟩ := hL y hy
  refine ⟨w, hn.trans ?_, ?_⟩
  · have hs : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      unfold y
      rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right, real_inner_comm x e]
      nlinarith [sq_nonneg ⟪e, x⟫]
    exact le_of_sq_le_sq hs (norm_nonneg _)
  · rw [hw]
    simp only [y, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]

private theorem direction_estimate {L : D →L[ℝ] E} {A B : D →L[ℝ] ℝ}
    {e : E} (he : ‖e‖ = 1) {c : ℝ} (hc : c ∈ Ioc 0 (5 / 4))
    (hL : ∀ y : E, ⟪e, y⟫ = 0 → ∃ w, L w = y ∧ ‖w‖ ≤ ‖y‖)
    (hz : |⟪e, x⟫| ≤ 1 / 8 * ‖x‖) (hB : ‖B‖ ≤ 1 / 8 * ‖x‖)
    (hA : ∀ w, A w = c⁻¹ * (⟪L w, x⟫ - B w)) :
    ‖x‖ / 2 ≤ ‖A‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨w, hw, hw'⟩ := projected_test he hL x
  have ha : c * A w ≤ 5 / 4 * (‖A‖ * ‖x‖) := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (A.le_opNorm w)) hc.1.le).trans ?_
    exact mul_le_mul hc.2 (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  rw [hA, mul_inv_cancel_left₀ hc.1.ne', hw'] at ha
  have hb : B w ≤ 1 / 8 * ‖x‖ * ‖x‖ :=
    (le_abs_self _).trans ((B.le_opNorm w).trans (mul_le_mul hB hw (norm_nonneg _)
      (mul_nonneg (by norm_num) (norm_nonneg _))))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hs
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
  nlinarith only [ha, hb, hs, sq_nonneg ‖x‖]

/-- At height zero the parameter covector has norm at least half the
radius. The sphere chart is centered at θ, with a length-preserving lift
of tangent vectors (a contractive lift also suffices). The bounds on the
graph are imposed after composing with the moving horizontal projection.
They need only hold on convex neighborhoods in a single frame. -/
theorem norm_direction_derivative_on_zero_height
    {e : D → E} {W : (E × D) × ℝ → ℝ} {u : E × D → ℝ}
    (he : ‖e θ‖ = 1) (hd : DifferentiableAt ℝ e θ)
    (hL : ∀ y : E, ⟪e θ, y⟫ = 0 → ∃ w, fderiv ℝ e θ w = y ∧ ‖w‖ ≤ ‖y‖)
    (hS : Convex ℝ S) (h0 : (0 : E) ∈ S) (hx : x ∈ S)
    (hU : Convex ℝ U) (hθ : U ∈ 𝓝 θ)
    (hv : ∀ d ∈ U, W ((0, d), 0) = 0)
    (hc : ∀ y ∈ S, ∀ d ∈ U, DifferentiableAt ℝ (fun r => W ((r, d), 0)) y ∧
      ‖fderiv ℝ (fun r => W ((r, d), 0)) y‖ ≤ 1 / 8)
    (hm : ∀ y ∈ S, ∀ d ∈ U, DifferentiableAt ℝ (fun b =>
      fderiv ℝ (fun r => W ((r, b), 0)) y) d ∧
        ‖fderiv ℝ (fun b => fderiv ℝ (fun r => W ((r, b), 0)) y) d‖ ≤ 1 / 8)
    (hW : DifferentiableAt ℝ W ((x, θ), 0))
    (hp : fderiv ℝ W ((x, θ), 0) (0, 1) ∈ Ioc 0 (5 / 4))
    (hu : DifferentiableAt ℝ u (x, θ)) (hz : u (x, θ) = 0)
    (heq : ∀ᶠ p in 𝓝 (x, θ), W (p, u p) = ⟪e p.2, p.1⟫) :
    ‖x‖ / 2 ≤ ‖fderiv ℝ (fun d => u (x, d)) θ‖ := by
  have ht := mem_of_mem_nhds hθ
  have hb := parameter_derivative_le (v := fun y d => W ((y, d), 0))
    (η := 1 / 8) (by norm_num) hS h0 hx hU hθ hv (fun y hy d h => (hc y hy d h).1) hm
  have hj : |⟪e θ, x⟫| ≤ 1 / 8 * ‖x‖ := by
    have hg := hS.norm_image_sub_le_of_norm_fderiv_le (f := fun y => W ((y, θ), 0))
      (fun y h => (hc y h θ ht).1) (fun y h => (hc y h θ ht).2) h0 hx
    have hr : W ((x, θ), u (x, θ)) = ⟪e θ, x⟫ := heq.self_of_nhds
    rw [hz] at hr
    rwa [hr, hv θ ht, sub_zero, sub_zero, Real.norm_eq_abs] at hg
  refine direction_estimate he hp hL hj hb ?_
  let V : D × ℝ → ℝ := fun w => W ((x, w.1), w.2)
  let a : D → ℝ := fun d => u (x, d)
  have hi := (hasFDerivAt_const (𝕜 := ℝ) x θ).prodMk (hasFDerivAt_id θ)
  have hV := hW.hasFDerivAt.comp (θ, (0 : ℝ)) (f := fun w : D × ℝ => ((x, w.1), w.2))
    (((hasFDerivAt_const x _).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hdV : DifferentiableAt ℝ V (θ, a θ) := by
    rw [show a θ = 0 from hz]
    exact hV.differentiableAt
  have hder : fderiv ℝ V (θ, a θ) (0, 1) = fderiv ℝ W ((x, θ), 0) (0, 1) := by
    rw [show a θ = 0 from hz]
    exact DFunLike.congr_fun hV.fderiv (0, 1)
  have ha : DifferentiableAt ℝ a θ := (hu.hasFDerivAt.comp θ hi).differentiableAt
  have hd' := hd.hasFDerivAt.inner ℝ (hasFDerivAt_const x θ)
  have hf := fderiv_implicit_height ha hd'.differentiableAt hdV
    (hder.trans_ne hp.1.ne') (hi.continuousAt.eventually heq)
  rw [hder, show a θ = 0 from hz] at hf
  have hg : DifferentiableAt ℝ (fun d => W ((x, d), 0)) θ :=
    (hW.hasFDerivAt.comp θ (hi.prodMk (hasFDerivAt_const 0 θ))).differentiableAt
  intro w
  change fderiv ℝ a θ w = _
  rw [hf]
  erw [(hd'.fun_sub hg.hasFDerivAt).fderiv]
  simp [fderivInnerCLM_apply]

end Direction

section Normals

open InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : D → E} {W : (E × D) × ℝ → ℝ} {u : E × D → ℝ} {p : E × D}

private theorem normalize_smooth {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (normalize : E → E) v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

private theorem normalize_graph_bound {v n : E} (hn : ‖n‖ = 1) (hv : ‖v‖ < 1) :
    n - v ≠ 0 ∧ ‖normalize (n - v) - n‖ ≤ 2 * ‖v‖ := by
  have h : n - v ≠ 0 := sub_ne_zero.mpr (fun he => hv.ne (he ▸ hn))
  refine ⟨h, ?_⟩
  have hs : ‖normalize (n - v) - (n - v)‖ ≤ ‖v‖ := by
    have he : normalize (n - v) - (n - v) = (1 - ‖n - v‖) • normalize (n - v) := by
      rw [sub_smul, one_smul, norm_smul_normalize]
    rw [he, norm_smul, norm_normalize h, mul_one, Real.norm_eq_abs]
    simpa only [hn, sub_sub_cancel] using abs_norm_sub_norm_le n (n - v)
  calc
    _ ≤ ‖normalize (n - v) - (n - v)‖ + ‖n - v - n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖v‖ := by
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, two_mul]
      exact add_le_add_left hs _

variable [CompleteSpace E]

/-- The spatial gradient is a positive multiple of the graph conormal.
Only first differentiability at the point is needed. -/
theorem gradient_implicit_height
    (hu : DifferentiableAt ℝ u p) (hW : DifferentiableAt ℝ W (p, u p))
    (hp : 0 < fderiv ℝ W (p, u p) (0, 1))
    (heq : ∀ᶠ r in 𝓝 p, W (r, u r) = ⟪e r.2, r.1⟫) :
    gradient (fun y => u (y, p.2)) p.1 = (fderiv ℝ W (p, u p) (0, 1))⁻¹ •
      (e p.2 - gradient (fun y => W ((y, p.2), u p)) p.1) := by
  let V : E × ℝ → ℝ := fun w => W ((w.1, p.2), w.2)
  let a : E → ℝ := fun y => u (y, p.2)
  have hi := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 _)
  have hV := hW.hasFDerivAt.comp (p.1, u p) (f := fun w : E × ℝ => ((w.1, p.2), w.2))
    ((hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)).prodMk hasFDerivAt_snd)
  have hdV : DifferentiableAt ℝ V (p.1, a p.1) := hV.differentiableAt
  have hder : fderiv ℝ V (p.1, a p.1) (0, 1) = fderiv ℝ W (p, u p) (0, 1) :=
    DFunLike.congr_fun hV.fderiv (0, 1)
  have ha : DifferentiableAt ℝ a p.1 := (hu.hasFDerivAt.comp p.1 hi).differentiableAt
  have hz : HasFDerivAt (fun y => ⟪e p.2, y⟫) (toDual ℝ E (e p.2)) p.1 :=
    (toDual ℝ E (e p.2)).hasFDerivAt
  have hf := fderiv_implicit_height ha hz.differentiableAt hdV
    (hder.trans_ne hp.ne') (hi.continuousAt.eventually heq)
  rw [hder] at hf
  have hg : DifferentiableAt ℝ (fun y => W ((y, p.2), u p)) p.1 :=
    (hW.hasFDerivAt.comp p.1 (hi.prodMk (hasFDerivAt_const _ _))).differentiableAt
  change gradient a p.1 = _
  rw [gradient, hf]
  erw [(hz.fun_sub hg.hasFDerivAt).fderiv]
  rw [map_smul, map_sub, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Joint C¹ regularity, the explicit unit normal and a uniform zeroth
order bound. No second derivatives of the implicit height occur. -/
theorem normalized_gradient_regular
    (he : ContDiffAt ℝ 1 e p.2) (hn : ‖e p.2‖ = 1)
    (hu : ContDiffAt ℝ 1 u p)
    (hW : ∀ᶠ r in 𝓝 p, DifferentiableAt ℝ W (r, u r) ∧
      0 < fderiv ℝ W (r, u r) (0, 1) ∧ W (r, u r) = ⟪e r.2, r.1⟫)
    (hg : ContDiffAt ℝ 1 (fun w : (E × D) × ℝ =>
      fderiv ℝ (fun y => W ((y, w.1.2), w.2)) w.1.1) (p, u p))
    (hs : ‖fderiv ℝ (fun y => W ((y, p.2), u p)) p.1‖ < 1) :
    let N := fun r : E × D => normalize (gradient (fun y => u (y, r.2)) r.1)
    let G := gradient (fun y => W ((y, p.2), u p)) p.1
    N p = normalize (e p.2 - G) ∧ ‖N p‖ = 1 ∧ ‖N p - e p.2‖ ≤ 2 * ‖G‖ ∧
      ContDiffAt ℝ 1 N p := by
  let G := fun r : E × D => gradient (fun y => W ((y, r.2), u r)) r.1
  let N := fun r : E × D => normalize (gradient (fun y => u (y, r.2)) r.1)
  have heq : N =ᶠ[𝓝 p] fun r => normalize (e r.2 - G r) := by
    filter_upwards [hu.eventually (by norm_num), eventually_eventually_nhds.mpr hW] with r hr h
    obtain ⟨hd, hp, _⟩ := h.self_of_nhds
    unfold N G
    rw [gradient_implicit_height (e := e) (hr.differentiableAt one_ne_zero) hd hp
      (h.mono fun _ hw => hw.2.2), normalize_smul_of_pos (inv_pos.mpr hp)]
  have hc : ContDiffAt ℝ 1 G p :=
    (toDual ℝ E).symm.contDiff.contDiffAt.comp p
      (hg.comp p (f := fun r => (r, u r)) (contDiffAt_id.prodMk hu))
  have hsmall : ‖G p‖ < 1 := by
    unfold G gradient
    rw [LinearIsometryEquiv.norm_map]
    exact hs
  obtain ⟨h0, hb⟩ := normalize_graph_bound hn hsmall
  have he' : ContDiffAt ℝ 1 (fun r : E × D => e r.2) p := he.comp p contDiffAt_snd
  have hj : ContDiffAt ℝ 1 N p :=
    ((normalize_smooth h0).comp p (f := fun r => e r.2 - G r)
      (he'.sub hc)).congr_of_eventuallyEq heq
  have hN : N p = normalize (e p.2 - G p) := heq.self_of_nhds
  refine ⟨hN, ?_, ?_, hj⟩
  · change ‖N p‖ = 1
    rw [hN, norm_normalize h0]
  · change ‖N p - e p.2‖ ≤ 2 * ‖G p‖
    rw [hN]
    exact hb

end Normals

section Uniformity

variable (E D : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]

/-- Uniform parameter C¹ control on each family of charts with bounded
direction derivative. Apply this with g equal to the spatial graph gradient
evaluated at the implicit label, and N the normalized spatial gradient. -/
theorem normalized_direction_close (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (e g N : D → E) (d : D), DifferentiableAt ℝ e d →
      DifferentiableAt ℝ g d → (∀ᶠ b in 𝓝 d, ‖e b‖ = 1) →
      (∀ᶠ b in 𝓝 d, N b = normalize (e b - g b)) →
      ‖fderiv ℝ e d‖ ≤ M → ‖g d‖ < δ → ‖fderiv ℝ g d‖ < δ →
      ‖N d - e d‖ + ‖fderiv ℝ N d - fderiv ℝ e d‖ < ε := by
  let K : Set (E × (D →L[ℝ] E)) :=
    (Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 (M + 1)) ∩ {p | 1 / 2 ≤ ‖p.1‖}
  let F : E × (D →L[ℝ] E) → D →L[ℝ] E :=
    fun p => (fderiv ℝ (normalize : E → E) p.1).comp p.2
  have hk : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const continuous_fst.norm)
  have hc : ContinuousOn F K := by
    intro p hp
    have hne := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hp.2)
    exact (((normalize_smooth hne).continuousAt_fderiv one_ne_zero |>.comp
      (f := Prod.fst) continuousAt_fst).clm_comp continuousAt_snd).continuousWithinAt
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  refine ⟨min r (min (1 / 2) (ε / 4)), lt_min hr (lt_min (by norm_num)
    (div_pos hε (by norm_num))), ?_⟩
  intro e g N d he hg hunit hN hM hs hd
  obtain ⟨hsr, h1, hε'⟩ := (show ‖g d‖ < r ∧ ‖g d‖ < 1 / 2 ∧ ‖g d‖ < ε / 4 by
    simpa only [lt_min_iff] using hs)
  have hd' := lt_min_iff.mp (lt_min_iff.mp hd).2
  have hn := hunit.self_of_nhds
  obtain ⟨hne, hb⟩ := normalize_graph_bound hn (show ‖g d‖ < 1 by linarith)
  have hK : (e d, fderiv ℝ e d) ∈ K := by
    simp only [K, mem_inter_iff, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hK' : (e d - g d, fderiv ℝ e d - fderiv ℝ g d) ∈ K := by
    simp only [K, mem_inter_iff, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
    refine ⟨⟨(norm_sub_le _ _).trans (by linarith),
      (norm_sub_le _ _).trans (by linarith)⟩, ?_⟩
    exact (show 1 / 2 ≤ ‖e d‖ - ‖g d‖ by linarith).trans (norm_sub_norm_le _ _)
  have hclose := h _ hK' _ hK (by
    rw [Prod.dist_eq]
    simp only [dist_eq_norm, sub_right_comm (e d) (g d) (e d),
      sub_right_comm (fderiv ℝ e d) _ (fderiv ℝ e d), sub_self, zero_sub, norm_neg, max_lt_iff]
    exact ⟨hsr, (lt_min_iff.mp hd).1⟩)
  have hcong : N =ᶠ[𝓝 d] normalize ∘ (fun b => e b - g b) := hN
  have heq : e =ᶠ[𝓝 d] normalize ∘ e := hunit.mono fun _ hw =>
    (normalize_eq_self_of_norm_eq_one hw).symm
  have hde : fderiv ℝ e d = F (e d, fderiv ℝ e d) :=
    heq.fderiv_eq.trans ((((normalize_smooth (norm_ne_zero_iff.mp
      (hn.trans_ne one_ne_zero))).differentiableAt one_ne_zero).hasFDerivAt.comp d
        he.hasFDerivAt).fderiv)
  have hdN : fderiv ℝ N d = F (e d - g d, fderiv ℝ e d - fderiv ℝ g d) :=
    hcong.fderiv_eq.trans (((normalize_smooth hne).differentiableAt one_ne_zero).hasFDerivAt.comp d
      (he.hasFDerivAt.fun_sub hg.hasFDerivAt)).fderiv
  rw [dist_eq_norm] at hclose
  rw [hN.self_of_nhds, hdN]
  rw [← hde] at hclose
  linarith only [hclose, hb, hε']

end Uniformity

end RemovableSingularityLean.FiniteGenus
