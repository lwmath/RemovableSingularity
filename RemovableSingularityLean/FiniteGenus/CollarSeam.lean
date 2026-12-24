/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarTotal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Vector coordinates across the collar seam

§3. The half-plane chart has coordinates (1 - (c g + a), Q).
Its base differential and the strip differential agree on tangent vectors
at the chosen center. At other feet the normal scale and shear can change.
Interpolate the two fiber maps on the first quarter of the collar, leaving
product coordinates unchanged near the new zeros and the outer boundary.
These continuous frames on the planes at the feet do not require a second
derivative of the rounding function.
-/

public section

open Set Metric Filter Topology NormedSpace ContinuousMap
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

local notation "Pair" => ℝ × ℝ
local notation "Coord" => ℝ × ℝ × ℝ
local notation "H₂" => EuclideanHalfSpace 2

variable {S : Set E3} {g f : E3 → ℝ} {x v n : E3} {c : ℝ} {Q : E3 →L[ℝ] ℝ}

local notation "D" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y ≤ 0)
local notation "Y" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y = 0)
local notation "M" => collaredCut D Y

/-- Differential of the base chart with the first coordinate pointing inward. -/
@[expose] noncomputable def seamBase (g : E3 → ℝ) (c : ℝ) (Q : E3 →L[ℝ] ℝ)
    (x : E3) : E3 →L[ℝ] Pair :=
  (-(c • fderiv ℝ g x)).prod Q

/-- The strip coordinates are minus the outward speed and the edge coordinate
of the tangential component. -/
@[expose] noncomputable def seamProduct (Q : E3 →L[ℝ] ℝ) (n : E3) : E3 →L[ℝ] Pair :=
  (-(innerSL ℝ n)).prod (Q.comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ n).smulRight n))

theorem seamProduct_apply (Q : E3 →L[ℝ] ℝ) (n v : E3) :
    seamProduct Q n v = (-(collarSplit n v).2, Q (collarSplit n v).1) := rfl

theorem seamBase_hasFDerivAt (hg : ContDiffAt ℝ 1 g x) (c : ℝ) (Q : E3 →L[ℝ] ℝ) :
    HasFDerivAt (fun y => (1 - c * g y, Q y)) (seamBase g c Q x) x :=
  (((hg.differentiableAt one_ne_zero).hasFDerivAt.const_smul c).const_sub 1).prodMk Q.hasFDerivAt

/-- The two formulas coincide at a calibrated center on the true tangent plane. -/
theorem seamBase_eq_product (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hn : surfaceProjection hs x (gradient g x) ≠ 0)
    (hscale : c * fderiv ℝ g x (outerNormal hs g x) = 1)
    (hQ : Q (outerNormal hs g x) = 0) (hv : fderiv ℝ f x v = 0) :
    seamBase g c Q x v = seamProduct Q (outerNormal hs g x) v := by
  let η := outerNormal hs g x
  have he := (collarSplit_tangent hs hx hf hn hv).2.2
  change (-(c * fderiv ℝ g x v), Q v) = (-(collarSplit η v).2, Q (v - ⟪η, v⟫ • η))
  rw [he, mul_left_comm, hscale, mul_one, map_sub, map_smul, show Q η = 0 from hQ,
    smul_zero, sub_zero]

/-- At height zero use the base differential and at positive height use
the product coordinates. This expression depends on the centered chart. -/
@[expose] noncomputable def seamRaw (g : E3 → ℝ) (η : E3 → E3) (c : ℝ)
    (Q : E3 →L[ℝ] ℝ) (z : E3 × ℝ) : E3 →L[ℝ] Pair :=
  if z.2 = 0 then seamBase g c Q z.1 else seamProduct Q (η z.1)

private theorem seamBase_continuousAt (hg : ContDiffAt ℝ 1 g x)
    (c : ℝ) (Q : E3 →L[ℝ] ℝ) : ContinuousAt (seamBase g c Q) x := by
  apply continuousAt_clm_apply.mpr
  intro w
  exact ((continuousAt_const (y := c)).mul
    ((hg.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := w)))).neg.prodMk
      continuousAt_const

private theorem seamProduct_continuous (Q : E3 →L[ℝ] ℝ) : Continuous (seamProduct Q) := by
  apply continuous_clm_apply.mpr
  intro w
  simp only [seamProduct_apply, collarSplit]
  fun_prop

/-- Continuity of the unadjusted coordinate expression at the center.
The vector may vary over the whole collared cut. -/
theorem seamRaw_continuousWithinAt (hs : embedded_surface S) (hx : x ∈ Y)
    (hf : defines_surface_at 2 f S x) (hg : ContDiffAt ℝ 1 g x)
    (hn : surfaceProjection hs x (gradient g x) ≠ 0)
    (hscale : c * fderiv ℝ g x (outerNormal hs g x) = 1)
    (hQ : Q (outerNormal hs g x) = 0)
    {V : E3 × ℝ → E3} (hV : ContinuousWithinAt V M (x, 0))
    (hv : fderiv ℝ f x (V (x, 0)) = 0) :
    ContinuousWithinAt (fun z => seamRaw g (outerNormal hs g) c Q z (V z)) M (x, 0) := by
  have hfst : MapsTo Prod.fst M S := fun _ h => h.elim (fun h => h.1.1) (fun h => h.1.1)
  have he := (outerNormal_continuousWithinAt hs hx.1 hg hn).comp
    (continuousWithinAt_fst (p := (x, (0 : ℝ)))) hfst
  have hp := ((seamProduct_continuous Q).continuousAt.comp_continuousWithinAt he).clm_apply hV
  have hb := ((seamBase_continuousAt hg c Q).comp_continuousWithinAt
    (continuousWithinAt_fst (s := M) (p := (x, (0 : ℝ))))).clm_apply hV
  have heq := seamBase_eq_product hs hx.1 hf hn hscale hQ hv
  have hp' : Tendsto (fun z => seamProduct Q (outerNormal hs g z.1) (V z))
      (𝓝[M] (x, 0)) (𝓝 (seamBase g c Q x (V (x, 0)))) := by rw [heq]; exact hp
  simp only [seamRaw, ContinuousWithinAt, ite_true]
  refine (Tendsto.if' (p := fun z => z.2 = 0) hb hp').congr' ?_
  filter_upwards with z
  split <;> rfl

/-- A linear frame on the foot plane. The interpolation changes the
coordinates, leaving the geometric vector at the foot unchanged. -/
@[expose] noncomputable def seamFrame (g : E3 → ℝ) (η : E3 → E3) (c : ℝ)
    (Q : E3 →L[ℝ] ℝ) (z : E3 × ℝ) : E3 →L[ℝ] Pair :=
  let t := min 1 (4 * z.2)
  (1 - t) • seamBase g c Q z.1 + t • seamProduct Q (η z.1)

theorem seamFrame_base (g : E3 → ℝ) (η : E3 → E3) (c : ℝ)
    (Q : E3 →L[ℝ] ℝ) (x : E3) :
    seamFrame g η c Q (x, 0) = seamBase g c Q x := by
  simp [seamFrame]

theorem seamFrame_product {z : E3 × ℝ} (ha : 1 / 4 ≤ z.2) (g : E3 → ℝ)
    (η : E3 → E3) (c : ℝ) (Q : E3 →L[ℝ] ℝ) :
    seamFrame g η c Q z = seamProduct Q (η z.1) := by
  simp [seamFrame, min_eq_left (show 1 ≤ 4 * z.2 by linarith)]

/-- A single continuous family of fiber coordinates on the union of
the base and the closed strip, including all neighboring seam points. -/
theorem seamFrame_continuousOn (hs : embedded_surface S)
    (hd : IsCompact D) (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0)
    (c : ℝ) (Q : E3 →L[ℝ] ℝ) : ContinuousOn (seamFrame g (outerNormal hs g) c Q) M := by
  have hyd : Y ⊆ D := fun _ h => ⟨h.1, h.2.le⟩
  have hb : ContinuousOn (seamBase g c Q) D := fun y hy =>
    (seamBase_continuousAt (hg y hy) c Q).continuousWithinAt
  have h₀ : ContinuousOn (seamFrame g (outerNormal hs g) c Q) (D ×ˢ ({0} : Set ℝ)) := by
    refine (hb.comp (continuousOn_fst (s := D ×ˢ ({0} : Set ℝ))) (fun _ hz => hz.1)).congr ?_
    rintro ⟨y, a⟩ ⟨_, ha⟩
    change a = 0 at ha
    subst a
    exact seamFrame_base _ _ _ _ _
  have he : ContinuousOn (outerNormal hs g) Y := fun y hy =>
    (outerNormal_continuousWithinAt hs hy.1 (hg _ (hyd hy)) (hn _ hy)).mono fun _ h => h.1
  have h₁ : ContinuousOn (seamFrame g (outerNormal hs g) c Q) (Y ×ˢ Icc 0 1) := by
    have ht : ContinuousOn (fun z : E3 × ℝ => min 1 (4 * z.2)) (Y ×ˢ Icc 0 1) := by fun_prop
    exact ((continuousOn_const.sub ht).smul (hb.comp continuousOn_fst fun _ h => hyd h.1)).add
      (ht.smul ((seamProduct_continuous Q).comp_continuousOn
        (he.comp continuousOn_fst fun _ h => h.1)))
  exact h₀.union_of_isClosed h₁ (hd.isClosed.prod isClosed_singleton)
    ((compact_sublevel_edge hd hg).isClosed.prod isClosed_Icc)

/-- On tangent vectors the first coordinate is a strictly positive
multiple of minus the product speed. The edge coordinate may shear. -/
theorem seamFrame_normal (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hn : surfaceProjection hs x (gradient g x) ≠ 0)
    (hc : 0 < c) (Q : E3 →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a) :
    let η := outerNormal hs g
    ∃ b : ℝ, 0 < b ∧ ∀ v, fderiv ℝ f x v = 0 →
      (seamFrame g η c Q (x, a) v).1 = -(b * ⟪η x, v⟫) := by
  intro η
  let t := min 1 (4 * a)
  have ht : 0 ≤ t := le_min zero_le_one (mul_nonneg (by norm_num) ha)
  have ht' : t ≤ 1 := min_le_left _ _
  have hp : 0 < c * fderiv ℝ g x (η x) :=
    mul_pos hc (outerNormal_outward hs hx hf hn).2.2.1
  refine ⟨(1 - t) * (c * fderiv ℝ g x (η x)) + t, ?_, ?_⟩
  · rcases ht'.eq_or_lt with he | hl
    · rw [he, sub_self, zero_mul, zero_add]
      exact zero_lt_one
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hl) hp) ht
  intro w hw
  change (1 - t) * -(c * fderiv ℝ g x w) + t * -⟪η x, w⟫ = _
  have he : fderiv ℝ g x w = ⟪η x, w⟫ * fderiv ℝ g x (η x) :=
    (collarSplit_tangent hs hx hf hn hw).2.2
  rw [he]
  ring

private theorem seamFrame_on_edge_tangent (hg : fderiv ℝ g x v = 0)
    (η : E3 → E3) (hn : ⟪η x, v⟫ = 0) (c a : ℝ) (Q : E3 →L[ℝ] ℝ) :
    seamFrame g η c Q (x, a) v = (0, Q v) := by
  have hb : seamBase g c Q x v = (0, Q v) := by
    change (-(c * fderiv ℝ g x v), Q v) = _
    rw [hg, mul_zero, neg_zero]
  have hp : seamProduct Q (η x) v = (0, Q v) := by
    simp [seamProduct_apply, collarSplit, hn]
  let t := min 1 (4 * a)
  change (1 - t) • seamBase g c Q x v + t • seamProduct Q (η x) v = _
  rw [hb, hp, ← add_smul, sub_add_cancel, one_smul]

private theorem invertible_of_seam_kernel {L : E3 →L[ℝ] Coord} (h : ∀ v, L v = 0 → v = 0) :
    L.IsInvertible := by
  have hi : Function.Injective L := fun v w hv =>
    sub_eq_zero.mp (h (v - w) (by rw [map_sub, hv, sub_self]))
  have hb : Function.Bijective L :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp [E3, Module.finrank_prod])).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

/-- If (f,cg,Q) is regular at the foot, the augmented map is invertible
at every height above it. Hence the interpolated frame identifies the
tangent plane with the whole coordinate plane without introducing zeros. -/
theorem seamFrame_invertible (hs : embedded_surface S) (hc : 0 < c)
    {z : E3 × ℝ} (hz : z ∈ M) (hf : defines_surface_at 2 f S z.1)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0)
    (hr : ((fderiv ℝ f z.1).prod ((c • fderiv ℝ g z.1).prod Q)).IsInvertible) :
    ((fderiv ℝ f z.1).prod (seamFrame g (outerNormal hs g) c Q z)).IsInvertible := by
  rcases z with ⟨y, a⟩
  apply invertible_of_seam_kernel
  intro w hw
  obtain ⟨hwf, hw'⟩ := Prod.mk.inj
    (show (fderiv ℝ f y w, seamFrame g (outerNormal hs g) c Q (y, a) w) = (0, 0) from hw)
  suffices hh : c * fderiv ℝ g y w = 0 ∧ Q w = 0 by
    apply hr.injective
    rw [map_zero]
    exact Prod.ext hwf (Prod.ext hh.1 hh.2)
  rcases hz with h | h
  · have ha : a = 0 := h.2
    rw [ha, seamFrame_base] at hw'
    change (-(c * fderiv ℝ g y w), Q w) = (0, 0) at hw'
    exact ⟨neg_eq_zero.mp (Prod.mk.inj hw').1, (Prod.mk.inj hw').2⟩
  · have hy : y ∈ Y := h.1
    have hg := hn y hy
    obtain ⟨b, hb, he⟩ := seamFrame_normal hs hy.1 hf hg hc Q (a := a) h.2.1
    have hz' := he w hwf
    rw [hw'] at hz'
    have hperp : ⟪outerNormal hs g y, w⟫ = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp hz'.symm)).resolve_left hb.ne'
    have hwg : fderiv ℝ g y w = 0 := by
      rw [(collarSplit_tangent hs hy.1 hf hg hwf).2.2]
      simp only [collarSplit, hperp, zero_mul]
    rw [seamFrame_on_edge_tangent hwg _ hperp] at hw'
    exact ⟨by rw [hwg, mul_zero], congrArg Prod.snd hw'⟩

private theorem regular_seam_near (hf : defines_surface_at 2 f S x)
    (hg : ContDiffAt ℝ 1 g x)
    (hr : ((fderiv ℝ f x).prod ((c • fderiv ℝ g x).prod Q)).IsInvertible) :
    ∀ᶠ y in 𝓝 x, defines_surface_at 2 f S y ∧
      ((fderiv ℝ f y).prod ((c • fderiv ℝ g y).prod Q)).IsInvertible := by
  let L := fun y => (fderiv ℝ f y).prod ((c • fderiv ℝ g y).prod Q)
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  have hd := hc.continuousAt_fderiv (by norm_num)
  have hl : ContinuousAt L x := by
    apply continuousAt_clm_apply.mpr
    intro w
    exact (hd.clm_apply (continuousAt_const (y := w))).prodMk
      (((continuousAt_const (y := c)).mul ((hg.continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const (y := w)))).prodMk continuousAt_const)
  filter_upwards [hc.eventually (by norm_num), hd.eventually_ne (strict_surface_equation hf).2,
    hf.2.2.eventually_nhds, hl.eventually hr.eventually_nhds] with y hy hn he hi
  refine ⟨⟨contMDiffAt_iff_contDiffAt.mpr hy, ?_, he⟩, hi⟩
  intro hz
  rw [mfderiv_eq_fderiv] at hz
  exact hn (ContinuousLinearMap.ext fun v => DFunLike.congr_fun hz v)

/-- An actual half-plane chart with an invertible frame throughout its
source. Only the center is calibrated for the unadjusted strip differential. -/
theorem seamFrame_chart (hs : embedded_surface S) {z : M} (hx : z.val.1 ∈ Y)
    (hf : defines_surface_at 2 f S z.val.1) (hg : ContDiffAt ℝ 1 g z.val.1)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0) :
    let η := outerNormal hs g
    ∃ (c : ℝ) (Q : E3 →L[ℝ] ℝ) (b : OpenPartialHomeomorph M H₂),
      0 < c ∧ z ∈ b.source ∧ c * fderiv ℝ g z.val.1 (η z.val.1) = 1 ∧ Q (η z.val.1) = 0 ∧
      ∀ w ∈ b.source, (b w).val 0 = 1 - (c * g w.val.1 + w.val.2) ∧ (b w).val 1 = Q w.val.1 ∧
        defines_surface_at 2 f S w.val.1 ∧
        ((fderiv ℝ f w.val.1).prod (seamFrame g η c Q w.val)).IsInvertible := by
  intro η
  obtain ⟨c, Q, A, b, hc, hz, hd, he, hb⟩ := collar_chart_at_edge hs hx hf hg (hn _ hx)
  have ht := (strict_surface_equation hf).1.hasFDerivAt.prodMk
    (((hg.differentiableAt one_ne_zero).hasFDerivAt.const_smul c).prodMk Q.hasFDerivAt)
  have ha := hd.hasFDerivAt.unique ht
  have hr := regular_seam_near (c := c) (Q := Q) hf hg ⟨A, ha⟩
  have he' := (DFunLike.congr_fun ha (η z.val.1)).symm.trans he
  obtain ⟨O, hO, ho, hxO⟩ := _root_.mem_nhds_iff.mp hr
  let U := (fun w : M => w.val.1) ⁻¹' O
  have hu : IsOpen U := ho.preimage (continuous_fst.comp continuous_subtype_val)
  refine ⟨c, Q, b.restrOpen U hu, hc, ⟨hz, hxO⟩, congrArg (fun p : Coord => p.2.1) he',
    congrArg (fun p : Coord => p.2.2) he', ?_⟩
  intro w hw
  obtain ⟨hfw, hi⟩ := hO (show w.val.1 ∈ O from hw.2)
  exact ⟨(hb w hw.1).2.1, (hb w hw.1).2.2, hfw, seamFrame_invertible hs hc w.property hfw hn hi⟩

section Overlap

variable {L : E3 →L[ℝ] ℝ} {P R T : E3 →L[ℝ] Pair}

private theorem seam_ext (h : (L.prod P).IsInvertible) {A B : Pair →L[ℝ] Pair}
    (he : ∀ v, L v = 0 → A (P v) = B (P v)) : A = B := by
  apply ContinuousLinearMap.ext
  intro r
  obtain ⟨v, hv⟩ := h.surjective (0, r)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (show (L v, P v) = (0, r) from hv)
  rw [← h₂, he v h₁]

/-- On triple overlaps changes of coordinates compose, since each
acts on the same foot vector. -/
theorem seam_transition_comp (h : (L.prod P).IsInvertible) {A B C : Pair →L[ℝ] Pair}
    (ha : ∀ v, L v = 0 → A (P v) = R v)
    (hb : ∀ v, L v = 0 → B (R v) = T v)
    (hc : ∀ v, L v = 0 → C (P v) = T v) :
    B.comp A = C := by
  apply seam_ext h
  intro v hv
  rw [ContinuousLinearMap.comp_apply, ha v hv, hb v hv, hc v hv]

private theorem seam_kernel {k : E3 → ℝ} (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hk : defines_surface_at 2 k S x)
    (hv : fderiv ℝ f x v = 0) : fderiv ℝ k x v = 0 := by
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
  have hk' : defines_surface_at 1 k S x := ⟨hk.1.of_le (by norm_num), hk.2⟩
  have he := hf'.ker_eq hk' hx
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at he
  have he' : (fderiv ℝ f x).ker = (fderiv ℝ k x).ker := he
  exact show v ∈ (fderiv ℝ k x).ker by rw [← he']; exact hv

/-- On any common part of two chart sources there is a unique continuous
invertible change of fiber coordinates. The two charts can use different
defining equations for the surface. This also applies to the actual section
by tangency of the projected field. -/
theorem seamFrame_overlap {P R : E3 × ℝ → E3 →L[ℝ] Pair} {k : E3 → ℝ}
    (U : Set M) (hp : ContinuousOn P M) (hr : ContinuousOn R M)
    (h₁ : ∀ w ∈ U, defines_surface_at 2 f S w.val.1 ∧
      ((fderiv ℝ f w.val.1).prod (P w.val)).IsInvertible)
    (h₂ : ∀ w ∈ U, defines_surface_at 2 k S w.val.1 ∧
      ((fderiv ℝ k w.val.1).prod (R w.val)).IsInvertible) :
    ∃! A : U → Pair →L[ℝ] Pair, Continuous A ∧ ∀ w : U, (A w).IsInvertible ∧
      ∀ l, defines_surface_at 2 l S w.val.val.1 →
        ∀ v, fderiv ℝ l w.val.val.1 v = 0 → A w (P w.val.val v) = R w.val.val v := by
  let i := fun w : U => w.val.val
  let H := fun w : U => (fderiv ℝ f (i w).1).prod (P (i w))
  let j := ContinuousLinearMap.inr ℝ ℝ Pair
  let A := fun w : U => (R (i w)).comp ((H w).inverse.comp j)
  have hi : Continuous i := continuous_subtype_val.comp continuous_subtype_val
  have hm : ∀ w, i w ∈ M := fun w => w.val.property
  have hx (w) : (i w).1 ∈ S := (hm w).elim (fun h => h.1.1) (fun h => h.1.1)
  have hinv (w : U) : (H w).IsInvertible := (h₁ _ w.property).2
  have he (w : U) (v) (hv : fderiv ℝ f (i w).1 v = 0) : A w (P (i w) v) = R (i w) v := by
    have hh : j (P (i w) v) = H w v := Prod.ext hv.symm rfl
    change R (i w) ((H w).inverse (j (P (i w) v))) = _
    rw [hh, (hinv w).inverse_apply_self]
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · have hc : Continuous H := by
      apply continuous_clm_apply.mpr
      intro v
      have hd : Continuous (fun w : U => fderiv ℝ f (i w).1) := by
        apply continuous_iff_continuousAt.mpr
        intro w
        have hf : ContDiffAt ℝ 2 f (i w).1 :=
          contMDiffAt_iff_contDiffAt.mp (h₁ _ w.property).1.1
        exact (hf.continuousAt_fderiv (by norm_num)).comp
          (f := fun z : U => (i z).1) hi.fst.continuousAt
      exact (hd.clm_apply continuous_const).prodMk
        ((hp.comp_continuous hi hm).clm_apply continuous_const)
    have hc' : Continuous (fun w => (H w).inverse) := by
      apply continuous_iff_continuousAt.mpr
      intro w
      exact ((hinv w).contDiffAt_map_inverse (n := 1)).continuousAt.comp hc.continuousAt
    exact (hr.comp_continuous hi hm).clm_comp (hc'.clm_comp continuous_const)
  · intro w
    obtain ⟨hf, _⟩ := h₁ _ w.property
    obtain ⟨hk, hR⟩ := h₂ _ w.property
    refine ⟨?_, fun l hl v hv => he w v (seam_kernel (hx w) hl hf hv)⟩
    have ha : Function.Injective (A w) := by
      intro p q hpq
      obtain ⟨v, hv⟩ := (hinv w).surjective (0, p)
      obtain ⟨u, hu⟩ := (hinv w).surjective (0, q)
      obtain ⟨hv₁, hv₂⟩ := Prod.mk.inj (show (fderiv ℝ f (i w).1 v, P (i w) v) = (0, p) from hv)
      obtain ⟨hu₁, hu₂⟩ := Prod.mk.inj (show (fderiv ℝ f (i w).1 u, P (i w) u) = (0, q) from hu)
      rw [← hv₂, ← hu₂, he w v hv₁, he w u hu₁] at hpq
      have hvu := hR.injective (show _ = _ from Prod.ext
        ((seam_kernel (hx w) hf hk hv₁).trans (seam_kernel (hx w) hf hk hu₁).symm) hpq)
      exact hv₂.symm.trans ((congrArg (P (i w)) hvu).trans hu₂)
    have hb : Function.Bijective (A w) :=
      ⟨ha, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (A w).toLinearMap) rfl).mp ha⟩
    exact ⟨(LinearEquiv.ofBijective (A w).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  · intro B hB
    funext w
    apply seam_ext (h₁ _ w.property).2
    exact fun v hv => ((hB.2 w).2 f (h₁ _ w.property).1 v hv).trans (he w v hv).symm

end Overlap

/-- The extension is tangent to the foot plane also on the part of
the base away from the seam, where the conormal need not exist. -/
theorem seam_glued_tangent (hs : embedded_surface S) {z : E3 × ℝ} (hz : z ∈ M)
    (hf : defines_surface_at 2 f S z.1)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0)
    (u : E3 → ℝ) (ε c : ℝ) :
    fderiv ℝ f z.1 (gluedField (cutField hs u ε) (outerNormal hs g) c z) = 0 := by
  rcases z with ⟨y, a⟩
  rcases hz with h | h
  · have ha : a = 0 := h.2
    subst a
    rw [gluedField_base, seamField, map_smul, cutField_tangent hs h.1.1 hf, smul_zero]
  · exact gluedField_tangent hs h.1.1 hf (hn _ h.1) u ε c a

variable {u : E3 → ℝ} {t R : ℝ}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "Z" => surface_critical S 0 R u

/-- At one common scale and cutoff for the actual rounded superlevel,
the raw field is continuous at each chosen center. The interpolated field
is continuous across all seams at once and has exactly the same zeros in
the chart. Its frame satisfies the hypotheses of `seamFrame_overlap`.
No differentiability of the half-plane chart changes is asserted. -/
theorem collared_superlevel_seams (hs : embedded_surface S)
    (h0 : (0 : E3) ∉ S) (hR : 0 < R) (hr : regular_radius S 0 R)
    (ht : regular_height S 0 R u t) (hc : IsCompact (superlevel S 0 R u t))
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (hN : ∀ x ∈ W, ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hoff : ∀ x ∈ Z, dist x 0 < R) (hb : (rim_critical S 0 R u).Finite)
    (hk : {x ∈ Z | t ≤ u x}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      let X := cutField hs u 1
      let g := roundedCut u t R δ
      let Dδ := {x ∈ S | g x ≤ 0}
      let Yδ := {x ∈ S | g x = 0}
      let Mδ := collaredCut Dδ Yδ
      let η := outerNormal hs g
      IsCompact Mδ ∧ Nonempty ((superlevel S 0 R u t) ≃ₕ Mδ) ∧
      (∃ C : ChartedSpace H₂ Mδ, ∀ b ∈ C.atlas,
        ∀ w ∈ b.source, (b w).val 0 = 0 ↔ w.val.2 = 1) ∧
      boundary_faces hs R X η Yδ ∧
      (∀ x ∈ Yδ, X x ≠ 0 ∧ ‖η x‖ = 1) ∧ (∀ x ∈ Z, t ≤ u x → g x < 0) ∧
      ∃ c : ℝ, 0 < c ∧ (∀ x ∈ Yδ, c < ‖X x‖) ∧
        let V := gluedField X η c
        ContinuousOn V Mδ ∧
        (∀ x ∈ Yδ, collarSplit (η x) (V (x, 1)) = (0, 1)) ∧
        (∃ h : {z ∈ Mδ | V z = 0}.Finite, ∀ J : E3 × ℝ → ℝ,
          (∀ x ∈ {y ∈ Z | t ≤ u y}, J (x, 0) < 0) →
          (∑ z ∈ h.toFinset, determinant_sign (J z)) ≤
            ((rim_critical S 0 R u).ncard : ℤ) - {y ∈ Z | t ≤ u y}.ncard) ∧
        ∀ x, ∀ hx : x ∈ Yδ, ∃ (f : E3 → ℝ) (s : ℝ) (Q : E3 →L[ℝ] ℝ)
            (b : OpenPartialHomeomorph Mδ H₂),
          let P := seamFrame g η s Q
          0 < s ∧ (⟨(x, 0), Or.inr ⟨hx, le_rfl, zero_le_one⟩⟩ : Mδ) ∈ b.source ∧
          ContinuousWithinAt (fun z => seamRaw g η s Q z (V z)) Mδ (x, 0) ∧
          ContinuousOn P Mδ ∧ ContinuousOn (fun z => P z (V z)) Mδ ∧
          ∀ w ∈ b.source, (b w).val 0 = 1 - (s * g w.val.1 + w.val.2) ∧
            (b w).val 1 = Q w.val.1 ∧ defines_surface_at 2 f S w.val.1 ∧
            ((fderiv ℝ f w.val.1).prod (P w.val)).IsInvertible ∧
            fderiv ℝ f w.val.1 (V w.val) = 0 ∧ (P w.val (V w.val) = 0 ↔ V w.val = 0) := by
  obtain ⟨d, hd, hall⟩ := collared_superlevel hs h0 hR hr ht hc hu hN hoff hb hk
  refine ⟨d, hd, ?_⟩
  intro δ hδ hsmall X g Dδ Yδ Mδ η
  obtain ⟨hcompact, he, hatlas, hfaces, hunit, hstrict, c, hp, hcut, hV, _, hout, _, hsum⟩ :=
    hall δ hδ hsmall
  have hd' : IsCompact Dδ := compact_roundedCut hδ h0 hc hu
  have hg (x) (hx : x ∈ Dδ) : ContDiffAt ℝ 1 g x :=
    roundedCut_contDiffAt (hu _ (roundedCut_subset hδ hx).1) (fun he => h0 (he ▸ hx.1))
  have hn (x) (hx : x ∈ Yδ) : surfaceProjection hs x (gradient g x) ≠ 0 := by
    intro hz
    have hu' : ‖outerNormal hs g x‖ = 1 := (hunit x hx).2
    simp [outerNormal, hz] at hu'
  refine ⟨hcompact, he, hatlas, hfaces, hunit, fun x hx ht' => hstrict x ⟨hx, ht'⟩,
    c, hp, hcut, hV, hout, hsum, ?_⟩
  intro x hx
  let z : Mδ := ⟨(x, 0), Or.inr ⟨hx, le_rfl, zero_le_one⟩⟩
  obtain ⟨f, hf⟩ := hs x hx.1
  have hg' := hg x ⟨hx.1, hx.2.le⟩
  obtain ⟨s, Q, b, hs', hz, hscale, hQ, hchart⟩ :=
    seamFrame_chart (z := z) hs hx hf hg' hn
  have hP := seamFrame_continuousOn hs hd' hg hn s Q
  have hv := seam_glued_tangent hs z.property hf hn u 1 c
  refine ⟨f, s, Q, b, hs', hz, seamRaw_continuousWithinAt hs hx hf hg' (hn x hx)
    hscale hQ (hV _ z.property) hv, hP, hP.clm_apply hV, ?_⟩
  intro w hw
  obtain ⟨h₁, h₂, hf', hi⟩ := hchart w hw
  have ht' := seam_glued_tangent hs w.property hf' hn u 1 c
  refine ⟨h₁, h₂, hf', hi, ht', ?_, fun h => by rw [h, map_zero]⟩
  intro h
  apply hi.injective
  rw [map_zero]
  exact Prod.ext ht' h

end RemovableSingularityLean.FiniteGenus
