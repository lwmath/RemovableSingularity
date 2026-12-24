/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FieldRim
public import RemovableSingularityLean.FiniteGenus.IndexEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Zeros of the actual vector field on the attached collar

§3. Use a vector in the tangent plane at the foot point
to represent the collar field, with the conormal representing the
outward coordinate. This avoids any global choice of a tangent on
the boundary. The local matrix is computed in a regular rim arc.
-/

public section

open Set Metric Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S Y : Set E3} {u : E3 → ℝ} {x : E3} {R ε : ℝ} {X η : E3 → E3}

local notation "rad" => (fun y : E3 => dist y 0)
local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "K" => (insert (0 : E3) W : Set E3)

/-- Ambient representation, using the same frame at every height of
the collar segment. The input η is the outward unit conormal. -/
@[expose] noncomputable def collarVector (X η : E3 → E3) (z : E3 × ℝ) : E3 :=
  (1 - z.2) • normalize (X z.1) + z.2 • η z.1

theorem collarVector_ends (X η : E3 → E3) (x : E3) :
    collarVector X η (x, 0) = normalize (X x) ∧ collarVector X η (x, 1) = η x := by
  simp [collarVector]

theorem collarVector_continuous (hX : ContinuousOn X Y) (hη : ContinuousOn η Y)
    (hn : ∀ x ∈ Y, X x ≠ 0) :
    ContinuousOn (collarVector X η) (Y ×ˢ univ) := by
  have hc : ContinuousOn (NormedSpace.normalize ∘ X) Y :=
    (hX.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hn x hx))).smul hX
  have hp : MapsTo Prod.fst (Y ×ˢ (univ : Set ℝ)) Y := fun _ hz => hz.1
  exact ((continuousOn_const.sub continuousOn_snd).smul
    (hc.comp continuousOn_fst hp)).add (continuousOn_snd.smul (hη.comp continuousOn_fst hp))

theorem collarVector_zero (hX : X x ≠ 0) (hη : ‖η x‖ = 1) (a : ℝ) :
    collarVector X η (x, a) = 0 ↔
      NormedSpace.normalize (X x) = -η x ∧ a = 1 / 2 := by
  change (1 - a) • NormedSpace.normalize (X x) + a • η x = 0 ↔ _
  rw [← eq_neg_iff_add_eq_zero]
  constructor
  · intro h
    have hh := congrArg norm h
    rw [norm_neg, norm_smul, norm_smul, hη, norm_normalize hX, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at hh
    have ha : a = 1 / 2 := by
      have hh' := congrArg (fun z : ℝ => z ^ 2) hh
      simp only [sq_abs] at hh'
      linarith
    rw [ha, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_neg] at h
    exact ⟨smul_right_injective E3 (by norm_num : (1 / 2 : ℝ) ≠ 0) h, ha⟩
  · rintro ⟨h, rfl⟩
    rw [h, smul_neg, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- At a point where the unit field is opposite to the projected
radial normal, the differential vanishes on the whole rim tangent
line. This characterization needs no choice of boundary chart. -/
theorem critical_of_radial_inward (hs : embedded_surface S)
    (hx : x ∈ S) (hd : dist x 0 = R) (hX : cutField hs u ε x ≠ 0)
    (hin : NormedSpace.normalize (cutField hs u ε x) =
      -NormedSpace.normalize (cutField hs rad (-1) x)) :
    ∃ z ∈ rim_critical S 0 R u, z.val = x := by
  let z : K := ⟨x, Or.inr ⟨hx, mem_closedBall.mpr hd.le⟩⟩
  obtain ⟨f, hf⟩ := hs _ hx
  refine ⟨z, ⟨hd, f, hf, ?_⟩, rfl⟩
  change ∀ v, fderiv ℝ f x v = 0 → fderiv ℝ rad x v = 0 → fderiv ℝ u x v = 0
  intro v hv hr
  by_contra hu
  have hg : gradient u x ≠ 0 := by
    intro hz
    exact hu (by rw [← inner_gradient_left, hz, inner_zero_left])
  have he : ε ≠ 0 := fun h => hX (by simp [cutField, h])
  have hz := congrArg (fun b => ⟪b, v⟫) hin
  simp only [NormedSpace.normalize, inner_neg_left, real_inner_smul_left,
    cutField_inner hs hx hf hv, hr, mul_zero, neg_zero] at hz
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hX))
    (mul_ne_zero (neg_ne_zero.mpr he) (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hg)) hu)) hz

/-- Over every zero retain the original rim on an open neighborhood.
The alternative is a shared open half-plane containing the field and
the rounded conormal. It is automatic on the level face and follows
at rounded corners from the common test direction. -/
@[expose] def boundary_faces (hs : embedded_surface S) (R : ℝ)
    (X η : E3 → E3) (Y : Set E3) : Prop :=
  ∀ x ∈ Y, (∃ w, 0 < ⟪X x, w⟫ ∧ 0 < ⟪η x, w⟫) ∨
    (x ∈ S ∧ dist x 0 = R ∧
      ∀ᶠ y in 𝓝 x, (y ∈ Y ↔ y ∈ S ∧ dist y 0 = R) ∧
        (y ∈ Y → η y = NormedSpace.normalize (cutField hs rad (-1) y)))

/-- All collar zeros lie exactly halfway over actual rim critical
points with the original conormal in a neighborhood. -/
theorem boundary_faces.zero {hs : embedded_surface S}
    (h : boundary_faces hs R (cutField hs u ε) η Y)
    (hX : ∀ y ∈ Y, cutField hs u ε y ≠ 0) (hη : ∀ y ∈ Y, ‖η y‖ = 1)
    {z : E3 × ℝ} (hz : z.1 ∈ Y) (hz' : collarVector (cutField hs u ε) η z = 0) :
    z.2 = 1 / 2 ∧ (∃ q ∈ rim_critical S 0 R u, q.val = z.1) ∧
    rimNormalPart hs (cutField hs u ε) z.1 = -1 ∧
    ∀ᶠ y in 𝓝 z.1, (y ∈ Y ↔ y ∈ S ∧ dist y 0 = R) ∧
      (y ∈ Y → η y = NormedSpace.normalize (cutField hs rad (-1) y)) := by
  obtain ⟨he, ha⟩ := (collarVector_zero (hX _ hz) (hη _ hz) z.2).mp hz'
  rcases h _ hz with ⟨w, hw, hw'⟩ | ⟨hx, hd, hc⟩
  · have hh : 0 < ⟪NormedSpace.normalize (cutField hs u ε z.1), w⟫ := by
      rw [NormedSpace.normalize, real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hX _ hz))) hw
    rw [he, inner_neg_left] at hh
    exact ((neg_nonpos.mpr hw'.le).not_gt hh).elim
  · have hn := hc.self_of_nhds.2 hz
    refine ⟨ha, critical_of_radial_inward hs hx hd (hX _ hz) (he.trans (congrArg Neg.neg hn)),
      ?_, hc⟩
    rw [rimNormalPart, ← hn, he, inner_neg_left, real_inner_self_eq_norm_sq, hη _ hz, one_pow]

/-- The cardinal bound on the actual zero set of the ambient field.
In particular it is unnecessary to parametrize the whole boundary or
choose a global tangent direction. -/
theorem boundary_faces.collar_bound {hs : embedded_surface S}
    (h : boundary_faces hs R (cutField hs u ε) η Y)
    (hX : ∀ y ∈ Y, cutField hs u ε y ≠ 0) (hη : ∀ y ∈ Y, ‖η y‖ = 1)
    (hb : (rim_critical S 0 R u).Finite) :
    let C := {z : E3 × ℝ | z.1 ∈ Y ∧ collarVector (cutField hs u ε) η z = 0}
    C.Finite ∧ C.ncard ≤ (rim_critical S 0 R u).ncard := by
  intro C
  let j := fun z : K => (z.val, (1 / 2 : ℝ))
  have hsub : C ⊆ j '' rim_critical S 0 R u := by
    intro z hz
    obtain ⟨ha, ⟨q, hq, he⟩, _⟩ := h.zero hX hη hz.1 hz.2
    exact ⟨q, hq, Prod.ext he ha.symm⟩
  exact ⟨(hb.image _).subset hsub,
    (ncard_le_ncard hsub (hb.image _)).trans (ncard_image_le hb)⟩

/-- For any representatives of the local determinants, the total
contribution of the new zeros is at most the rim count. -/
theorem boundary_faces.sign_sum_le {hs : embedded_surface S}
    (h : boundary_faces hs R (cutField hs u ε) η Y)
    (hX : ∀ y ∈ Y, cutField hs u ε y ≠ 0) (hη : ∀ y ∈ Y, ‖η y‖ = 1)
    (hb : (rim_critical S 0 R u).Finite) (J : E3 × ℝ → ℝ) :
    let C := (h.collar_bound hX hη hb).1.toFinset
    ∑ z ∈ C, determinant_sign (J z) ≤ ((rim_critical S 0 R u).ncard : ℤ) := by
  intro C
  have hn : C.card ≤ (rim_critical S 0 R u).ncard :=
    (ncard_eq_toFinset_card _ (h.collar_bound hX hη hb).1).symm.le.trans
      (h.collar_bound hX hη hb).2
  calc
    ∑ z ∈ C, determinant_sign (J z) ≤ ∑ _z ∈ C, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro z _
      unfold determinant_sign
      split_ifs <;> norm_num
    _ = (C.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Int.ofNat_le.mpr hn

end RemovableSingularityLean.FiniteGenus
