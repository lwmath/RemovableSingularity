/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteTransport
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# The ordered fibers in the great-circle projection

§3. A point above some other point of its fiber lies in an open
set by local projection. This set is also closed. A limiting pair at
equal height would be the same point, contradicting local injectivity.
The lowest point therefore rules out multiple sheets.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set NormedSpace
open scoped RealInnerProductSpace InnerProductSpace

variable {B : Set E3} {n : E3} {r : ℝ}

private theorem normalize_recover (x : E3) : ‖x‖ • normalize x = x := by
  by_cases h : x = 0
  · simp [h]
  rw [NormedSpace.normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private theorem white_height_separates {x y : E3}
    (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hp : normalize (x - ⟪x, n⟫ • n) = normalize (y - ⟪y, n⟫ • n))
    (he : ⟪x, n⟫ = ⟪y, n⟫) : x = y := by
  have hd : ‖x - ⟪x, n⟫ • n‖ = ‖y - ⟪y, n⟫ • n‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
      real_inner_smul_right, hx, hy, he]
  have h := normalize_recover (x - ⟪x, n⟫ • n)
  rw [hd, hp, normalize_recover, he] at h
  exact sub_left_inj.mp h.symm

private theorem ordered_projection (hc : IsCompact B) (hb : IsConnected B)
    (p : B → Circle)
    (hsep : ∀ {x y : B}, p x = p y → ⟪x.val, n⟫ = ⟪y.val, n⟫ → x = y)
    (hl : IsLocalHomeomorph p) :
    ∃ e : B ≃ₜ Circle, ∀ x, e x = p x := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp hb
  let h := fun x : B => ⟪x.val, n⟫
  have hh : Continuous h := by unfold h; fun_prop
  let D := {z : B × B | p z.1 = p z.2 ∧ h z.2 < h z.1}
  have hd : IsClosed D := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨x, y⟩ hxy
    by_cases he : p x = p y
    · have hle : h x ≤ h y := le_of_not_gt fun h => hxy ⟨he, h⟩
      rcases hle.eq_or_lt with he' | ht
      · obtain rfl := hsep he he'
        obtain ⟨e, hx, hpe⟩ := hl x
        filter_upwards [prod_mem_nhds (e.open_source.mem_nhds hx)
          (e.open_source.mem_nhds hx)] with z hz hdz
        have hsame := e.injOn hz.1 hz.2 (show e z.1 = e z.2 by rw [← hpe]; exact hdz.1)
        exact hdz.2.ne (congrArg h hsame.symm)
      · filter_upwards [(isOpen_lt (hh.comp continuous_fst) (hh.comp continuous_snd)).mem_nhds
          (show (x, y) ∈ {z : B × B | h z.1 < h z.2} from ht)] with z hz hdz
        exact hdz.2.not_gt hz
    · have hn' := ((hl.continuous.comp continuous_fst).continuousAt.ne_iff_eventually_ne
        (hl.continuous.comp continuous_snd).continuousAt).mp
          (show p (x, y).1 ≠ p (x, y).2 from he)
      filter_upwards [hn'] with z hz hdz
      exact hz hdz.1
  let U := Prod.fst '' D
  have hu : IsClosed U := isClosedMap_fst_of_compactSpace D hd
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨⟨x, y⟩, ⟨he, ht⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := exists_between (show h y < h x from ht)
    have him := hl.isOpenMap _ (isOpen_lt hh (continuous_const (y := a)))
    have hm : p x ∈ p '' {z | h z < a} := ⟨y, ha, he.symm⟩
    filter_upwards [hl.continuous.continuousAt (him.mem_nhds hm),
      hh.continuousAt (lt_mem_nhds ha')] with z hz hz'
    obtain ⟨w, hw, hw'⟩ := hz
    exact ⟨(z, w), ⟨hw'.symm, lt_trans hw hz'⟩, rfl⟩
  have hempty : U = ∅ := by
    obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hh.continuousOn
    by_contra hn
    have he := (show IsClopen U from ⟨hu, ho⟩).eq_univ (nonempty_iff_ne_empty.mpr hn)
    obtain ⟨z, hz, hz'⟩ := (show x ∈ U from he.symm ▸ mem_univ x)
    exact (hz.2.not_ge (hz'.symm ▸ hmin (mem_univ z.2))).elim
  have hi : Function.Injective p := by
    intro x y he
    apply hsep he
    apply le_antisymm
    · exact le_of_not_gt fun h => (show x ∉ U by simp [hempty]) ⟨(x, y), ⟨he, h⟩, rfl⟩
    · exact le_of_not_gt fun h => (show y ∉ U by simp [hempty]) ⟨(y, x), ⟨he.symm, h⟩, rfl⟩
  have hcl : IsClopen (range p) :=
    ⟨(isCompact_range hl.continuous).isClosed, hl.isOpenMap.isOpen_range⟩
  have hsur : Function.Surjective p := range_eq_univ.mp (hcl.eq_univ (range_nonempty p))
  exact ⟨hl.toHomeomorphOfBijective ⟨hi, hsur⟩, fun _ => rfl⟩

/-- If the normalized orthogonal projection of a connected spherical
section is locally a homeomorphism, then it is a homeomorphism. The
local property and the common limiting plane remain separate inputs. -/
theorem white_projection_degree_one (hc : IsCompact B) (hb : IsConnected B)
    (hs : B ⊆ sphere (0 : E3) r)
    (i : ℂ →ₗᵢ[ℝ] E3) (p : B → Circle)
    (hp : ∀ x : B, i (p x).val = normalize (x.val - ⟪x.val, n⟫ • n))
    (hl : IsLocalHomeomorph p) :
    ∃ e : B ≃ₜ Circle, ∀ x, e x = p x := by
  apply ordered_projection (n := n) hc hb p _ hl
  intro x y he he'
  refine Subtype.ext (white_height_separates (mem_sphere_zero_iff_norm.mp (hs x.property))
    (mem_sphere_zero_iff_norm.mp (hs y.property)) ?_ he')
  rw [← hp x, ← hp y, he]

/-- On the cylinder, the projected length is already fixed. -/
theorem white_cylinder_degree_one (hc : IsCompact B) (hb : IsConnected B)
    (hs : ∀ x ∈ B, ‖x - ⟪x, n⟫ • n‖ = r)
    (i : ℂ →ₗᵢ[ℝ] E3) (p : B → Circle)
    (hp : ∀ x : B, i (p x).val = normalize (x.val - ⟪x.val, n⟫ • n))
    (hl : IsLocalHomeomorph p) :
    ∃ e : B ≃ₜ Circle, ∀ x, e x = p x := by
  apply ordered_projection (n := n) hc hb p _ hl
  intro x y he he'
  have hx := normalize_recover (x.val - ⟪x.val, n⟫ • n)
  rw [hs _ x.property, ← hp x, he, hp y, ← hs _ y.property, normalize_recover, he'] at hx
  exact Subtype.ext (sub_left_inj.mp hx.symm)

/-- Construct the circle coordinates and the actual normalized projection
at every nonpolar point. -/
theorem white_circle_coordinates (hn : ‖n‖ = 1)
    (hB : ∀ x ∈ B, x - ⟪x, n⟫ • n ≠ 0) :
    ∃ (i : ℂ →ₗᵢ[ℝ] E3) (p : B → Circle),
      (∀ w : E3, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) ∧
      ∀ x : B, i (p x).val = normalize (x.val - ⟪x.val, n⟫ • n) := by
  let K := (ℝ ∙ n)ᗮ
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hk : Module.finrank ℝ K = 2 :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  let e : ℂ ≃ₗᵢ[ℝ] K := (stdOrthonormalBasis ℝ ℂ).equiv (stdOrthonormalBasis ℝ K)
    (finCongr (Complex.finrank_real_complex.trans hk.symm))
  let i := K.subtypeₗᵢ.comp e.toLinearIsometry
  have hi (w : E3) : ⟪w, n⟫ = 0 ↔ ∃ z, i z = w := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_left]
    constructor
    · intro hw
      obtain ⟨z, hz⟩ := e.surjective ⟨w, hw⟩
      exact ⟨z, congrArg Subtype.val hz⟩
    · rintro ⟨z, rfl⟩
      exact (e z).property
  have h (x : B) : ∃ z : Circle, i z.val = normalize (x.val - ⟪x.val, n⟫ • n) := by
    have hz : ⟪normalize (x.val - ⟪x.val, n⟫ • n), n⟫ = 0 := by
      rw [NormedSpace.normalize, real_inner_smul_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self, mul_zero]
    obtain ⟨z, he⟩ := (hi _).mp hz
    refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr ?_⟩, he⟩
    rw [← i.norm_map, he, norm_normalize (hB _ x.property)]
  choose p hp using h
  exact ⟨i, p, hi, hp⟩

end RemovableSingularityLean.RemovalCriteria
