/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteCylinder
public import RemovableSingularityLean.RemovalCriteria.WhiteTransport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The connected section cut out by a cylinder

§3. On the compact band the radial return map is continuous.
Relative openness of the chosen spherical component and strict
crossing inside the band give relative openness on the cylinder.
The return map on this new section is a continuous bijection between
compact Hausdorff spaces, so it preserves the connected component.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "q" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S B : Set E3} {hs : embedded_surface S} {R r : ℝ} {n : E3}

private theorem band_return (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hr : 0 < r) (hrR : 2 * r < R) (hR : R < 1)
    (hz : surface_critical S 0 R q = ∅) :
    let A := {z ∈ S | ‖z‖ ∈ Icc (r / 2) (2 * r)}
    let L := S ∩ sphere (0 : E3) (r / 2)
    ∃ G : E3 → E3, ContinuousOn G A ∧ MapsTo G A L ∧
      (∀ z ∈ A, whiteTravel hs R (G z) z) ∧
      ∀ x ∈ L, ∃ y, whiteTravel hs R x y ∧ ‖y‖ = 2 * r := by
  intro A L
  let T := Ioo (0 : ℝ) (R ^ 2 / 2)
  let a := fun t : ℝ => t ^ 2 / 2
  have ha {t} (ht : t ∈ Icc (r / 2) (2 * r)) : a t ∈ T := by
    have ht0 := (half_pos hr).trans_le ht.1
    exact ⟨by unfold a; positivity,
      div_lt_div_of_pos_right (pow_lt_pow_left₀ (ht.2.trans_lt hrR) ht0.le (by decide : 2 ≠ 0))
        (by norm_num)⟩
  have hle : r / 2 ≤ 2 * r := by linarith
  have h₀ := ha (left_mem_Icc.mpr hle)
  have h₁ := ha (right_mem_Icc.mpr hle)
  obtain ⟨F, hc, hF⟩ := white_transport hs hp (by linarith) hR hz
  let G := fun z => F (z, a (r / 2))
  have he (z) (h : z ∈ A) := hF z ⟨h.1, ha h.2⟩ _ h₀
  refine ⟨G, hc.comp (continuousOn_id.prodMk continuousOn_const)
    (fun z hz' => ⟨⟨hz'.1, ha hz'.2⟩, h₀⟩), ?_, fun z h => (he z h).2.2.symm, ?_⟩
  · intro z h
    exact ⟨(he z h).1.1, mem_sphere_zero_iff_norm.mpr
      ((sq_eq_sq₀ (norm_nonneg _) (half_pos hr).le).mp
        ((div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp (he z h).2.1))⟩
  intro x hx
  have ht : a ‖x‖ ∈ T := by rw [mem_sphere_zero_iff_norm.mp hx.2]; exact h₀
  obtain ⟨_, hy, hy'⟩ := hF x ⟨hx.1, ht⟩ _ h₁
  exact ⟨_, hy', (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * r)).mp
    ((div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp hy)⟩

private theorem connected_return {A C : Set E3} {G : E3 → E3}
    (hc : IsCompact C) (hb : IsConnected B) (hg : ContinuousOn G A)
    (ha : C ⊆ A) (hm : MapsTo G C B) (hi : InjOn G C) (ho : SurjOn G C B) :
    IsConnected C := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp hb
  let f : C → B := fun z => ⟨G z.val, hm z.property⟩
  have hf : Continuous f := ((hg.mono ha).domRestrict).subtype_mk _
  have he : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hi x.property y.property (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨y, hy, he⟩ := ho x.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  let e := (show Continuous (Equiv.ofBijective f he) from hf).homeoOfEquivCompactToT2
  exact isConnected_iff_connectedSpace.mpr (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The actual intersection of the chosen annulus with the cylinder.
The component is specified by its inner spherical section. -/
theorem white_cylinder_section (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R r : ℝ} {B : Set E3} {n : E3}, 0 < r → 2 * r < δ →
      2 * r < R → R < 1 → surface_critical S 0 R q = ∅ →
      B ⊆ S ∩ sphere (0 : E3) (r / 2) → IsCompact B → IsConnected B →
      (∀ x ∈ B, B ∈ 𝓝[S ∩ sphere (0 : E3) (r / 2)] x) →
      ‖n‖ = 1 → (∀ x ∈ B, ‖surfaceProjection hs x n‖ ≤ 1 / 16) →
      let Y := S ∩ {y | ‖y - ⟪y, n⟫ • n‖ = r}
      let C := {z ∈ Y | ‖z‖ ∈ Icc (r / 2) (2 * r) ∧ ∃ x ∈ B, whiteTravel hs R x z}
      IsCompact C ∧ IsConnected C ∧
        ∀ z ∈ C, C ∈ 𝓝[Y] z ∧ ‖surfaceProjection hs z n‖ ≤ 1 / 8 := by
  obtain ⟨δ, hδ, hcross⟩ := white_cylinder_crossing hs hp hdec
  refine ⟨δ, hδ, ?_⟩
  intro R r B n hr hδr hrR hR hz hB hc hb ho hn ht Y C
  let A := {z ∈ S | ‖z‖ ∈ Icc (r / 2) (2 * r)}
  have ha : IsCompact A := by
    have he : A = S ∩ (closedBall (0 : E3) (2 * r) \ ball 0 (r / 2)) := by
      ext z
      simp only [A, mem_ofPred_eq, mem_Icc, mem_inter_iff, Set.mem_sdiff, mem_closedBall,
        mem_ball, dist_zero_right, not_lt, and_comm]
    rw [he]
    exact hp.isCompact_inter_annulus (half_pos hr) (hrR.trans hR)
  obtain ⟨G, hg, hm, htr, hout⟩ := band_return hs hp hr hrR hR hz
  have hca : C ⊆ A := fun _ h => ⟨h.1.1, h.2.1⟩
  have hret {z x} (hz' : z ∈ A) (hx : x ∈ B) (h : whiteTravel hs R x z) : G z = x := by
    apply (htr z hz').symm.unique h.symm hz
    simp only [mem_sphere_zero_iff_norm.mp (hm hz').2, mem_sphere_zero_iff_norm.mp (hB hx).2]
  have hmap : MapsTo G C B := by
    intro z h
    obtain ⟨x, hx, hx'⟩ := h.2.2
    rwa [hret (hca h) hx hx']
  have he : C = (A ∩ G ⁻¹' B) ∩ {y | ‖y - ⟪y, n⟫ • n‖ = r} := by
    ext z
    exact ⟨fun h => ⟨⟨hca h, hmap h⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, G z, h.1.2, htr z h.1.1⟩⟩
  have hcc : IsCompact C := by
    rw [he]
    exact (ha.of_isClosed_subset (hg.preimage_isClosed_of_isClosed ha.isClosed hc.isClosed)
      inter_subset_left).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hcros (x) (hx : x ∈ B) :
      ∃ z, whiteTravel hs R x z ∧ ‖z‖ ∈ Ioo (r / 2) (2 * r) ∧
        ‖z - ⟪z, n⟫ • n‖ = r ∧ ‖surfaceProjection hs z n‖ ≤ 1 / 8 ∧
        ∀ w, whiteTravel hs R x w → ‖w‖ ∈ Icc (r / 2) (2 * r) →
          ‖w - ⟪w, n⟫ • n‖ = r → w = z := by
    obtain ⟨y, hy, hy'⟩ := hout x (hB hx)
    exact hcross hr hδr hz hy (mem_sphere_zero_iff_norm.mp (hB hx).2) hy' hn (ht x hx)
  refine ⟨hcc, connected_return hcc hb hg hca hmap ?_ ?_, ?_⟩
  · intro z hz' w hw h
    obtain ⟨v, _, _, _, _, hu⟩ := hcros _ (hmap hz')
    have hw' := htr w (hca hw)
    rw [← h] at hw'
    exact (hu z (htr z (hca hz')) hz'.2.1 hz'.1.2).trans (hu w hw' hw.2.1 hw.1.2).symm
  · intro x hx
    obtain ⟨z, h, h₁, h₂, _, _⟩ := hcros x hx
    have hz' : z ∈ S := by
      obtain ⟨_, _, _, _, _, hq, _, hv, hγ⟩ := h
      exact hv ▸ (hγ _ hq).1.1
    exact ⟨z, ⟨⟨hz', h₂⟩, Ioo_subset_Icc_self h₁, x, hx, h⟩,
      hret ⟨hz', Ioo_subset_Icc_self h₁⟩ hx h⟩
  intro z h
  obtain ⟨v, _, hv, _, hv', hu⟩ := hcros _ (hmap h)
  have heq := hu z (htr z (hca h)) h.2.1 h.1.2
  rw [← heq] at hv hv'
  refine ⟨?_, hv'⟩
  have hb' : G ⁻¹' B ∈ 𝓝[A] z :=
    (hg z (hca h)).tendsto_nhdsWithin hm (ho _ (hmap h))
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU,
    mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt (isOpen_Ioo.mem_nhds hv))]
    with w hw hwU hw'
  have hwA : w ∈ A := ⟨hw.1, Ioo_subset_Icc_self hw'⟩
  exact ⟨hw, hwA.2, G w, hsub ⟨hwU, hwA⟩, htr w hwA⟩

end RemovableSingularityLean.RemovalCriteria
