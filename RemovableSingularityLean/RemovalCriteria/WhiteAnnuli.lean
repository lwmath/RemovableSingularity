/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteEndGraph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Complex.Circle
import RemovableSingularityLean.FiniteGenus.Subsurfaces
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The annuli in the punctured neighborhood

§3. Identify every component with the circle using its
actual angular projection after the common plane estimate. The
radial product used to transport these circles does not itself
depend on the classification of curves.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry NormedSpace
open scoped RealInnerProductSpace

local notation "q" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3}

private theorem section_circles {B : Set E3} (hc : IsCompact B)
    (ht : Nonempty (ChartedSpace ℝ B))
    (hcircle : ∀ C : Set E3, C ⊆ B → IsCompact C → IsConnected C →
      (∀ y ∈ C, C ∈ 𝓝[B] y) → Nonempty (C ≃ₜ Circle)) :
    ∃ e : (ConnectedComponents B × Circle) ≃ₜ B,
      ∀ z, ConnectedComponents.mk (e z) = z.1 := by
  classical
  let : ChartedSpace ℝ B := ht.some
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace ℝ B
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc
  have hex (j : ConnectedComponents B) :
      ∃ g : Circle → B, Continuous g ∧ Function.Injective g ∧
        range g = (ConnectedComponents.mk : B → ConnectedComponents B) ⁻¹' {j} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe j
    rw [connectedComponents_preimage_singleton]
    let C := (Subtype.val : B → E3) '' connectedComponent x
    have hd : C ⊆ B := image_subset_iff.mpr (fun z _ => z.property)
    have he : range (inclusion hd) = connectedComponent x := by
      rw [range_inclusion]
      ext y
      exact ⟨fun ⟨z, hz, h⟩ => (Subtype.ext h : z = y) ▸ hz, fun h => ⟨y, h, rfl⟩⟩
    have ho : IsOpenEmbedding (inclusion hd) :=
      ⟨IsEmbedding.inclusion hd, he.symm ▸ isOpen_connectedComponent⟩
    have ho' (y) (hy : y ∈ C) : C ∈ 𝓝[B] y := by
      obtain ⟨z, hz, rfl⟩ := hy
      exact mem_nhds_subtype_iff_nhdsWithin.mp (isOpen_connectedComponent.mem_nhds hz)
    obtain ⟨e⟩ := hcircle C hd (isClosed_connectedComponent.isCompact.image continuous_subtype_val)
      (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn) ho'
    refine ⟨inclusion hd ∘ e.symm, ho.continuous.comp e.symm.continuous,
      ho.injective.comp e.symm.injective, ?_⟩
    rw [range_comp, e.symm.surjective.range_eq, image_univ, he]
  choose g hgc hgi hgr using hex
  let F := fun z : ConnectedComponents B × Circle => g z.1 z.2
  have hF (z) : ConnectedComponents.mk (F z) = z.1 :=
    show F z ∈ (ConnectedComponents.mk : B → ConnectedComponents B) ⁻¹' {z.1} from
      (hgr z.1) ▸ mem_range_self z.2
  have hi : Function.Injective F := by
    rintro ⟨j, a⟩ ⟨k, b⟩ h
    have he : j = k := (hF (j, a)).symm.trans
      ((congrArg ConnectedComponents.mk h).trans (hF (k, b)))
    subst k
    exact Prod.ext rfl (hgi j h)
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨a, ha⟩ := (show x ∈ range (g (ConnectedComponents.mk x)) by
      rw [hgr]; exact rfl)
    exact ⟨(ConnectedComponents.mk x, a), ha⟩
  let e := Equiv.ofBijective F ⟨hi, hs⟩
  have hcont : Continuous e := continuous_iff_continuousAt.mpr fun z =>
    continuousAt_prod_of_discrete_left.mpr ((hgc z.1).continuousAt)
  exact ⟨hcont.homeoOfEquivCompactToT2, hF⟩

/-- Actual angular coordinates on every sufficiently small spherical
component, with a plane chosen before the component. -/
theorem white_section_projection (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ n : E3, ‖n‖ = 1 ∧ ∀ C : Set E3,
      C ⊆ S ∩ sphere (0 : E3) r → IsCompact C → IsConnected C →
      (∀ x ∈ C, C ∈ 𝓝[S ∩ sphere (0 : E3) r] x) →
      ∃ (i : ℂ →ₗᵢ[ℝ] E3) (e : C ≃ₜ Circle),
        (∀ w : E3, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) ∧
        ∀ x : C, i (e x).val = normalize (x.val - ⟪x.val, n⟫ • n) := by
  obtain ⟨a, ha, hang⟩ := Metric.mem_nhdsWithin_iff.mp
    ((white_radial_angle hs hp hdec).2 (1 / 8) (by norm_num))
  filter_upwards [white_uniform_tilt hs hp hdec (1 / 8) (by norm_num),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r h hr
  obtain ⟨n, hn, ht⟩ := h
  refine ⟨n, hn, ?_⟩
  intro C hC hc hb ho
  refine white_spherical_graph hs hC hc hb ho hn ?_ ?_
  · intro x hx
    have hm := hC hx
    have hx0 := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hm.1).2)
    have h₁ := white_height_of_tilt hs hm.1 hx0 hn (δ := 1 / 8)
      (hang ⟨sphere_subset_ball hr hm.2, hm.1⟩)
    linarith only [hx0, h₁, mul_le_mul_of_nonneg_right (ht _ hm) hx0.le]
  intro x hx f hf v hv _
  have hm := hC hx
  have he := Submodule.starProjection_inner_eq_zero n v
    (show v ∈ (fderiv ℝ f x).ker from hv)
  rw [inner_sub_left, ← surfaceProjection_of_equation hs hm.1 hf] at he
  rw [real_inner_comm, sub_eq_zero.mp he]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (ht x hm) (norm_nonneg _)).trans (by linarith [norm_nonneg v]))

/-- Finitely many genuine open annuli with one circle at each positive
radius below R. No assumption on the initial number of ends. -/
theorem white_finite_annuli (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ r : ℝ, 0 < r → r < R →
      let A := S ∩ ball (0 : E3) R
      let B := S ∩ sphere (0 : E3) r
      let T := Ioo (0 : ℝ) (R ^ 2 / 2)
      Finite (ConnectedComponents B) ∧
      ∃ (g : (ConnectedComponents B × Circle) ≃ₜ B)
          (e : ((ConnectedComponents B × Circle) × T) ≃ₜ A),
        (∀ w, ConnectedComponents.mk (g w) = w.1) ∧
        ∀ z, q (e z).val = z.2.val ∧ whiteTravel hs R (g z.1).val (e z).val := by
  obtain ⟨a, ha, _, h⟩ := white_regular_product hs hp hdec
  obtain ⟨b, hb, hproj⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (white_section_projection hs hp hdec)
  obtain ⟨_, _, hd, _, _, _, _, s, hs0, hsd, hcrit, _⟩ := white_radial_window hs hp hdec
  obtain ⟨R, hR, hsmall⟩ := exists_between (lt_min hs0 (lt_min ha (show 0 < b from hb)))
  obtain ⟨hRs, hRa, hRb⟩ := (show R < s ∧ R < a ∧ R < b by simpa only [lt_min_iff] using hsmall)
  have hR1 := hRs.trans (hsd.trans hd)
  have hz : surface_critical S 0 R (fun y : E3 => ‖y‖ ^ 2 / 2) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => eq_empty_iff_forall_notMem.mp hcrit x ?_
    exact ⟨⟨hx.1.1, closedBall_subset_closedBall hRs.le hx.1.2⟩, hx.2⟩
  refine ⟨R, hR, hR1, ?_⟩
  intro r hr hr' A B T
  obtain ⟨hc, ht, hfin, _⟩ := h r hr (hr'.trans hRa)
  obtain ⟨_, _, hcircle⟩ := hproj (show r ∈ Ioo (0 : ℝ) b from ⟨hr, hr'.trans hRb⟩)
  obtain ⟨g, hg⟩ := section_circles hc ht (fun C hC hcc hcb ho => by
    obtain ⟨_, e, _⟩ := hcircle C hC hcc hcb ho
    exact ⟨e⟩)
  obtain ⟨e, he⟩ := white_radial_product hs hp hR hR1 hz hr hr'
  exact ⟨hfin, g, (g.prodCongr (Homeomorph.refl T)).trans e, hg, fun z => he (g z.1, z.2)⟩

end RemovableSingularityLean.RemovalCriteria
