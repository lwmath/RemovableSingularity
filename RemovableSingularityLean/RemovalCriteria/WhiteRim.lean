/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteConvex
import RemovableSingularityLean.RemovalCriteria.BarrierContact
import RemovableSingularityLean.FiniteGenus.Superlevel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Contact with the outer sphere in White's argument

§3. In the compact window with the origin adjoined, every component
containing a surface point meets the outer sphere. The components give
relative neighborhoods on this compact rim, hence only finitely many
of them meet the punctured window.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "f₀" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {R : ℝ}
local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "K" => (insert (0 : E3) W)
local notation "C" => connectedComponentIn K

private theorem white_component_nhds {x n : E3} {φ : Plane → E3}
    (hR : 0 < R) (hx : x ∈ W) (h : normal_chart S x n φ)
    (hh : ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v) :
    C x ∈ 𝓝[W] x := by
  obtain ⟨U, ho, hxU, _, hsub⟩ := white_radial_sublevels h hh (V := univ) univ_mem
  have he : {y | f₀ y ≤ R ^ 2 / 2} = closedBall (0 : E3) R := by
    ext y
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, div_le_div_iff_of_pos_right (by norm_num),
      sq_le_sq₀ (norm_nonneg y) hR.le]
  have hc := (hsub (R ^ 2 / 2)).2.1
  rw [he] at hc
  have hu : S ∩ U ∩ closedBall (0 : E3) R ⊆ K :=
    fun _ hy => mem_insert_of_mem _ ⟨hy.1.1, hy.2⟩
  have hC := hc.subset_connectedComponentIn ⟨⟨hx.1, hxU⟩, hx.2⟩ hu
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxU)] with y hy hyU
  exact hC ⟨⟨hy.1, hyU⟩, hy.2⟩

private theorem white_component_rim (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R) (hK : IsCompact K)
    (hh : ∀ x ∈ W, ∀ n φ, normal_chart S x n φ →
      ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v)
    {x : E3} (hx : x ∈ W) : ∃ y ∈ C x, y ∈ sphere (0 : E3) R := by
  have hxC : x ∈ C x := mem_connectedComponentIn (mem_insert_of_mem _ hx)
  have hc : IsCompact (C x) := by
    have hsub := connectedComponentIn_subset K x
    have hcl : IsClosed (C x) := by
      apply closure_eq_iff_isClosed.mp
      have hpre : IsPreconnected (closure (C x)) := isPreconnected_connectedComponentIn.closure
      exact Subset.antisymm (hpre.subset_connectedComponentIn (subset_closure hxC)
        (closure_minimal hsub hK.isClosed)) subset_closure
    exact hK.of_isClosed_subset hcl hsub
  have hf : ContDiff ℝ 2 f₀ := (contDiff_norm_sq ℝ).div_const 2
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn ⟨x, hxC⟩ hf.continuous.continuousOn
  have hne : x ≠ 0 := (hp.1 hx.1).2
  have hyne : y ≠ 0 := by
    have hpos : 0 < f₀ x := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by norm_num)
    have h := hpos.trans_le (hmax hxC)
    intro he
    norm_num [he] at h
  have hyW : y ∈ W := (mem_insert_iff.mp (connectedComponentIn_subset K x hy)).resolve_left hyne
  refine ⟨y, hy, ?_⟩
  by_contra hmiss
  have hyB : y ∈ ball (0 : E3) R := mem_ball.mpr
    (lt_of_le_of_ne (mem_closedBall.mp hyW.2) hmiss)
  obtain ⟨n, φ, h⟩ := exists_normal_chart hs hyW.1
  have ht : Tendsto φ (𝓝 0) (𝓝 y) := h.2.1 ▸ h.2.2.1.continuousAt
  have hw : Tendsto φ (𝓝 0) (𝓝[W] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [h.2.2.2.1, ht.eventually (isOpen_ball.mem_nhds hyB)] with a ha ha'
    exact ⟨ha, ball_subset_closedBall ha'⟩
  have hm : IsLocalMax (f₀ ∘ φ) 0 := by
    have hC := white_component_nhds hR hyW h (hh y hyW n φ h)
    rw [← connectedComponentIn_eq hy] at hC
    change ∀ᶠ a in 𝓝 0, f₀ (φ a) ≤ f₀ (φ 0)
    rw [h.2.1]
    exact (hw.eventually hC).mono fun _ ha => hmax ha
  obtain ⟨v, hv⟩ := exists_ne (0 : Plane)
  have hb := hessian_nonpos_of_localMax (hf.contDiffAt.comp 0 h.2.2.1) hm v
  exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (sq_pos_of_pos (norm_pos_iff.mpr hv))).not_ge ((hh y hyW n φ h v).trans hb)

/-- Finiteness of components of the filled window meeting the surface.
The possible extra component consisting of the origin alone is omitted.
No regularity of the outer radius or connectedness of the surface is assumed. -/
theorem white_finite_components (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R) (hR' : R < 1)
    (hh : ∀ x ∈ W, ∀ n φ, normal_chart S x n φ →
      ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v) :
    (C '' W).Finite := by
  have hK : IsCompact K := compact_filled_window hp hR'
  let T := K ∩ sphere (0 : E3) R
  have ht : IsCompact T := hK.inter_right isClosed_sphere
  have hsub : T ⊆ W := by
    intro x hx
    refine (mem_insert_iff.mp hx.1).resolve_left fun he => ?_
    have h := mem_sphere_zero_iff_norm.mp hx.2
    rw [he, norm_zero] at h
    exact hR.ne h
  have hcover (x : E3) (hx : x ∈ T) : C x ∈ 𝓝[T] x := by
    have hxW := hsub hx
    obtain ⟨n, φ, h⟩ := exists_normal_chart hs hxW.1
    exact nhdsWithin_mono x hsub (white_component_nhds hR hxW h (hh x hxW n φ h))
  obtain ⟨I, _, hI⟩ := ht.elim_nhdsWithin_subcover C hcover
  refine (I.finite_toSet.image C).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyR⟩ := white_component_rim hs hp hR hK hh hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hI ⟨connectedComponentIn_subset K x hy, hyR⟩)
  exact ⟨z, hz, (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq hy).symm⟩

end RemovableSingularityLean.RemovalCriteria
