/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSidePlanar
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabRestrict
import RemovableSingularityLean.OneSidedCurvature.TubeSideDomain
import RemovableSingularityLean.OneSidedCurvature.TubeSideNormal
import RemovableSingularityLean.OneSidedCurvature.TubeSideOpen
import Mathlib.Tactic.Linarith

/-!
# Restriction to one side of an embedded disk

§4 and §6. Restrict a stationary stable surface in the
whole tube to the positive side. The reference graph is stationary
and the positive side cannot accumulate on its interior.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_restrict {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {s A L : ℝ} {e : E3} {u : Plane → ℝ}
    (hs : 0 < s) (hA : 0 < A) (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hu : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hd : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ 1)
    (hm : ∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ L)
    {F : E3 → E3 → ℝ} {S : Set E3} :
    let P := i.toContinuousLinearMap.adjoint
    let h := fun x => ⟪e,x⟫ - u (P x)
    let S₀ := (fun z => i z + u z • e) '' ball p s
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < A}
    let V := U ∩ {y | 0 < h y}
    embedded_surface S → proper_in S U → stationary F S U → stable F S U → S₀ ⊆ S →
    stationary F S₀ U ∧ embedded_surface (S ∩ V) ∧ proper_in (S ∩ V) V ∧
    stationary F (S ∩ V) V ∧ stable F (S ∩ V) V ∧
    ∀ R ∈ Ioo (0 : ℝ) s, ∀ x ∈ closure (S ∩ V), P x ∈ closedBall p R → h x ≠ 0 := by
  intro P h S₀ U V hS hp hstat hstable hsub
  obtain ⟨heq,hgraph,hw,_,_⟩ := tube_side_planar hA he hi hu hd hm
  have hg : {z ∈ U | h z = 0} = S₀ := hgraph
  have ho : IsOpen U ∧ SimplyConnectedSpace U := by
    obtain ⟨ho,hsc,_⟩ := tube_side_domain he hi hs hA hw
    rw [heq] at ho hsc
    exact ⟨ho,hsc⟩
  have : SimplyConnectedSpace U := ho.2
  obtain ⟨N,_,hN,hn⟩ := tube_side_normal hS hp ho.1
  have hor (W : Set E3) (_ : IsOpen W) (_ : IsCompact (closure W)) (_ : closure W ⊆ U) :
      ∃ n : E3 → E3, ContinuousOn n (S ∩ W) ∧ ∀ y ∈ S ∩ W, euclideanUnitNormal S y (n y) :=
    ⟨N,hN.mono inter_subset_left,fun y hy => hn y hy.1⟩
  have hdiff (x) (hx : x ∈ U) : DifferentiableAt ℝ h x :=
    (innerSL ℝ e).differentiableAt.sub
      (((hu (P x) hx.1).differentiableAt (by decide)).comp x P.differentiableAt)
  have hopen (x) (hx : x ∈ S₀) : S₀ ∈ 𝓝[S] x := by
    rw [← hg] at hx ⊢
    have ht (z t) : h (z + t • e) = h z + t := by
      have heq' : graphHeight e (u ∘ P) = h := heq
      rw [← heq',graphHeight_translate he]
    exact tube_side_open hS ho.1 he ht (hg.symm ▸ hsub) hx.1 hx.2 (hdiff x hx.1)
  have hclosed (x) (hx : x ∈ S ∩ U) (hne : x ∉ S₀) : S₀ᶜ ∈ 𝓝[S] x := by
    rw [← hg] at hne ⊢
    have hnx : h x ≠ 0 := fun hzero => hne ⟨hx.2,hzero⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((hdiff x hx.2).continuousAt.eventually_ne hnx)] with z hz using fun h => hz h.2
  have hsu : S₀ ⊆ S ∩ U := subset_inter hsub (by rw [← hg]; exact sep_subset _ _)
  have href := (tube_slab_restrict hS hp hstat hstable hor ho.1 (Subset.refl U)
    hsu hopen hclosed).2.2.1
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (ho.1.mem_nhds hx.1)
      ((hdiff x hx.1).continuousAt.eventually (isOpen_Ioi.mem_nhds hx.2))
  obtain ⟨hS',hp',hstat',hstable',_⟩ := tube_slab_restrict hS hp hstat hstable hor hv
    inter_subset_left (Subset.refl (S ∩ V))
    (fun x hx => inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hx.2)))
    (fun _ hx hnot => False.elim (hnot hx))
  refine ⟨href,hS',hp',hstat',hstable',?_⟩
  intro R hR x hx hxR hz
  have hx₀ : x ∈ S₀ := by
    rw [← hg]
    exact ⟨⟨closedBall_subset_ball hR.2 hxR,by rw [hz,abs_zero]; exact hA⟩,hz⟩
  obtain ⟨W,hW,hWS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hopen x hx₀)
  obtain ⟨y,hy,hys,hyv⟩ := mem_closure_iff_nhds.mp hx W hW
  have hy₀ : y ∈ S₀ := hWS ⟨hy,hys⟩
  rw [← hg] at hy₀
  exact hyv.2.ne' hy₀.2

end RemovableSingularityLean.OneSidedCurvature
