/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowPair
public import RemovableSingularityLean.LocalGeometry.PolarFrame
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The angular Jacobi system for the ambient flow

§4. Restrict the joint flow to a rectangle in one graph
chart. Its angular data satisfy the graph Jacobi equation throughout
the chart, including at the center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane
local notation "State" => E3 × E3
local notation "Q" => ℝ × ℝ

variable {S U : Set E3} {F : Q → State} {I : Set ℝ} {t θ : ℝ}

@[expose] noncomputable def massAngular (F : Q → State) (q : Q) :=
  fderiv ℝ F q (0,1)

@[expose] noncomputable def massPair (S : Set E3) (F : Q → State) (q : Q) : State :=
  ((massAngular F q).1, massTangentPart S (F q).1 (massAngular F q).2)

namespace MassChart

variable (c : MassChart S)

@[expose] noncomputable def jacobi (F : Q → State) (θ t : ℝ) :=
  polarCovariantPair c.u (c.phase F (t,θ)) (deriv (fun φ => c.phase F (t,φ)) θ)

theorem angular_system (hI : IsOpen I) (hF : MassFlowOn S F I)
    (ht : t ∈ I) (hx : (F (t,θ)).1 ∈ c.X '' c.D) :
    let z := fun s => c.phase F (s,θ)
    let J := c.jacobi F θ
    HasDerivAt z (graphSpray c.u (z t)) t ∧
    HasDerivAt J (polarSystem c.u (z t) (J t)) t := by
  intro z J
  have hcurve (s φ) (hs : s ∈ I) (h : (F (s,φ)).1 ∈ c.X '' c.D) :
      HasDerivAt (fun r => c.phase F (r,φ)) (graphSpray c.u (c.phase F (s,φ))) s :=
    c.to_graph (γ := fun r => (F (r,φ)).1) (V := fun r => (F (r,φ)).2) h
      ((hI.eventually_mem hs).mono fun _ hr => (hF _ hr φ).1)
  refine ⟨hcurve _ _ ht hx, ?_⟩
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (c.phase_near hI hF ht hx)
  obtain ⟨A', hAA, hoA, ht'⟩ := _root_.mem_nhds_iff.mp hA
  obtain ⟨B', hBB, hoB, hθ'⟩ := _root_.mem_nhds_iff.mp hB
  have h (s) (hs : s ∈ A') (φ) (hφ : φ ∈ B') :
      s ∈ I ∧ (F (s,φ)).1 ∈ c.X '' c.D := hAB (show (s,φ) ∈ A ×ˢ B from ⟨hAA hs,hBB hφ⟩)
  have hc : ContDiffOn ℝ 1 (c.phase F) (A' ×ˢ B') := by
    rintro ⟨s,φ⟩ hp
    exact (c.phase_regular (hF s (h s hp.1 φ hp.2).1 φ).2).contDiffWithinAt
  have hz : (z t).1 ∈ c.D := (c.coord_mem hx).1
  refine hasDerivAt_polarCovariantPair finrank_euclideanSpace_fin c.graph.1 c.graph.2.1
    hoA hoB hc (fun φ hφ s hs =>
      (hcurve s φ (h s hs φ hφ).1 (h s hs φ hφ).2).hasDerivWithinAt)
    (fun s hs φ hφ => (c.coord_mem (h s hs φ hφ).2).1) ht' hθ' ?_
  have hmet := c.graph.2.2.2.2.2 _ hz (z t).2 (z t).2
  rw [← hmet]
  change ⟪fderiv ℝ c.X (c.phase F (t,θ)).1 (c.phase F (t,θ)).2,
    fderiv ℝ c.X (c.phase F (t,θ)).1 (c.phase F (t,θ)).2⟫ = 1
  rw [c.lift_phase hI hF ht hx, real_inner_self_eq_norm_sq, (hF t ht θ).1.2.1, one_pow]

theorem pair_deriv (hI : IsOpen I) (hF : MassFlowOn S F I)
    (ht : t ∈ I) (hx : (F (t,θ)).1 ∈ c.X '' c.D) :
    let z := fun s => c.phase F (s,θ)
    let V := fun s => massPair S F (s,θ)
    let k := graphRayCurvature c.u z t
    let v := (F (t,θ)).2
    MassTangent S (F (t,θ)).1 (V t).1 ∧ MassTangent S (F (t,θ)).1 (V t).2 ∧
    ∃ A B, HasDerivAt (fun r => (V r).1) A t ∧ HasDerivAt (fun r => (V r).2) B t ∧
      ∀ y, MassTangent S (F (t,θ)).1 y →
        ⟪A,y⟫ = ⟪(V t).2,y⟫ ∧
        ⟪B,y⟫ = -k * (⟪(V t).1,y⟫ - ⟪v,(V t).1⟫ * ⟪v,y⟫) := by
  intro z V k v
  let J := c.jacobi F θ
  obtain ⟨hz, hJ⟩ := c.angular_system hI hF ht hx
  have ha : (z t).1 ∈ c.D := (c.coord_mem hx).1
  have hb : c.X (z t).1 = (F (t,θ)).1 := (c.coord_mem hx).2
  have he : ∀ᶠ r in 𝓝 t,
      fderiv ℝ c.X (z r).1 (J r).1 = (V r).1 ∧
      fderiv ℝ c.X (z r).1 (J r).2 = (V r).2 := by
    have hc : ContinuousAt (fun r => (r,θ)) t := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hc.eventually (c.phase_near hI hF ht hx)] with r hr
    exact c.angular_pair hI hF hr.1 hr.2
  obtain ⟨hx',hy'⟩ := he.self_of_nhds
  have hv : fderiv ℝ c.X (z t).1 (z t).2 = v := c.lift_phase hI hF ht hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← hb, ← hx']
    exact c.tangent ha _
  · rw [← hb, ← hy']
    exact c.tangent ha _
  have hx₀ : HasDerivAt (fun r => (z r).1) (z t).2 t := hz.fst
  have hJ' : HasDerivAt J (polarSystem c.u (z t) (J t)) t := hJ
  rw [polarSystem_apply] at hJ'
  obtain ⟨A,hA,hA'⟩ := c.lift_deriv (z := fun r => ((z r).1,(J r).1))
    ha (hx₀.prodMk hJ'.fst)
  obtain ⟨B,hB,hB'⟩ := c.lift_deriv (z := fun r => ((z r).1,(J r).2))
    ha (hx₀.prodMk hJ'.snd)
  refine ⟨A,B,hA.congr_of_eventuallyEq (he.mono fun _ hr => hr.1.symm),
    hB.congr_of_eventuallyEq (he.mono fun _ hr => hr.2.symm), ?_⟩
  intro y hy
  rw [← c.velocity hx hy, ← hx', ← hy', ← hv]
  change ⟪A, fderiv ℝ c.X (z t).1 (c.P y)⟫ = _ ∧
    ⟪B, fderiv ℝ c.X (z t).1 (c.P y)⟫ = _
  rw [hA', hB', show c.coord (F (t,θ)).1 = (z t).1 from rfl]
  simp only [X, c.graph.2.2.2.2.2 _ ha, Prod.mk.eta, sub_add_cancel]
  simp only [graphMetric, graphRayCurvature, k, inner_add_left, inner_sub_left,
    real_inner_smul_left, inner_neg_left, map_add, map_sub, map_neg, map_smul, smul_eq_mul]
  exact ⟨trivial, by ring⟩

end MassChart

end RemovableSingularityLean.OneSidedCurvature
