/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowAngle
import RemovableSingularityLean.OneSidedCurvature.MassFlowOrthogonal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases

/-!
# Coverage by a fixed geodesic fan

The two initial velocities at zero and π/2 form an orthonormal basis of
the tangent plane. The principal argument gives the angle in this basis,
and geodesic uniqueness propagates the initial match to positive times.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem flux_plane_direction {a b v : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) (hv : ‖v‖ = 1) :
    ∃ θ ∈ Ioc (-π) π, rayDirection a b θ = v := by
  let e : Fin 2 → Plane := ![a,b]
  have hba := (real_inner_comm a b).trans hab
  have hor : Orthonormal ℝ e := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [e, ha, hb, hab, hba]
  let E := OrthonormalBasis.mk hor
    (hor.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let L := Complex.isometryOfOrthonormal E
  let z := L.symm v
  have hn : ‖z‖ = 1 := (L.symm.norm_map v).trans hv
  have hL : Complex.isometryOfOrthonormal E z = v := L.apply_symm_apply _
  refine ⟨z.arg, z.arg_mem_Ioc, ?_⟩
  rw [rayDirection, Complex.cos_arg (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),
    Complex.sin_arg, hn, div_one, div_one]
  simp only [Complex.isometryOfOrthonormal_apply, E, OrthonormalBasis.coe_mk] at hL
  exact hL

theorem flux_frame_cover {S U : Set E3} {p a b v : E3} {d δ : ℝ} {A : ℝ × ℝ → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hv : ‖v‖ = 1) (htan : MassTangent S p v) :
    ∃ θ ∈ Ioc (-π) π, A (0,θ) = (p,v) := by
  have hz : (0 : ℝ) ∈ Ioo (-δ) (2*d) := ⟨neg_lt_zero.mpr hδ, mul_pos zero_lt_two hd⟩
  have hx : p ∈ S := by
    have h : (A (0,0)).1 ∈ S := (hA _ hz 0).1.1
    rw [h0] at h
    exact h
  have ht (θ) : MassTangent S p (rayDirection a b θ) := by
    have h := hA.tangent isOpen_Ioo hz θ
    rw [h0] at h
    exact h
  have hta : MassTangent S p a := by simpa [rayDirection] using ht 0
  have htb : MassTangent S p b := by simpa [rayDirection] using ht (π / 2)
  obtain ⟨c, hc, hcp, hu⟩ := MassChart.exists_at hs hp ho hx
  have hcoord : c.coord p = 0 := by rw [MassChart.coord, hcp, sub_self]
  have hdom := (c.coord_mem hc).1
  rw [hcoord] at hdom
  have hdu := (c.graph.2.1.contDiffAt (c.graph.1.mem_nhds hdom)).differentiableAt (by decide)
  have he {w} (hw : MassTangent S p w) : c.i (c.P w) = w := by
    have hh := c.velocity hc hw
    rw [hcoord, MassChart.X, fderiv_tangentGraph_apply _ _ _ hdu, hu, zero_apply,
      zero_smul, add_zero] at hh
    exact hh
  have ha' : ‖c.P a‖ = 1 := by rw [← c.i.norm_map, he hta, ha]
  have hb' : ‖c.P b‖ = 1 := by rw [← c.i.norm_map, he htb, hb]
  have hv' : ‖c.P v‖ = 1 := by rw [← c.i.norm_map, he htan, hv]
  have hab' : ⟪c.P a, c.P b⟫ = 0 := by rw [← c.i.inner_map_map, he hta, he htb, hab]
  obtain ⟨θ, hθ, hvθ⟩ := flux_plane_direction ha' hb' hab' hv'
  refine ⟨θ, hθ, ?_⟩
  have h := congrArg c.i hvθ
  rw [rayDirection, map_add, map_smul, map_smul, he hta, he htb, he htan] at h
  rw [h0]
  exact Prod.ext rfl h

theorem flux_frame_arrival {S U : Set E3} {p a b : E3} {d δ δ' t : ℝ}
    {A : ℝ × ℝ → E3 × E3} {γ V : ℝ → E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hδ' : 0 < δ') (hγ : ∀ r ∈ Ioo (-δ') (2*d), MassUnitAt S γ V r)
    (hγ₀ : γ 0 = p) (ht : t ∈ Ioo 0 (2*d)) :
    ∃ θ ∈ Ioc (-π) π, A (t,θ) = (γ t,V t) := by
  have hz : (0 : ℝ) ∈ Ioo (-δ') (2*d) := ⟨neg_lt_zero.mpr hδ', mul_pos zero_lt_two hd⟩
  have htang : MassTangent S p (V 0) :=
    ⟨γ, 0, hγ₀, (hγ _ hz).2.2.1, (isOpen_Ioo.eventually_mem hz).mono fun _ h => (hγ _ h).1⟩
  obtain ⟨θ, hθ, hθ₀⟩ := flux_frame_cover hs hp ho hd hδ ha hb hab hA h0 (hγ _ hz).2.1 htang
  rw [← hγ₀] at hθ₀
  let I := Ioo (max (-δ) (-δ')) (2*d)
  have hzero : (0 : ℝ) ∈ I := ⟨max_lt (neg_lt_zero.mpr hδ) hz.1, hz.2⟩
  have ht' : t ∈ I := ⟨hzero.1.trans ht.1, ht.2⟩
  have hI : I ⊆ Ioo (-δ) (2*d) := fun _ h => ⟨(le_max_left _ _).trans_lt h.1, h.2⟩
  have hI' : I ⊆ Ioo (-δ') (2*d) := fun _ h => ⟨(le_max_right _ _).trans_lt h.1, h.2⟩
  obtain ⟨hx, hy⟩ := mass_unit_unique hs hp ho isOpen_Ioo isPreconnected_Ioo
    (fun s h => (hA s (hI h) θ).1) (fun s h => hγ s (hI' h)) hzero
    (congrArg Prod.fst hθ₀) (congrArg Prod.snd hθ₀) t ht'
  exact ⟨θ, hθ, Prod.ext hx hy⟩

end RemovableSingularityLean.IntrinsicFlux
