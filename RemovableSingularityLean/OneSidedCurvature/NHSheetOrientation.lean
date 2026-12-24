/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHSheetEquations
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import RemovableSingularityLean.OneSidedCurvature.TubeWallCurvature
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.LocalGeometry.JOJoint
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The reference normal in the height equation

§2 and §6. A change of normal changes every
shape column by the same sign. The Jacobi operator of an even
integrand is invariant under that simultaneous sign change.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature
open Set Filter Topology Metric InnerProductSpace RemovalCriteria NormedSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {F : E3 → E3 → ℝ} {a : ℝ} {c x n : E3}

private theorem nh_joH_neg (hh : ∀ y z (t : ℝ), F y (t • z) = |t| * F y z)
    (x n : E3) : joH F (x,-n) = -joH F (x,n) := by
  have he (y z : E3) : F y (-z) = F y z := by simpa using hh y z (-1)
  have hd (y z : E3) : D (F y) (-z) = -D (F y) z := by
    have h := fderiv_comp_smul (f := F y) (x := z) (-1 : ℝ)
    simp only [neg_one_smul,he] at h
    rw [h,neg_neg]
  simp only [joH,mixedNormalTrace,gradient,hd,map_neg,fderiv_fun_neg,neg_apply,
    inner_neg_right,Finset.sum_neg_distrib]

/-- The Hessian columns and the tangent gradient refer to a scalar
height and do not change under simultaneous reversal of n and A. -/
theorem nh_jacobi_neg (hh : ∀ y z (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (e A : Fin 2 → E3) (t : ℝ) (g : E3) (B : Fin 2 → E3) :
    joJacobi F (x,-n) e (-A) t g B = joJacobi F (x,n) e A t g B := by
  let L := (ContinuousLinearMap.id ℝ E3).prodMap (-(ContinuousLinearMap.id ℝ E3))
  have hl (y z : E3) : L (y,z) = (y,-z) := rfl
  have he : L (x,-n) = (x,n) := by rw [hl,neg_neg]
  have hP : joP F ∘ L = joP F := by
    funext p
    exact tube_hessian_even (hh p.1) p.2
  have hH : joH F ∘ L = -joH F := by
    funext p
    exact nh_joH_neg hh p.1 p.2
  have hp : DifferentiableAt ℝ (joP F) (L (x,-n)) := by rw [he]; exact joP_diff hf
  have hq : DifferentiableAt ℝ (joH F) (L (x,-n)) := by rw [he]; exact joH_diff hf
  have hp' := (hp.hasFDerivAt.comp (x,-n) L.hasFDerivAt).fderiv
  have hq' := (hq.hasFDerivAt.comp (x,-n) L.hasFDerivAt).fderiv
  rw [hP,he] at hp'
  rw [hH,he,fderiv_neg] at hq'
  have hv (v w : E3) : D (joP F) (x,-n) (v,-w) = D (joP F) (x,n) (v,w) := by
    rw [hp',ContinuousLinearMap.comp_apply,hl,neg_neg]
  have hv₀ : D (joP F) (x,-n) (-n,0) = -D (joP F) (x,n) (n,0) := by
    have h := hv (-n) 0
    rw [neg_zero] at h
    exact h.trans (by rw [show (-n,(0:E3)) = -(n,(0:E3)) by simp,map_neg])
  have hw : D (joH F) (x,-n) (-n,0) = D (joH F) (x,n) (n,0) := by
    have h := DFunLike.congr_fun hq' (-n,(0:E3))
    rw [neg_apply,ContinuousLinearMap.comp_apply,hl,neg_zero] at h
    have h' : D (joH F) (x,n) (-n,0) = -D (joH F) (x,n) (n,0) := by
      rw [show (-n,(0:E3)) = -(n,(0:E3)) by simp,map_neg]
    rw [h'] at h
    exact neg_injective h
  simp only [joJacobi,joDiv,joQ,joR,Pi.neg_apply,tube_hessian_even (hh x),hv,hv₀,hw,
    map_neg,neg_apply,neg_neg]

variable {T : Set E3} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {z : Plane}

/-- Pointwise agreement of the physical shape columns with those
of the graph, up to the sign of the reference normal. -/
theorem nh_sheet_shape (hT : embedded_surface T) (ha : 0 < a) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n a i u)
    (hz : z ∈ ball 0 1) :
    let Y := fun w => c + a • (i w + u w • n)
    let y := Y z
    let N := nhGraphNormal i n u
    let Q := i.toContinuousLinearMap.adjoint
    let f := fun j => nhGraphFrame i n u j z
    let A := fun j => D N z (Q (f j))
    let m := gapBaseNormal T y y
    let S := fun j => gapTangentialShape T (gapBaseNormal T y) y (f j)
    (m = N z ∧ S = a⁻¹ • A) ∨ (m = -N z ∧ S = -(a⁻¹ • A)) := by
  intro Y y N Q f A m S
  let R := fun p => a⁻¹ • Q (p-c)
  let h := fun p => ⟪n,p-c⟫ - a * u (R p)
  have hZ := tube_wall_zero_set (q := c) (v := u) hn hi ha hu.2.2
  have hR (w) (hw : w ∈ ball (0:Plane) 1) : R (Y w) = w := (hZ w hw).1
  have hjet (w) (hw : w ∈ ball (0:Plane) 1) :
      ContDiffAt ℝ 2 h (Y w) ∧ 1 ≤ ‖gradient h (Y w)‖ ∧
        gapLocalNormal h (Y w) = N w := by
    obtain ⟨hc,hm,hg,_⟩ := tube_wall_defining_jet (q := c) (x := Y w) (v := u) hn hi ha
      (by change ContDiffAt ℝ 2 u (R (Y w)); rw [hR w hw]; exact hu.1 _ hw)
    change gradient h (Y w) = n - i (gradient u (R (Y w))) at hg
    have hv := (tube_fixed_components hn hi u w 1).2
    rw [one_mul,one_div] at hv
    refine ⟨hc,hm,?_⟩
    unfold gapLocalNormal N
    rw [hg,hR w hw,nh_graph_normal,hv]
    rfl
  obtain ⟨hc,hm,hg⟩ := hjet z hz
  have hdef : defines_surface_at 2 h T y := by
    refine ⟨hc.contMDiffAt,?_,(hZ z hz).2⟩
    rw [mfderiv_eq_fderiv]
    intro heq
    change D h (Y z) = 0 at heq
    exact (norm_pos_iff.mp (zero_lt_one.trans_le hm)) (by rw [gradient,heq,map_zero])
  have hperp (w) : ⟪n,i w⟫ = 0 := (hi _).mpr ⟨w,rfl⟩
  let X := fun w => i w + u w • n
  have hX : DifferentiableAt ℝ X z :=
    (nh_graph_diff hn hperp (hu.1 z hz)).1.differentiableAt (by decide)
  have hY : HasFDerivAt Y (a • D X z) z := (hX.hasFDerivAt.const_smul a).const_add c
  have hN : DifferentiableAt ℝ (gapLocalNormal h) (Y z) :=
    (gap_local_normal_eventually hdef).self_of_nhds.1.differentiableAt one_ne_zero
  have he : N =ᶠ[𝓝 z] gapLocalNormal h ∘ Y :=
    (isOpen_ball.eventually_mem hz).mono fun w hw => (hjet w hw).2.2.symm
  have hd := ((hN.hasFDerivAt.comp z hY).congr_of_eventuallyEq he).fderiv
  have hcol (j) : D (gapLocalNormal h) y (svProj (gapLocalNormal h y) (f j)) = a⁻¹ • A j := by
    have ht : ⟪N z,f j⟫ = 0 := (nh_graph_frame_tangent hn hperp u z).2 j
    have hq : D X z (Q (f j)) = f j := nh_graph_tangent_inverse hn hperp (hu.1 z hz) ht
    have hv : svProj (gapLocalNormal h y) (f j) = f j := by
      change f j - ⟪gapLocalNormal h (Y z),f j⟫ • gapLocalNormal h (Y z) = f j
      rw [hg,ht,zero_smul,sub_zero]
    unfold A
    rw [hv,hd,ContinuousLinearMap.comp_apply,smul_apply,hq,map_smul,inv_smul_smul₀ ha.ne']
  rcases tube_local_shape hT (hu.2.2 z hz).1 hdef with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine Or.inl ⟨h₁.trans hg,?_⟩
    funext j
    unfold S
    rw [h₂]
    exact hcol j
  refine Or.inr ⟨h₁.trans (congrArg Neg.neg hg),?_⟩
  funext j
  unfold S
  rw [h₂,neg_apply]
  exact congrArg Neg.neg (hcol j)

/-- The trace in the reference normal and its shape is the physical
trace computed in the graph orientation. -/
theorem nh_sheet_reference (hT : embedded_surface T) (ha : 0 < a) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n a i u)
    (hz : z ∈ ball 0 1) (hh : ∀ y w (t : ℝ), F y (t • w) = |t| * F y w) :
    let y := c + a • (i z + u z • n)
    let N := nhGraphNormal i n u
    let Q := i.toContinuousLinearMap.adjoint
    let f := fun j => nhGraphFrame i n u j z
    let A := fun j => D N z (Q (f j))
    let m := gapBaseNormal T y y
    let S := fun j => gapTangentialShape T (gapBaseNormal T y) y (f j)
    ContDiffAt ℝ 3 (Function.uncurry F) (y,N z) →
    Orthonormal ℝ f ∧ (∀ j, ⟪m,f j⟫ = 0) ∧ svProj m = svProj (N z) ∧
      ∀ t g B, joJacobi F (y,m) f S t g B = joJacobi F (y,N z) f (a⁻¹ • A) t g B := by
  intro y N Q f A m S hf
  obtain ⟨he,ht⟩ := nh_graph_frame_tangent hn (fun w => (hi _).mpr ⟨w,rfl⟩) u z
  have ht' (j) : ⟪N z,f j⟫ = 0 := ht j
  have hs : (m = N z ∧ S = a⁻¹ • A) ∨ (m = -N z ∧ S = -(a⁻¹ • A)) :=
    nh_sheet_shape hT ha hn hi hu hz
  rcases hs with ⟨hm,hS⟩|⟨hm,hS⟩
  · rw [hm,hS]
    exact ⟨he,ht',rfl,fun _ _ _ => rfl⟩
  rw [hm,hS]
  refine ⟨he,fun j => by rw [inner_neg_left,ht',neg_zero],?_,nh_jacobi_neg hh hf f (a⁻¹ • A)⟩
  apply ContinuousLinearMap.ext
  intro v
  change v - ⟪-N z,v⟫ • (-N z) = v - ⟪N z,v⟫ • N z
  rw [inner_neg_left,neg_smul,smul_neg,neg_neg]

end RemovableSingularityLean.OneSidedCurvature
