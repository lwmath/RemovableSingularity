/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowOrthogonal
public import RemovableSingularityLean.OneSidedCurvature.MassGaussChart
import RemovableSingularityLean.OneSidedCurvature.MassAngularGram
import RemovableSingularityLean.OneSidedCurvature.MassRayJacobi
import RemovableSingularityLean.LocalGeometry.GraphApproximation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# One signed Jacobi coefficient on every fan ray

§4. Use the same Gaussian curvature in every graph chart.
The angular metric is the square of the scalar solution throughout the
open strip, even beyond the minimizing part of a ray.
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

theorem MassFlowOn.gauss_continuous (hF : MassFlowOn S F I) (hI : IsOpen I)
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (θ : ℝ) :
    ContinuousOn (fun s => massGauss S (F (s,θ)).1) I := by
  intro t ht
  obtain ⟨c,hc,_⟩ := MassChart.exists_at hs hp ho
    (show (F (t,θ)).1 ∈ S from (hF _ ht θ).1.1)
  have hz : (c.phase F (t,θ)).1 ∈ c.D := (c.coord_mem hc).1
  have hd := (continuousOn_graphGauss_fderiv c.graph.1 c.graph.2.1).continuousAt
    (c.graph.1.mem_nhds hz)
  have hh : ContinuousAt (fun r => (r,θ)) t := continuousAt_id.prodMk_nhds continuousAt_const
  have hz' : ContinuousAt (fun r => (c.phase F (r,θ)).1) t :=
    (c.phase_regular (hF t ht θ).2).continuousAt.fst.comp (f := fun r => (r,θ)) hh
  refine ContinuousAt.continuousWithinAt ((hd.comp (f := fun r => (c.phase F (r,θ)).1) hz').congr ?_)
  filter_upwards [hh.eventually (c.phase_near hI hF ht hc)] with r hr
  exact (c.graphGauss_eq hs (c.coord_mem hr.2).1).trans
    (congrArg (massGauss S) (c.coord_mem hr.2).2)

theorem MassFlowOn.gram {a b z : E3} {j d : ℝ → ℝ} {T : ℝ}
    (hF : MassFlowOn S F I) (hI : IsOpen I)
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hT : 0 ≤ T) (hsub : Icc 0 T ⊆ I) (θ : ℝ)
    (h0 : ∀ φ, F (0,φ) = (z, rayDirection a b φ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hj : j 0 = 0) (hd : d 0 = 1)
    (hjac : ∀ t ∈ Icc 0 T, HasDerivAt j (d t) t ∧
      HasDerivAt d (-massGauss S (F (t,θ)).1 * j t) t) :
    let V := (F (T,θ)).2
    let W := (massAngular F (T,θ)).1
    ⟪V,W⟫ = 0 ∧ ⟪W,W⟫ = j T ^ 2 := by
  let X := fun s => (massPair S F (s,θ)).1
  let Y := fun s => (massPair S F (s,θ)).2
  have hi := hF.pair_initial hI hs hp ho (hsub (left_mem_Icc.mpr hT)) h0 θ
  have hx : X 0 = 0 := congrArg Prod.fst hi
  have hy : ‖Y 0‖ = 1 := by simp only [Y, hi, (ray_orthonormal ha hb hab θ).2.1]
  have hperp (t) (ht : t ∈ Icc 0 T) : ⟪(F (t,θ)).2, X t⟫ = 0 :=
    hF.orthogonal hI hs hp ho ht.1 ((Icc_subset_Icc_right ht.2).trans hsub) θ hx
  refine ⟨hperp T (right_mem_Icc.mpr hT),
    mass_angular_gram hT ((hF.gauss_continuous hI hs hp ho θ).mono hsub) hj hd hjac hx hy ?_⟩
  intro t ht
  obtain ⟨c,hc,_⟩ := MassChart.exists_at hs hp ho
    (show (F (t,θ)).1 ∈ S from (hF _ (hsub ht) θ).1.1)
  obtain ⟨hX,hY,A,B,hA,hB,h⟩ := c.pair_deriv hI hF (hsub ht) hc
  have hk : graphRayCurvature c.u (fun s => c.phase F (s,θ)) t =
      massGauss S (F (t,θ)).1 := (c.graphGauss_eq hs (c.coord_mem hc).1).trans
        (congrArg (massGauss S) (c.coord_mem hc).2)
  refine ⟨A,B,hA,hB,(h _ hX).1,(h _ hY).1,?_,?_⟩
  · have H := (h _ hX).2
    simpa only [X, hk, show ⟪(F (t,θ)).2, (massPair S F (t,θ)).1⟫ = 0 from hperp t ht,
      zero_mul, sub_zero] using H
  · have H := (h _ hY).2
    simpa only [X, Y, hk, show ⟪(F (t,θ)).2, (massPair S F (t,θ)).1⟫ = 0 from hperp t ht,
      zero_mul, sub_zero] using H

theorem MassFlowOn.jacobi {a b z : E3} {T ε : ℝ}
    (hF : MassFlowOn S F (Ioo (-ε) T)) (hε : 0 < ε) (hT : 0 < T)
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (h0 : ∀ φ, F (0,φ) = (z, rayDirection a b φ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) :
    let P := fun q => (F q).1
    ∃ j d : Q → ℝ, ∀ θ : ℝ,
      let k := fun r => massGauss S (P (r,θ))
      j (0,θ) = 0 ∧ d (0,θ) = 1 ∧ ContinuousOn k (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T,
        HasDerivAt (fun r => j (r,θ)) (d (t,θ)) t ∧
        HasDerivAt (fun r => d (r,θ)) (-k t * j (t,θ)) t ∧
        let L := fderiv ℝ P (t,θ)
        ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
        ⟪L (0,1), L (0,1)⟫ = j (t,θ) ^ 2 := by
  intro P
  have hsub : Ico 0 T ⊆ Ioo (-ε) T := fun _ h => ⟨(neg_lt_zero.mpr hε).trans_le h.1,h.2⟩
  have hk := fun θ => (hF.gauss_continuous isOpen_Ioo hs hp ho θ).mono hsub
  choose j d hj hd he using fun θ => mass_ray_jacobi hT (hk θ)
  refine ⟨fun q => j q.2 q.1, fun q => d q.2 q.1,
    fun θ => ⟨hj θ,hd θ,hk θ,fun t ht => ⟨(he θ t ht).1,(he θ t ht).2,?_⟩⟩⟩
  have hseg : Icc 0 t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hgram := hF.gram isOpen_Ioo hs hp ho ht.1 (hseg.trans hsub) θ h0
    ha hb hab (hj θ) (hd θ) (fun u hu => he θ u (hseg hu))
  have hf := ((hF t (hsub ht) θ).2.differentiableAt one_ne_zero).hasFDerivAt
  have hr : HasDerivAt (fun s => (s,θ)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have hP : HasFDerivAt P (fderiv ℝ P (t,θ)) (t,θ) := hf.fst.differentiableAt.hasFDerivAt
  have hrad : HasDerivAt (fun s => P (s,θ)) (fderiv ℝ P (t,θ) (1,0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := P) (f := fun s => (s,θ)) t hP hr
  have heq : fderiv ℝ P (t,θ) (1,0) = (F (t,θ)).2 :=
    hrad.unique (hF t (hsub ht) θ).1.2.2.1
  have hw : fderiv ℝ P (t,θ) (0,1) = (massAngular F (t,θ)).1 := by
    rw [show fderiv ℝ P (t,θ) = _ from hf.fst.fderiv]
    rfl
  dsimp only
  rw [heq,hw,real_inner_self_eq_norm_sq,
    show ‖(F (t,θ)).2‖ = 1 from (hF _ (hsub ht) θ).1.2.1, one_pow]
  exact ⟨rfl,hgram⟩

end RemovableSingularityLean.OneSidedCurvature
