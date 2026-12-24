/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoMetric
public import RemovableSingularityLean.OneSidedCurvature.TubeIsoDerivative
public import RemovableSingularityLean.OneSidedCurvature.TubeTrace
import RemovableSingularityLean.OneSidedCurvature.TubeIsoScale
import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contracted isotropy for an aligned local equation

§4. Choose an aligned normal realizing the defect,
including at a perpendicular tie. The size u may be taken to be
the tilt plus the shifted height on the positive side.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_iso_aligned {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {u : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      let d := tubeDefect S N (tubeReference e w) x
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      x ∈ S → x ∈ U → x + (-h x) • e ∈ U → f + |h x| ≤ u →
      ∃ g, defines_surface_at 2 g S x ∧
        let v := fun y => svProj (N y) (leafNormal g y)
        let P := joP F (x,leafNormal g x)
        let A := tubeMetric F x (N x)
        let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
        let Z := ∑ i, P (G (A (b₃ i))) (G (b₃ i))
        let X := P (G (A (v x))) (G (A (v x)))
        let δ := C * u * (1 + (d + u)) * (d + u)
        l ^ 2 / 8 * d ^ 2 - δ ≤ Z ∧ 2 * X ≤ Z * ⟪A (v x),v x⟫ + δ * f ^ 2 := by
  obtain ⟨J,hJ,hmetric⟩ := tube_metric hJ₀
  obtain ⟨B₀,hB,htrace⟩ := tube_trace_uniform hl hL hJ₀
  let K := B₀ + 2 * J + 6 * L + 4
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨C,hC,hscale⟩ := tube_iso_scale hl hK
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hell hchord
    S U e x w u h f N d ho hu he hw hd hm href hs hstat hx hxU hyU hfu
  obtain ⟨g,hg,hn,hside,hclose,hdef,hproj,_,htr⟩ :=
    htrace hb hh hf hchord ho hu he hw hd hm href hs hstat hx hxU hyU
  refine ⟨g,hg,?_⟩
  intro v P A G Z X δ
  let n := leafNormal g x
  let R := tubeMetric F x n
  let W := (D (leafNormal g) x).comp (svProj n)
  let W₀ := tubeReference e w x
  let T := ((svProj n).comp (W - W₀)).comp (svProj n)
  obtain ⟨hc,hv,_,_⟩ := tube_height_jet he hw hd hm hxU
  have hhp := norm_pos_iff.mp (zero_lt_one.trans_le hv.1)
  have hN : ‖N x‖ = 1 := NormedSpace.norm_normalize hhp
  obtain ⟨hr,hsr,hR,hA,ha⟩ := hmetric hh hf hchord (hu hxU) hn hN hside
  have hgp : gradient g x ≠ 0 := by
    intro hz
    have hh' : ‖leafNormal g x‖ = 1 := hn
    simp [leafNormal,hz] at hh'
  obtain ⟨ht,_,hst⟩ := tube_project_symmetric hn
    (tube_shape_symmetric (contMDiffAt_iff_contDiffAt.mp hg.1) hgp) (tube_shape_symmetric hc hhp)
  have hdx : ‖W - W₀‖ ≤ d := (tube_norm_le_distance W W₀).trans_eq hdef.symm
  have hdp := (norm_nonneg _).trans hdx
  have heq : f = ‖v x‖ := (tube_angular_gradient hs hx hg he
    ((ho.eventually_mem hxU).mono hw)).1.self_of_nhdsWithin hx
  have hfx : f ∈ Icc (0 : ℝ) 1 := by
    rw [heq]
    exact ⟨norm_nonneg _,(tube_proj_le hN _).trans_eq hn⟩
  have hfu' := (le_add_of_nonneg_right (abs_nonneg (h x))).trans hfu
  have hKJ : J ≤ K := by unfold K; linarith
  have hKf := mul_le_mul_of_nonneg_right (show 4 * L ≤ K by unfold K; linarith) hfx.1
  have hT : ‖T‖ ≤ d + K * f := (norm_le_norm_sub_add T (W - W₀)).trans
    ((add_le_add (hproj.trans hKf) hdx).trans_eq (add_comm _ _))
  have hdT : d ≤ 2 * (K * f + ‖T‖) := hdef.trans_le ((tube_distance_le W W₀).trans
    (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ T).trans
      (add_le_add ((norm_sub_rev _ T).trans_le (hproj.trans hKf)) (le_refl _))) zero_le_two))
  have hAR : ‖A - R‖ ≤ K * u := ha.trans ((mul_le_mul_of_nonneg_left hclose hJ.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul (by unfold K; linarith) hfu' hfx.1 hK.le))
  have hGT : ‖G - T‖ ≤ K * f * (1 + d) :=
    (tube_iso_derivative hs hx hg ho he hw hd hm hxU hclose hdef).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold K; linarith) hfx.1)
        (by positivity))
  have htr' : |∑ i, ⟪R (T (b₃ i)),b₃ i⟫| ≤ K * u := by
    simp only [R,tube_metric_inner]
    exact htr.trans (mul_le_mul (by unfold K; linarith) hfu
      (add_nonneg hfx.1 (abs_nonneg _)) hK.le)
  have hxB : x ∈ B := closedBall_subset_ball (by norm_num) (hu hxU)
  have hest := hscale (v := v x) (hR.trans hKJ) (hA.trans hKJ) hdp hfx hfu' hT hdT hAR hGT
    hn hr ht hsr hst (fun z hz => by rw [tube_metric_inner]; exact hell x hxB n hn z hz) htr'
  rw [heq]
  simpa only [P,Z,X,A,δ,tube_metric_inner] using hest

end RemovableSingularityLean.OneSidedCurvature
