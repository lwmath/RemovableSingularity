/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogCore
public import RemovableSingularityLean.OneSidedCurvature.TubeLogMultipliers
public import RemovableSingularityLean.OneSidedCurvature.TubeLogPotential
public import RemovableSingularityLean.OneSidedCurvature.TubeLogCompare
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Pointwise lower bound for the logarithmic weak test

§4. This is the density inequality in a defining equation.
The two estimates on the corrected pair are exactly those provided by
the affine equation on a window.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_density {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ {ξ : ℝ}, 0 < ξ →
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {η τ : ℝ},
      let h := graphHeight e w
      let N := leafNormal h
      let d := tubeDefect S N (tubeReference e w) x
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      S ⊆ U → x ∈ S → x + (-h x) • e ∈ U → η ∈ Ioo (0 : ℝ) 1 →
      0 ≤ h x → 0 < τ → h x + τ ≤ 1 →
      ∀ g, defines_surface_at 2 g S x →
        let n := leafNormal g x
        let A := (D (leafNormal g) x).comp (svProj n)
        let P := joP F (x,n)
        let v := fun i => tubeComponent e (b₃ i) w (leafNormal g)
        let b := fun i => tubeLogComponent F e (b₃ i) w (leafNormal g)
        let s := tubeLogSquare F e w (leafNormal g) τ
        let a := (2 * s x)⁻¹ • gapBaseGradient S s x
        let m := fun i y => b i y / s y
        let f := tubeTilt S e w x
        ∀ {E : Fin 2 → E3} {R : Fin 3 → E3 →L[ℝ] ℝ} {r : Fin 3 → ℝ},
        Orthonormal ℝ E →
        (∀ i, ‖R i‖ ≤ C₀ * (f + |h x|) ∧ |r i| ≤ C₀ * (d + f + |h x|)) →
        ∀ {ψ : ℝ}, 0 ≤ ψ → ∀ V : E3,
        let q := joQ F (x,n) E (fun i => A (E i))
        let T := fun i => ψ • gapBaseGradient S (m i) x + m i x • V
        let J := fun i => P (gapBaseGradient S (v i) x) (T i) - q * v i x * (ψ * m i x)
          - R i (T i) + r i * (ψ * m i x)
        η * P a V - B₁ * η * ‖V‖ - ψ * (ξ * η ^ 2 * ‖a‖ ^ 2 + C * (1 + d ^ 2)) ≤
          η * ∑ i, J i := by
  obtain ⟨K₁,h₁,hlocal⟩ := tube_log_local_uniform hl hL hJ₀
  obtain ⟨K₂,h₂,hmul⟩ := tube_log_multipliers hl hL hJ₀
  obtain ⟨K₃,h₃,hpot⟩ := tube_log_potential hL hJ₀
  obtain ⟨K₄,h₄,hmetric⟩ := tube_metric hJ₀
  let K := C₀ + K₁ + K₂ + K₃ + K₄
  have hk : 0 < K := by unfold K; positivity
  refine ⟨4 * K ^ 3,by positivity,?_⟩
  intro ξ hξ
  obtain ⟨c,C,hc,hC,hcore⟩ := tube_log_core hl hL hJ₀ hξ
  obtain ⟨B₀,hB,hcmp⟩ := tube_log_compare hk hc hC
  refine ⟨B₀,hB,?_⟩
  intro F hb hh hf hell hchord
    S U e x w η τ h N d ho hu he hw hd hm href hs hstat hsu hx hyU hη h₀ hτ hH
    g hg n A P v b s a m f E R r hE hR ψ hψ V q T J
  have hxU := hsu hx
  have hp := add_pos_of_nonneg_of_pos h₀ hτ
  obtain ⟨hpos,_,_,_,_,_,herr,_⟩ := hlocal hh hf hell hchord ho hu he hw hd hm hs hsu hx hg hp
  obtain ⟨hku,hG,hW⟩ := hmul hh hf hell hchord ho hu he hw hd hm hs hsu hx hg hp
  have hq := hpot hf hchord hs hx hg (hu hxU) he (hw x hxU) (hd x hxU) (hm x hxU) hE
  have hi := hcore hb hh hf hell hchord ho hu he hw hd hm href hs hstat hsu hx hyU hη h₀ hτ hH g hg
  let u := f + (h x + τ)
  let Y := fun y => svProj (N y) (leafNormal g y)
  let G := (svProj n).comp (ContinuousLinearMap.adjoint (D Y x))
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hn₀ : ‖N x‖ = 1 := NormedSpace.norm_normalize
    (norm_pos_iff.mp (zero_lt_one.trans_le (tube_height_jet he hw hd hm hxU).2.1.1))
  have hf' := hf x (closedBall_subset_ball (by norm_num) (hu hxU)) n
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hP : ‖P‖ ≤ K := by
    have hh' := (hmetric hh hf hchord (hu hxU) hn hn (by rw [real_inner_self_eq_norm_sq]; positivity)).2.2.1
    refine ContinuousLinearMap.opNorm_le_bound _ hk.le fun t => ?_
    rw [← (toDual ℝ E3).symm.norm_map (P t)]
    exact (tubeMetric F x n).le_of_opNorm_le (hh'.trans (by unfold K; linarith)) _
  obtain ⟨heq,_,_,hcomp⟩ := tube_angular_gradient hs hx hg he ((ho.eventually_mem hxU).mono hw)
  have heq' : f = ‖Y x‖ := heq.self_of_nhdsWithin hx
  have hv : f ∈ Icc (0 : ℝ) 1 := by rw [heq']; exact ⟨norm_nonneg _,(tube_proj_le hn₀ _).trans_eq hn⟩
  have hu' : u ∈ Icc (0 : ℝ) 2 := ⟨add_nonneg hv.1 hp.le,by unfold u; linarith [hv.2]⟩
  have hd' : 0 ≤ d := by
    simp only [d,tubeDefect,tubeChoice,tubeDistance]
    split_ifs <;> positivity
  have hX (i) : gapBaseGradient S (v i) x = G (b₃ i) := hcomp _
  simp only [J,hX]
  have hK₂ : K₂ ≤ K := by unfold K; linarith
  have hdu := add_nonneg hd' hu'.1
  refine hcmp (v := Y x) (G := G) (A := tubeMetric F x (N x))
    (W := fun i => gapBaseGradient S (m i) x) (q := q) (R := R) (g := r)
    (T := gapBaseGradient S s x) hpos hd' hu' (hku.trans (mul_le_mul_of_nonneg_right hK₂ hpos.le))
    hη hP (joP_symmetric hf') (hG.trans (mul_le_mul_of_nonneg_right hK₂ hdu))
    (heq'.symm.trans_le (le_add_of_nonneg_right hp.le))
    (herr.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (sq_nonneg u)))
    (hq.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity))) ?_ ?_ hi hψ V
  · intro i
    obtain ⟨hb',he',hw'⟩ := hW _ ((b₃).orthonormal.1 i)
    exact ⟨hb'.trans (mul_le_mul_of_nonneg_right hK₂ hu'.1),
      he'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK₂ hu'.1) hpos.le),
      hw'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK₂ hdu) hpos.le)⟩
  intro i
  have hK₀ : C₀ ≤ K := by unfold K; linarith
  have hu₀ : f + |h x| ≤ u := by unfold u; rw [abs_of_nonneg h₀]; linarith
  exact ⟨(hR i).1.trans ((mul_le_mul_of_nonneg_left hu₀ hC₀.le).trans
    (mul_le_mul_of_nonneg_right hK₀ hu'.1)),(hR i).2.trans
      ((mul_le_mul_of_nonneg_left (show d + f + |h x| ≤ d + u by linarith only [hu₀]) hC₀.le).trans
        (mul_le_mul_of_nonneg_right hK₀ hdu))⟩

end RemovableSingularityLean.OneSidedCurvature
