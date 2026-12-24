/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCutDominated
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divergence identity for the polar coefficient

§7. The smooth interpolation is removed by dominated
convergence. The zero-speed locus needs no exceptional measure
hypothesis because the interpolation and the radial test agree
there for every transition scale.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Jet" => E3 × (ℝ × E3)

private theorem radial_divergence_inputs {S : Set E3} {N : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f)) :
    IntegrableOn (radialTest S N (fun _ => 1) f) S μ ∧
    IntegrableOn (fun x => f x^2 * (⟪x,N x⟫/‖x‖)^2) S μ ∧
    IntegrableOn (fun x => f x^2 * (1+‖x‖*gapBaseCurvature S x)) S μ := by
  obtain ⟨_,_,hlim⟩ := full_turn_lip_approx hs (isOpen_ball.sdiff isClosed_singleton)
    hp.1 (fun h => h.2 rfl) hl hk
  let G := fun q : Jet => 2 * q.2.1 * ⟪q.2.2,svProj (N q.1) q.1⟫
  let H := fun q : Jet => q.2.1^2 * (⟪q.1,N q.1⟫/‖q.1‖)^2
  let K := fun q : Jet => q.2.1^2 * (1+‖q.1‖*gapBaseCurvature S q.1)
  have hn : ContinuousOn (fun q : Jet => N q.1) (S ×ˢ univ) :=
    hc.comp continuousOn_fst
          (show MapsTo (fun q : Jet => q.1) (S ×ˢ univ) S from fun _ h => h.1)
  have hG : ContinuousOn G (S ×ˢ univ) := by
    have hu : ContinuousOn (fun q : Jet => svProj (N q.1) q.1) (S ×ˢ univ) :=
      continuousOn_fst.sub ((hn.inner (𝕜 := ℝ) continuousOn_fst).smul hn)
    exact (continuousOn_const.mul continuousOn_snd.fst).mul
      (continuousOn_snd.snd.inner (𝕜 := ℝ) hu)
  have hH : ContinuousOn H (S ×ˢ univ) := (continuousOn_snd.fst.pow 2).mul
    (((continuousOn_fst.inner (𝕜 := ℝ) hn).div continuousOn_fst.norm (fun _ h =>
      norm_ne_zero_iff.mpr (show _ ≠ (0:E3) from (hp.1 h.1).2))).pow 2)
  have hK : ContinuousOn K (S ×ˢ univ) := (continuousOn_snd.fst.pow 2).mul
    (continuousOn_const.add (continuousOn_fst.norm.mul
      ((continuousOn_gapBaseCurvature hs).comp continuousOn_fst
          (show MapsTo (fun q : Jet => q.1) (S ×ˢ univ) S from fun _ h => h.1))))
  have hi := (hlim G hG (by intro x _; simp [G])).2.1
  refine ⟨hi.congr_fun ?_ (measurableSet_gap_surface hs),
    (hlim H hH (by intro x _; simp [H])).2.1,(hlim K hK (by intro x _; simp [K])).2.1⟩
  intro x hx
  have hx' := norm_ne_zero_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
  dsimp only [G,radialTest]
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc ‖x‖,mul_inv_cancel₀ hx']
  ring

theorem radial_divergence {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (hr : ∀ x ∈ S, f x ≠ 0 → ‖x‖ < 1/8) :
    let a := radialA F N e
    let T := radialTest S N a f
    let H := fun x => f x^2 * a x * (⟪x,N x⟫/‖x‖)^2
    let V := radialDrift S N e a f
    IntegrableOn T S μ ∧ IntegrableOn H S μ ∧ IntegrableOn V S μ ∧
      (∫ x in S, T x ∂μ) + 2 * (∫ x in S, H x ∂μ) + (∫ x in S, V x ∂μ) = 0 := by
  intro a T H V
  let t := fun i : ℕ => 1 / ((i:ℝ)+1)
  have ht (i) : 0 < t i := by unfold t; positivity
  have hlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b := fun i => radialCutA F N e (t i)
  let W := fun i => radialDivergence S N e (b i) f
  let Z := radialDivergence S N e a f
  let J := radialTest S N (fun _ => 1) f
  let K := fun x => f x^2 * (1+‖x‖*gapBaseCurvature S x)
  obtain ⟨hiJ,hiH,hiK⟩ := radial_divergence_inputs hs hp hc hl hk
  obtain ⟨C,_,hb⟩ := radial_divergence_majorant hL hf hell
  let M := fun x => L⁻¹ * |J x| + C*K x
  have hi : IntegrableOn M S μ := (hiJ.abs.const_mul _).add (hiK.const_mul _)
  have hm := measurableSet_gap_surface hs
  have hcut (i) : ContinuousOn (b i) S ∧ IntegrableOn (W i) S μ ∧ (∫ x in S, W i x ∂μ) = 0 :=
    radial_cut_ibp hL hf hell hs hp hc hn he hγ hl hk (ht i)
  have hme (i) := (hcut i).2.1.aestronglyMeasurable
  have hdom (i) : ∀ᵐ x ∂(μ).restrict S, ‖W i x‖ ≤ M x := by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs]
    exact hb hs hp hc hn he hγ hr x hx _
  have htend : ∀ᵐ x ∂(μ).restrict S, Tendsto (fun i => b i x) atTop (𝓝 (a x)) ∧
      Tendsto (fun i => W i x) atTop (𝓝 (Z x)) := by
    filter_upwards [ae_restrict_mem hm] with x hx
    have h := radial_cut_limit (F := F) (e := e) (f := f) hx (hp.1 hx).2 hc
      (hn x hx).1 (he x hx).2 (hγ x hx) ht hlim
    exact ⟨tendsto_const_nhds.congr' (h.mono fun _ hi => hi.1.symm),
      tendsto_const_nhds.congr' (h.mono fun _ hi => hi.2.symm)⟩
  have hZ := htend.mono fun _ h => h.2
  have hiZ : IntegrableOn Z S μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop hme hZ,
      hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hdom hZ⟩
  have hz : (∫ x in S, Z x ∂μ) = 0 :=
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence M hme hi hdom hZ)
      (tendsto_const_nhds.congr fun i => (hcut i).2.2.symm)
  have ha : AEStronglyMeasurable a ((μ).restrict S) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hcut i).1.aestronglyMeasurable hm)
      (htend.mono fun _ h => h.1)
  have hmul {u : E3 → ℝ} (hiu : IntegrableOn u S μ) :
      IntegrableOn (fun x => a x * u x) S μ := by
    refine (hiu.abs.const_mul L⁻¹).mono' (ha.mul hiu.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have h := radial_A_bounds hL hf hell (hp.1 hx).1 (hn x hx).1 (he x hx).1 (he x hx).2
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hL.trans_le h.1)]
    exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
  have hiT : IntegrableOn T S μ := by
    refine (hmul hiJ).congr_fun ?_ hm
    intro x _
    dsimp only [T,radialTest]
    ring
  have hiH' : IntegrableOn H S μ := by
    refine (hmul hiH).congr_fun ?_ hm
    intro x _
    dsimp only [H]
    ring
  have hiV : IntegrableOn V S μ := by
    refine (hiZ.sub (hiT.add (hiH'.const_mul 2))).congr ?_
    filter_upwards with x
    change T x + 2 * H x + V x - (T x + 2 * H x) = V x
    ring
  refine ⟨hiT,hiH',hiV,?_⟩
  change (∫ x in S, T x + 2 * H x + V x ∂μ) = 0 at hz
  have hiTH : IntegrableOn (fun x => T x + 2*H x) S μ := hiT.add (hiH'.const_mul 2)
  rw [integral_add hiTH hiV,
    integral_add hiT (hiH'.const_mul 2),integral_const_mul] at hz
  exact hz

end RemovableSingularityLean.StableRemoval
