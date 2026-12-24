/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialFinal
public import RemovableSingularityLean.StableRemoval.RadialDivergence
public import RemovableSingularityLean.StableRemoval.RadialDriftBound
public import RemovableSingularityLean.StableRemoval.RadialStokes
public import RemovableSingularityLean.StableRemoval.RadialEnergy
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Exclusion of a contracting family of last weights

§7. The actual field expansion, radial divergence
identity and angular Stokes formula all use the same coefficient,
polar frame and test family. Shrinking compact supports provide
the small-radius condition for the estimates. Stability and the
contraction give the required energy bound.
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

theorem radial_application {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {θ : ℕ → ℝ} {f : ℕ → E3 → ℝ}
    {S : Set E3} {N e : E3 → E3} {C η : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hst : stable F S (U \ {0})) (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    (hη : 0 < η) (hθ : Tendsto θ atTop (𝓝 0))
    (hfamily : ∀ᶠ i in atTop, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∫ x in S, f i x^2 ∂μ) = 1)
    (hmoment : ∀ᶠ i in atTop,
      (∫ x in S, f i x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂μ) ≤ C)
    {R d : ℕ → ℝ} {Γ : ℕ → E3 → E3} {α : ℝ}
    (hα : 0 ≤ α) (hα' : α < 1)
    (hr : R =o[atTop] θ) (hd : d =o[atTop] θ)
    (hR : ∀ᶠ i in atTop, ∀ x ∈ S, f i x ≠ 0 → ‖x‖ ≤ R i)
    (hfield : ∀ᶠ i in atTop,
      let Y := radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y)) (f i)
      (∀ x ∈ S, ⟪N x,Γ i x⟫ = 0) ∧
      IntegrableOn (radialDefect S (f i) (Γ i)) S μ ∧
      (∫ x in S, radialDefect S (f i) (Γ i) x ∂μ) ≤ θ i^4 ∧
      ∃ (hY : MemLp (Y (Γ i)) 2 ((μ).restrict S))
        (hZ : MemLp (Y (radialX F S N e)) 2 ((μ).restrict S)),
        ‖hY.toLp _ - θ i • hZ.toLp _‖ ≤ α * ‖hY.toLp _‖ + d i) :
    False := by
  obtain ⟨A,_,henergy⟩ := radial_energy hL hL' hh hf hell hs hp hstat hst hc hn he hγ hα'
  have hlim : Tendsto (fun i => A*(θ i)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (tendsto_const_nhds (x := A)).mul (hθ.pow 2)
  obtain ⟨D₀,hD₀,hX₀⟩ := radial_expansion hL hf hell
  have h₀ : (0:E3) ∉ S := fun h => (hp.1 h).2 rfl
  have hr' := hr.trans_tendsto hθ
  obtain ⟨K,w,hw,hdrift⟩ := radial_drift_bound hL hh hf hell hs hp hstat hc hn he hγ hr'
  have hsub : ∀ᶠ i in atTop,
      ∀ y ∈ closure {x ∈ S | f i x ≠ 0}, y ∈ S ∧ ‖y‖ < min (1/8) (L/L⁻¹) := by
    have hu : 0 < min (1/8) (L/L⁻¹) := by positivity
    filter_upwards [hfamily,hR,hr'.eventually (gt_mem_nhds hu)] with i hi hiR hsmall
    let k := (Subtype.val : S → E3) '' tsupport (S.domRestrict (f i))
    have hk : IsCompact k := hi.2.2.1.isCompact.image continuous_subtype_val
    have hm : closure {x ∈ S | f i x ≠ 0} ⊆ k ∩ closedBall 0 (R i) := by
      refine closure_minimal ?_ (hk.isClosed.inter isClosed_closedBall)
      rintro x ⟨hx,hnz⟩
      exact ⟨⟨⟨x,hx⟩,subset_closure (show (⟨x,hx⟩ : S) ∈ Function.support
        (S.domRestrict (f i)) from hnz),rfl⟩,mem_closedBall_zero_iff.mpr (hiR x hx hnz)⟩
    intro y hy
    obtain ⟨⟨z,_,rfl⟩,hz⟩ := hm hy
    exact ⟨z.property,(mem_closedBall_zero_iff.mp hz).trans_lt hsmall⟩
  refine radial_physical_conflict (A := A) hL hL' hh hf hell hs hp hstat hc hn hme he hγ hη hθ
    ?_ hmoment hD₀ hα hα' hr hd hR (hX₀ hs h₀ hc hn he hγ) hfield (K := K) hw ?_ ?_
  · filter_upwards [hfamily,hsub,hR,hfield,hr.def zero_lt_one,hd.def zero_lt_one,
      hθ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
      hlim.eventually (gt_mem_nhds zero_lt_one)] with i hi hi' hiR hiF hb hc' ht hu
    obtain ⟨hΓ,hiδ,hδ,hY,hZ,hcon⟩ := hiF
    rw [one_mul,Real.norm_of_nonneg hi.1.le,Real.norm_eq_abs] at hb hc'
    have hrad (x) (hx : x ∈ S) (hz : f i x ≠ 0) : ‖x‖ ≤ θ i :=
      (hiR x hx hz).trans ((le_abs_self _).trans hb)
    have hE := henergy hi.1 ht (le_of_lt hu) ((le_abs_self _).trans hc') hi.2.1
      hi.2.2.1 hrad hi.2.2.2 hΓ hiδ hδ hY hZ hcon
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi',hi.2.2.2,hE⟩
  · filter_upwards [hfamily,hsub,hR,hdrift] with i hi hi' hiR hiD
    have hsmall (x) (hx : x ∈ S) (hz : f i x ≠ 0) : ‖x‖ < 1/8 :=
      (lt_min_iff.mp (hi' x (subset_closure ⟨hx,hz⟩)).2).1
    obtain ⟨hiT,hiH,hiV,hzero⟩ := radial_divergence hL hf hell hs hp hc hn he hγ
      hi.2.1 hi.2.2.1 hsmall
    refine ⟨hiD.1,hiT,hiH,hiV,hzero,?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
    exact hiD.2 (f i) hiR x hx
  intro B hB _
  obtain ⟨W,hW⟩ := radial_stokes hB
  refine ⟨W,?_⟩
  filter_upwards [hfamily] with i hi
  exact hW hs hp hc hn he hγ hi.2.1 hi.2.2.1

end RemovableSingularityLean.StableRemoval
