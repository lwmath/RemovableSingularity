/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarPullback
public import RemovableSingularityLean.IntrinsicFlux.FluxCorrectionCost

/-!
# Keeping one inverse chart throughout a polar disk

§5. Use both local inverse identities throughout
one disk to compare the positive-density weak identity with the
pointwise error on the very same branch.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

local notation "Q" => ℝ × ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem flux_inverse_disk {S : Set E3} {A : Q → E3 × E3} {G : E3 → Q}
    {I : Set ℝ} {q : Q} (hA : MassFlowOn S A I) (ho : IsOpen I) (ht : q.1 ∈ I)
    (hG : ContDiffAt ℝ 1 G (A q).1) (hi : ∀ᶠ p in 𝓝 q, G (A p).1 = p)
    (hback : ∀ᶠ y in 𝓝[S] (A q).1, (G y).1 ∈ I ∧ (A (G y)).1 = y) :
    ∃ R : ℝ, 0 < R ∧ ∀ u ∈ ball (0 : Plane) R,
      let p := fluxPolarShift q u
      ContDiffAt ℝ 1 G (A p).1 ∧ (∀ᶠ z in 𝓝 p, G (A z).1 = z) ∧
        ∀ᶠ y in 𝓝[S] (A p).1, (G y).1 ∈ I ∧ (A (G y)).1 = y := by
  let P := fluxPolarShift q
  have hP : Tendsto P (𝓝 0) (𝓝 q) := by
    have hc : Continuous P := (continuous_const.add (PiLp.continuous_apply 2 _ 0)).prodMk
      (continuous_const.add (PiLp.continuous_apply 2 _ 1))
    simpa [P,fluxPolarShift] using hc.tendsto (0 : Plane)
  have hx : Tendsto (fun u => (A (P u)).1) (𝓝 0) (𝓝[S] (A q).1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hA _ ht q.2).2.fst.continuousAt.tendsto.comp hP,?_⟩
    filter_upwards [hP.eventually (continuousAt_fst.eventually (ho.eventually_mem ht))] with u hu
    exact (hA _ hu (P u).2).1.1
  have hc := (hx.mono_right nhdsWithin_le_nhds).eventually (hG.eventually (by simp))
  have hi' := hP.eventually (eventually_eventually_nhds.mpr hi)
  have hb := hx.eventually (eventually_eventually_nhdsWithin.mpr hback)
  exact Metric.mem_nhds_iff.mp (hc.and (hi'.and hb))

theorem flux_correction_domination {S : Set E3} {s f : E3 → ℝ} {x : E3}
    {L M C σ u a b' W r : ℝ} (hr : s x = r) (hu : fluxError S s x = u)
    (he : |W + (a-b')/r| ≤ 2*L*(gapBaseCurvature S x ^ 2 + gapBaseCurvature S x) +
      |u| * (2*M*gapBaseCurvature S x) + (C + σ*gapBaseCurvature S x)/r) :
    ENNReal.ofReal |f x ^ 2 * (W + (a-b')/s x)| ≤ fluxCorrectionCost S s f L M C σ x := by
  unfold fluxCorrectionCost
  rw [hr,hu,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (sq_nonneg _))


end RemovableSingularityLean.IntrinsicFlux
