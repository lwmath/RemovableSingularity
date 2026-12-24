/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinDistanceLocal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Local regularity of distance from a center

§2. Straight segments on a small coordinate ball give an intrinsic
Lipschitz bound, hence the distance from a fixed point is locally Lipschitz.
Finiteness propagates through the same balls. This matters for identifying
open intrinsic balls because the real conversion sends infinity to zero.
Use a countable subcover to apply Rademacher's theorem in finite dimensions.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter MeasureTheory OneSidedCurvature
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E3} {U : Set E} {X : E → E3}

private theorem exists_ball_intrinsicEDist_le (ho : IsOpen U) (hf : ContDiffOn ℝ 1 X U)
    (hm : MapsTo X U S) {x : E} (hx : x ∈ U) :
    ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧ ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      intrinsicEDist S (X y) (X z) ≤ ENNReal.ofReal (C * dist y z) := by
  obtain ⟨C, V, hV, hC⟩ := (hf.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (ho.mem_nhds hx))
  refine ⟨r, C, hr, ?_⟩
  intro y hy z hz
  have hline := (convex_ball x r).mapsTo_lineMap hy hz
  have hmap := (hm.mono_left (hsub.trans inter_subset_right)).comp hline
  have hlip := (hC.mono (hsub.trans inter_subset_left)).comp
    (lipschitzWith_lineMap (𝕜 := ℝ) y z).lipschitzOnWith hline
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    NNReal.coe_mul, coe_nndist, mul_one] using
    intrinsicEDist_le_of_lipschitzOnWith zero_le_one hmap hlip

private theorem finite_intrinsicEDist_of_le {p y z : E3} {d : ℝ}
    (hy : intrinsicEDist S p y ≠ ⊤)
    (hyz : intrinsicEDist S y z ≤ ENNReal.ofReal d) : intrinsicEDist S p z ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hy, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hyz⟩) (intrinsicEDist_triangle S p y z)

omit [InnerProductSpace ℝ E] in
private theorem lipschitzOnWith_chartDistance {C : ℝ≥0}
    (hb : ∀ y ∈ U, ∀ z ∈ U, intrinsicEDist S (X y) (X z) ≤ ENNReal.ofReal (C * dist y z))
    (p : E3) : LipschitzOnWith C (chartDistance S p X) U := by
  have hsub {y z : E} (hy : y ∈ U) (hz : z ∈ U) :
      chartDistance S p X y - chartDistance S p X z ≤ C * dist y z := by
    have h := (intrinsicEDist_triangle S p (X z) (X y)).trans (add_le_add_right (hb z hz y hy) _)
    have htop : intrinsicEDist S p (X z) = ⊤ → intrinsicEDist S p (X y) = ⊤ :=
      not_imp_not.mp fun hfin => finite_intrinsicEDist_of_le hfin (hb y hy z hz)
    have hr := ENNReal.toReal_le_add_of_top_imp_top h htop (fun ht => (ENNReal.ofReal_ne_top ht).elim)
    rw [ENNReal.toReal_ofReal (mul_nonneg C.coe_nonneg dist_nonneg), dist_comm z y] at hr
    exact sub_le_iff_le_add'.mpr hr
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hsub hy hz, by rw [dist_comm]; exact hsub hz hy⟩

/-- On an open coordinate domain the distance to the center is locally Lipschitz,
including on components that cannot be reached by finite-length paths. -/
theorem locallyLipschitzOn_chartDistance (ho : IsOpen U) (hf : ContDiffOn ℝ 1 X U)
    (hm : MapsTo X U S) (p : E3) : LocallyLipschitzOn U (chartDistance S p X) := by
  intro x hx
  obtain ⟨r, C, hr, hb⟩ := exists_ball_intrinsicEDist_le ho hf hm hx
  exact ⟨C, ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
    lipschitzOnWith_chartDistance hb p⟩

theorem continuousOn_chartDistance (ho : IsOpen U) (hf : ContDiffOn ℝ 1 X U)
    (hm : MapsTo X U S) (p : E3) : ContinuousOn (chartDistance S p X) U :=
  (locallyLipschitzOn_chartDistance ho hf hm p).continuousOn

/-- The preimage of a finite-radius intrinsic ball in the open chart is open. -/
theorem isOpen_shortGraphBall (ho : IsOpen U) (hf : ContDiffOn ℝ 1 X U)
    (hm : MapsTo X U S) (p : E3) (R : ℝ) :
    IsOpen {y | y ∈ U ∧ intrinsicEDist S p (X y) < ENNReal.ofReal R} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hy, hlt⟩
  obtain ⟨r, C, hr, hb⟩ := exists_ball_intrinsicEDist_le ho hf hm hy
  have hc := (continuousOn_chartDistance ho hf hm p).continuousAt (ho.mem_nhds hy)
  have he : ∀ᶠ z in 𝓝 y, chartDistance S p X z < R :=
    hc (Iio_mem_nhds (ENNReal.toReal_lt_of_lt_ofReal hlt))
  filter_upwards [ho.mem_nhds hy, ball_mem_nhds y hr, he] with z hz hz' hd
  have hfin := finite_intrinsicEDist_of_le hlt.ne_top (hb y (mem_ball_self hr) z hz')
  exact ⟨hz, (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr hd⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In a finite-dimensional open chart the distance is differentiable at
almost every point, for the volume measure of the coordinate space. -/
theorem ae_differentiableAt_chartDistance (ho : IsOpen U) (hf : ContDiffOn ℝ 1 X U)
    (hm : MapsTo X U S) (p : E3) :
    ∀ᵐ y ∂volume, y ∈ U → DifferentiableAt ℝ (chartDistance S p X) y := by
  choose! r C hr hb using fun x hx => exists_ball_intrinsicEDist_le ho hf hm (x := x) hx
  have hn : ∀ x ∈ U, ball x (r x) ∈ 𝓝[U] x :=
    fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx))
  obtain ⟨t, hsub, hct, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hn
  have ha : ∀ᵐ y ∂volume, ∀ x ∈ t, y ∈ ball x (r x) →
      DifferentiableWithinAt ℝ (chartDistance S p X) (ball x (r x)) y :=
    (ae_ball_iff hct).mpr fun x hx =>
      (lipschitzOnWith_chartDistance (hb x (hsub hx)) p).ae_differentiableWithinAt_of_mem
  filter_upwards [ha] with y hy hyU
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcov hyU)
  exact (hy x hx hyx).differentiableAt (isOpen_ball.mem_nhds hyx)

end RemovableSingularityLean.LocalGeometry
