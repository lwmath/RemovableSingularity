/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Local control of Riemannian distance by the differential

For the chart comparison at §2, we need one neighborhood on
which both endpoints can vary. Nearly minimizing paths between points in a smaller
ball stay in the region on which the derivative bound holds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped Bundle ContDiff ENNReal Manifold Topology
open Bundle Set MeasureTheory Filter Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [EMetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    {N : Type*} [EMetricSpace N] [ChartedSpace F N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, F) x)]
    [IsRiemannianManifold 𝓘(ℝ, F) N]

local notation "I₁" => 𝓘(ℝ, E)
local notation "I₂" => 𝓘(ℝ, F)

private theorem edist_le_mul_pathELength {K : ℝ≥0∞} (hK : K ≠ ⊤)
    {f : M → N} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I₁ I₂ 1 f (γ t) ∧
      ∀ v, ‖mfderiv I₁ I₂ f (γ t) v‖ₑ ≤ K * ‖v‖ₑ) :
    edist (f (γ 0)) (f (γ 1)) ≤ K * pathELength I₁ γ 0 1 := by
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) I₂ 1 (f ∘ γ) (Icc 0 1) :=
    fun t ht => ((hf t ht).1.comp t (hγ t)).contMDiffWithinAt
  rw [IsRiemannianManifold.out (I := I₂)]
  refine (riemannianEDist_le_pathELength hc rfl rfl zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
    ← lintegral_const_mul' _ _ hK]
  refine setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
  rw [mfderiv_comp t ((hf t ht).1.mdifferentiableAt one_ne_zero)
    ((hγ t).mdifferentiableAt one_ne_zero)]
  exact (hf t ht).2 _

variable [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- A pointwise bound on the differential throughout a neighborhood controls
all pairs of distances in a possibly smaller neighborhood, with the same factor. -/
theorem exists_local_edist_le_of_mfderiv {K : ℝ≥0∞} (hK₀ : K ≠ 0) (hK : K ≠ ⊤)
    {x : M} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I₁ I₂ 1 f z ∧
      ∀ v, ‖mfderiv I₁ I₂ f z v‖ₑ ≤ K * ‖v‖ₑ) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, edist (f y) (f z) ≤ K * edist y z := by
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.mp hf
  have hr' := ENNReal.half_pos hr.ne'
  refine ⟨Metric.eball x (r / 2 / 2), Metric.eball_mem_nhds _ (ENNReal.half_pos hr'.ne'),
    fun y hy z hz => ?_⟩
  have hy' := Metric.mem_eball.mp hy
  have hz' := Metric.mem_eball'.mp hz
  have hyz : edist y z < r / 2 :=
    (edist_triangle y x z).trans_lt ((ENNReal.add_lt_add hy' hz').trans_eq (ENNReal.add_halves _))
  rw [mul_comm, ← ENNReal.div_le_iff hK₀ hK]
  by_contra! h
  have hd : riemannianEDist I₁ y z < min (edist (f y) (f z) / K) (r / 2) := by
    rw [← IsRiemannianManifold.out]
    exact lt_min h hyz
  obtain ⟨γ, h0, h1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hd zero_lt_one
  obtain ⟨hsmall, hstay⟩ := lt_min_iff.mp hlen
  have hbad : pathELength I₁ γ 0 1 * K < edist (f y) (f z) :=
    (ENNReal.lt_div_iff_mul_lt (.inl hK₀) (.inl hK)).mp hsmall
  rw [mul_comm, ← h0, ← h1] at hbad
  refine hbad.not_ge (edist_le_mul_pathELength hK hγ (fun t ht => hball ?_))
  have hdist : edist (γ t) y < r / 2 := by
    rw [edist_comm, IsRiemannianManifold.out (I := I₁)]
    exact (riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht.1).trans_lt
      ((pathELength_mono le_rfl ht.2).trans_lt hstay)
  apply Metric.mem_eball.mpr
  have hy'' : edist y x < r / 2 :=
    hy'.trans_le (le_self_add.trans_eq (ENNReal.add_halves (r / 2)))
  exact (edist_triangle _ y x).trans_lt
    ((ENNReal.add_lt_add hdist hy'').trans_eq (ENNReal.add_halves _))

end RemovableSingularityLean.LocalGeometry

end
