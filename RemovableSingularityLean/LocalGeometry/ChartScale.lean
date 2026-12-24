/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Rescaling the Euclidean integrand

§2. A position direction acquires a factor of the scale,
whereas the normal variable is unchanged. Continuity of the resulting
multilinear maps gives convergence through order three and a common modulus
on compact subcharts.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped ContDiff

local notation "P" => E3 × E3

noncomputable section

/-- Integrand in coordinates centered at `x₀` and rescaled by `t`. -/
@[expose] def chartScale (F : P → ℝ) (x₀ : E3) (t : ℝ) (p : P) : ℝ :=
  F (x₀ + t • p.1, p.2)

/-- The linear part of the coordinate change on position and normal variables. -/
@[expose] def chartScaleLinear (t : ℝ) : P →L[ℝ] P :=
  (t • ContinuousLinearMap.id ℝ E3).prodMap (ContinuousLinearMap.id ℝ E3)

theorem chartScaleLinear_apply (t : ℝ) (v : P) :
    chartScaleLinear t v = (t • v.1, v.2) := rfl

theorem chartScale_zero (F : P → ℝ) (x₀ : E3) :
    chartScale F x₀ 0 = fun p => F (x₀, p.2) := by
  funext p
  simp only [chartScale, zero_smul, add_zero]

variable {F : P → ℝ} {x₀ : E3} {t : ℝ} {p : P} {k : ℕ}

theorem contDiffAt_chartScale (hF : ContDiffAt ℝ 3 F (x₀ + t • p.1, p.2)) :
    ContDiffAt ℝ 3 (chartScale F x₀ t) p := by
  have hc : ContDiffAt ℝ 3 (fun q : P => (x₀ + t • q.1, q.2)) p :=
    ((contDiffAt_const (c := x₀)).add ((contDiffAt_const (c := t)).smul contDiffAt_fst)).prodMk
      contDiffAt_snd
  exact hF.comp p hc

/-- Chain rule through order three for the affine rescaling, including scale zero. -/
theorem iteratedFDeriv_chartScale (hF : ContDiffAt ℝ 3 F (x₀ + t • p.1, p.2)) (hk : k ≤ 3) :
    iteratedFDeriv ℝ k (chartScale F x₀ t) p =
      (iteratedFDeriv ℝ k F (x₀ + t • p.1, p.2)).compContinuousLinearMap
        (fun _ => chartScaleLinear t) := by
  let a := (x₀, (0 : E3))
  let L := chartScaleLinear t
  have ha (q : P) : a + L q = (x₀ + t • q.1, q.2) := by
    simp only [a, L, chartScaleLinear_apply, Prod.mk_add_mk, zero_add]
  let G := fun q : P => F (a + q)
  have hg : ContDiffAt ℝ 3 G (L p) := by
    rw [← ha] at hF
    exact hF.comp (L p) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp (hg.eventually (by decide))
  have hG : ContDiffOn ℝ 3 G U := ho.contDiffOn_iff.mpr fun _ h => hU h
  have hL := ho.preimage L.continuous
  have hk' : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
  have h := L.iteratedFDerivWithin_comp_right hG ho.uniqueDiffOn hL.uniqueDiffOn hp hk'
  rw [iteratedFDerivWithin_of_isOpen k hL (show p ∈ L ⁻¹' U from hp),
    iteratedFDerivWithin_of_isOpen k ho hp] at h
  have he : chartScale F x₀ t = G ∘ L := by
    funext q
    exact congrArg F (ha q).symm
  rw [he, h]
  unfold G
  rw [iteratedFDeriv_comp_add_left, ha]

/-- Every mixed direction has its position component multiplied by `t`. -/
theorem iteratedFDeriv_chartScale_apply (hF : ContDiffAt ℝ 3 F (x₀ + t • p.1, p.2))
    (hk : k ≤ 3) (v : Fin k → P) :
    iteratedFDeriv ℝ k (chartScale F x₀ t) p v =
      iteratedFDeriv ℝ k F (x₀ + t • p.1, p.2) (fun i => (t • (v i).1, (v i).2)) := by
  rw [iteratedFDeriv_chartScale hF hk]
  rfl

/-- When the slots in `s` are position derivatives and all others are normal
derivatives, the entire factor is `t ^ s.card`. -/
theorem iteratedFDeriv_chartScale_mixed (hF : ContDiffAt ℝ 3 F (x₀ + t • p.1, p.2))
    (hk : k ≤ 3) (v : Fin k → P) (s : Finset (Fin k))
    (hx : ∀ i ∈ s, (v i).2 = 0) (hz : ∀ i ∉ s, (v i).1 = 0) :
    iteratedFDeriv ℝ k (chartScale F x₀ t) p v =
      t ^ s.card * iteratedFDeriv ℝ k F (x₀ + t • p.1, p.2) v := by
  have he : (fun i => (t • (v i).1, (v i).2)) =
      (fun i => (if i ∈ s then t else (1 : ℝ)) • v i) := by
    funext i
    by_cases hi : i ∈ s
    · exact Prod.ext (by simp [hi]) (by simp [hi, hx i hi])
    · exact Prod.ext (by simp [hi, hz i hi]) (by simp [hi])
  rw [iteratedFDeriv_chartScale_apply hF hk, he, ContinuousMultilinearMap.map_smul_univ,
    Finset.prod_ite_mem _ s (fun _ => t), Finset.univ_inter, Finset.prod_const, smul_eq_mul]

/-- Operator at the original position, with the scale applied to each input. -/
private def scaledDerivative (F : P → ℝ) (k : ℕ) (u : ℝ × P) : P [×k]→L[ℝ] ℝ :=
  (iteratedFDeriv ℝ k F u.2).compContinuousLinearMap (fun _ => chartScaleLinear u.1)

private theorem continuousAt_scaledDerivative (hF : ContDiffAt ℝ 3 F p) (hk : k ≤ 3) :
    ContinuousAt (scaledDerivative F k) (t, p) := by
  have hL : Continuous chartScaleLinear := by
    exact Continuous.prod_mapL ℝ
      (continuous_id.smul (continuous_const (y := ContinuousLinearMap.id ℝ E3)))
      (continuous_const (y := ContinuousLinearMap.id ℝ E3))
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin k => P) (fun _ : Fin k => P) ℝ
  have hC : Continuous (fun u : ℝ × P => C (fun _ => chartScaleLinear u.1)) :=
    C.cont.comp (continuous_pi (fun _ => hL.comp continuous_fst))
  have hk' : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
  exact hC.continuousAt.clm_apply
    ((hF.continuousAt_iteratedFDeriv hk').comp continuous_snd.continuousAt)

/-- Joint continuity, with the derivative still taken only in the position and normal slots. -/
theorem continuousAt_iteratedFDeriv_chartScale
    (hF : ContDiffAt ℝ 3 F (x₀ + t • p.1, p.2)) (hk : k ≤ 3) :
    ContinuousAt (fun u : ℝ × P => iteratedFDeriv ℝ k (chartScale F x₀ u.1) u.2) (t, p) := by
  let B := fun u : ℝ × P => (x₀ + u.1 • u.2.1, u.2.2)
  have hB : Continuous B := by
    exact (continuous_const.add (continuous_fst.smul continuous_snd.fst)).prodMk continuous_snd.snd
  have hc : ContinuousAt (fun u : ℝ × P => scaledDerivative F k (u.1, B u)) (t, p) :=
    (continuousAt_scaledDerivative (t := t) hF hk).comp (x := (t, p))
      (f := fun u : ℝ × P => (u.1, B u))
      (continuous_fst.prodMk hB).continuousAt
  apply hc.congr_of_eventuallyEq
  have hn : ∀ᶠ u in 𝓝 (t, p), ContDiffAt ℝ 3 F (B u) :=
    hB.continuousAt.eventually (hF.eventually (by decide))
  filter_upwards [hn] with u hu
  exact iteratedFDeriv_chartScale hu hk

private theorem scale_uniform_limit {E : Type*} [MetricSpace E] {G : ℝ → P → E}
    {K : Set P} (hK : IsCompact K)
    (hG : ∀ p ∈ K, ContinuousAt (fun u : ℝ × P => G u.1 u.2) (0, p)) :
    TendstoUniformlyOn G (G 0) (𝓝[>] 0) K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  apply nhdsWithin_le_nhds
  apply hK.eventually_forall_of_forall_eventually
  intro p hp
  have hc : ContinuousAt (fun u : ℝ × P => G 0 u.2) (0, p) :=
    (hG p hp).comp (x := (0, p)) (f := fun u : ℝ × P => ((0 : ℝ), u.2))
      (continuous_const.prodMk continuous_snd).continuousAt
  exact (hc.dist (hG p hp)).eventually_lt continuousAt_const (by simpa only [dist_self] using hε)

variable {U : Set E3}

/-- Local C³ convergence to the integrand frozen at the center. For a fixed
compact test set away from the zero section all the rescaled points eventually
lie in the chart. The derivatives converge in multilinear operator norm. -/
theorem chartScale_tendstoUniformlyOn
    (hU : IsOpen U) (hF : ∀ x ∈ U, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (x, z))
    (hx : x₀ ∈ U) {K : Set P} (hK : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ K, x₀ + t • p.1 ∈ U ∧ ContDiffAt ℝ 3 (chartScale F x₀ t) p) ∧
    TendstoUniformlyOn (chartScale F x₀) (fun p => F (x₀, p.2)) (𝓝[>] 0) K ∧
    ∀ k : ℕ, k ≤ 3 → TendstoUniformlyOn (fun t => iteratedFDeriv ℝ k (chartScale F x₀ t))
      (iteratedFDeriv ℝ k (fun p : P => F (x₀, p.2))) (𝓝[>] 0) K := by
  let B := fun u : ℝ × P => x₀ + u.1 • u.2.1
  have hB : Continuous B := continuous_const.add (continuous_fst.smul continuous_snd.fst)
  have he (p : P) : B (0, p) ∈ U := by simpa only [B, zero_smul, add_zero] using hx
  refine ⟨?_, ?_, ?_⟩
  · have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ K, B (t, p) ∈ U := by
      apply hK.eventually_forall_of_forall_eventually
      exact fun p _ => hB.continuousAt.eventually (hU.eventually_mem (he p))
    apply nhdsWithin_le_nhds
    exact hsmall.mono fun t ht p hp =>
      ⟨ht p hp, contDiffAt_chartScale (hF _ (ht p hp) _ (hn p hp))⟩
  · rw [← chartScale_zero]
    apply scale_uniform_limit hK
    intro p hp
    exact (hF _ (he p) _ (hn p hp)).continuousAt.comp
      (f := fun u : ℝ × P => (B u, u.2.2)) (hB.prodMk continuous_snd.snd).continuousAt
  · intro k hk
    rw [← chartScale_zero]
    exact scale_uniform_limit hK fun p hp =>
      continuousAt_iteratedFDeriv_chartScale (hF _ (he p) _ (hn p hp)) hk

private theorem scaled_pair_dist_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x₀ : E3) (p q : P) :
    dist (t, x₀ + t • p.1, p.2) (t, x₀ + t • q.1, q.2) ≤ dist p q := by
  rw [Prod.dist_eq, dist_self]
  refine max_le dist_nonneg ?_
  rw [Prod.dist_eq, Prod.dist_eq (x := p), dist_add_left, dist_smul₀, Real.norm_of_nonneg ht.1]
  exact max_le_max (mul_le_of_le_one_left dist_nonneg ht.2) le_rfl

/-- On a compact subchart, one modulus of continuity for the third derivative
works for every center and every scale between zero and one. The two rescaled
positions must lie in the compact set, and both normals have unit length. -/
theorem chartScale_third_uniform
    (hF : ∀ x ∈ U, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (x, z))
    {C : Set E3} (hC : IsCompact C) (hsub : C ⊆ U) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x₀ : E3, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q : P,
      x₀ + t • p.1 ∈ C → x₀ + t • q.1 ∈ C → ‖p.2‖ = 1 → ‖q.2‖ = 1 → dist p q < δ →
      dist (iteratedFDeriv ℝ 3 (chartScale F x₀ t) p)
        (iteratedFDeriv ℝ 3 (chartScale F x₀ t) q) < ε := by
  let S := Metric.sphere (0 : E3) 1
  have hreg (x : E3) (hx : x ∈ C) (z : E3) (hz : z ∈ S) : ContDiffAt ℝ 3 F (x, z) :=
    hF x (hsub hx) z (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne one_ne_zero))
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ C ×ˢ S) :=
    isCompact_Icc.prod (hC.prod (isCompact_sphere _ _))
  have hcont : ContinuousOn (scaledDerivative F 3) (Icc (0 : ℝ) 1 ×ˢ C ×ˢ S) :=
    fun u hu => (continuousAt_scaledDerivative (t := u.1) (hreg _ hu.2.1 _ hu.2.2)
      le_rfl).continuousWithinAt
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ, hδ, fun x₀ t ht p q hp hq hpn hqn hpq => ?_⟩
  have hps : p.2 ∈ S := mem_sphere_zero_iff_norm.mpr hpn
  have hqs : q.2 ∈ S := mem_sphere_zero_iff_norm.mpr hqn
  rw [iteratedFDeriv_chartScale (hreg _ hp _ hps) le_rfl,
    iteratedFDeriv_chartScale (hreg _ hq _ hqs) le_rfl]
  exact hclose (t, x₀ + t • p.1, p.2) ⟨ht, hp, hps⟩
    (t, x₀ + t • q.1, q.2) ⟨ht, hq, hqs⟩ ((scaled_pair_dist_le ht x₀ p q).trans_lt hpq)

end

end RemovableSingularityLean.LocalGeometry

end
