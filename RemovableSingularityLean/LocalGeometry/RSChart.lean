/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
public import RemovableSingularityLean.LocalGeometry.RSMixed
public import RemovableSingularityLean.LocalGeometry.RSModulus

/-!
# Rescaling a chart integrand and freezing its position

§2. Apply the Euclidean limits to the transformed
Riemannian integrand. The same compact family of centers has a
common interior scale for each compact test set. For the common
modulus, it is the two evaluated positions that must stay in the
compact subchart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P" => E3 × E3
local notation "X" => E3 × P

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
  (hG : elliptic_integrand G)

include he hs hG

/-- All mixed orders up to three, for any choice of the position slots. -/
theorem rs_chart_mixed {x₀ : E3} {t : ℝ} {p : P}
    (hy : x₀ + t • p.1 ∈ e.target) (hn : p.2 ≠ 0)
    {k : ℕ} (hk : k ≤ 3) (v : Fin k → P) (s : Finset (Fin k))
    (hx : ∀ i ∈ s, (v i).2 = 0) (hz : ∀ i ∉ s, (v i).1 = 0) :
    let F := chartIntegrand e G
    iteratedFDeriv ℝ k (chartScale F x₀ t) p v =
      t ^ s.card * iteratedFDeriv ℝ k F (x₀ + t • p.1,p.2) v :=
  iteratedFDeriv_chartScale_mixed (contDiffAt_chartIntegrand he hs hG hy hn) hk v s hx hz

/-- Uniform C³ convergence to the frozen chart integrand. No normal
bound is needed beyond compactness away from the zero section. -/
theorem rs_chart_c3 {C : Set E3} (hC : IsCompact C) (hsub : C ⊆ e.target)
    {K : Set P} (hK : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0) :
    let F := chartIntegrand e G
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ C, ∀ p ∈ K,
      x + t • p.1 ∈ e.target ∧ ContDiffAt ℝ 3 (chartScale F x t) p) ∧
    TendstoUniformlyOn (fun t (r : X) => chartScale F r.1 t r.2)
      (fun r => F (r.1,r.2.2)) (𝓝[>] 0) (C ×ˢ K) ∧
    ∀ k : ℕ, k ≤ 3 →
      TendstoUniformlyOn (fun t (r : X) => iteratedFDeriv ℝ k (chartScale F r.1 t) r.2)
        (fun r => iteratedFDeriv ℝ k (fun p : P => F (r.1,p.2)) r.2) (𝓝[>] 0) (C ×ˢ K) := by
  intro F
  have hF (x) (hx : x ∈ e.target) (z : E3) (hz : z ≠ 0) : ContDiffAt ℝ 3 F (x,z) :=
    contDiffAt_chartIntegrand he hs hG hx hz
  obtain ⟨h₀,hk⟩ := rs_local_c3 hF
  have h : C ×ˢ K ⊆ e.target ×ˢ {p : P | p.2 ≠ 0} :=
    fun r hr => ⟨hsub hr.1,hn r.2 hr.2⟩
  exact ⟨rs_eventually_c3 e.open_target hF hC hsub hK hn,
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hC.prod hK)).mp (h₀.mono h),
    fun k hl => (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (hC.prod hK)).mp ((hk k hl).mono h)⟩

/-- A single modulus works simultaneously for the third derivatives of
every translated and rescaled chart integrand on the indicated region. -/
theorem rs_chart_modulus {C : Set E3} (hC : IsCompact C) (hsub : C ⊆ e.target) :
    let F := chartIntegrand e G
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ x₀ : E3, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q : P,
        x₀ + t • p.1 ∈ C → x₀ + t • q.1 ∈ C → ‖p.2‖ = 1 → ‖q.2‖ = 1 →
        dist (iteratedFDeriv ℝ 3 (chartScale F x₀ t) p)
          (iteratedFDeriv ℝ 3 (chartScale F x₀ t) q) ≤ m (dist p q) :=
  rs_third_modulus (fun _ hx _ hz => contDiffAt_chartIntegrand he hs hG hx hz) hC hsub

end RemovableSingularityLean.LocalGeometry
