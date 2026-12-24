/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandChart
public import RemovableSingularityLean.Weights.BandNeighbors
public import RemovableSingularityLean.RemovalCriteria.GrowthStableAlternative
public import RemovableSingularityLean.Weights.InitialMoment

/-!
# The positive growth branch on the original manifold

§1 and §6. Choose the rescaling before constructing
the weights. The chart used in the neighboring-sheet estimates has
exactly this rescaled surface. The zero-rate branch keeps the original
disk and the stability conclusion on every open set.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N}


open RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The initial density and inverse moment on a single sequence of scales. -/
@[expose] def bandStart (S : Set E3) (α : ℝ) : Prop :=
  ∃ η₀ C : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ 0 < C ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ ε ∈ Ioc (0:ℝ) 1, ∀ b : ℝ, ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        let W := initialWeight S α ε M
        let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀))
        0 < initialMass S α ε M ∧
        Real.exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ Real.exp (γ * M) ∧
        IntegrableOn W (S ∩ initialBand M 0) radialMeasure ∧
        (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 ∧
        (∀ x ∈ S, 0 < W x ∧
          ‖‖x‖ • gapBaseGradient S (fun y => Real.log (W y)) x -
            α • (‖x‖ • gapBaseGradient S (fun y => Real.log ‖y‖) x)‖ ≤ ε) ∧
        IntegrableOn g (S ∩ initialBand M b) radialMeasure ∧
        (∫ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ C ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, g x ∂radialMeasure) ≤ C * Real.exp (-ε * M / 5)

theorem band_alternative
    (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    (hG : elliptic_integrand G) (ho : IsOpen Ω) (hΩ : p ∈ Ω)
    (hs : embedded_surface S) (hp : proper_in S (Ω \ {p}))
    (hstat : stationary G S (Ω \ {p})) (ha : p ∈ closure S)
    (hstable : ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧ stable G S (W \ {p})) :
    let e := chartAt E3 p
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      let α := fun y : E3 => e p + t • y
      let M := (α ⁻¹' (e '' (S ∩ e.source))) ∩ B
      let F := fun y v => chartScale (chartIntegrand e G) (e p) t (y, v)
      embedded_surface M ∧ proper_in M P₀ ∧ stationary F M P₀ ∧ stable F M P₀ ∧
      (0 : E3) ∈ closure M ∧
      (∀ y ∈ K,
        (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
        (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
        ∀ n : E3, ‖n‖ = 1 →
          (l ≤ F y n ∧ F y n ≤ l⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n l⁻¹ ∧
          ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) ∧
      let a := growthArea M
      IsBoundedUnder (· ≤ ·) atTop (dyadicRate a) ∧
      limsup (dyadicRate a) atTop < 1 ∧
      ((limsup (dyadicRate a) atTop = 0 ∧
        embedded_surface (closure S ∩ Ω) ∧ stationary G (closure S ∩ Ω) Ω ∧
        (∃ (O : Set N) (s : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (n : E3) (u : Plane → ℝ),
          let D := ball (0 : Plane) s
          IsOpen O ∧ p ∈ O ∧ O ⊆ Ω ∩ e.source ∧ 0 < s ∧
          ‖n‖ = 1 ∧ (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
          e '' ((closure S ∩ Ω) ∩ O) = (fun y => e p + i y + u y • n) '' D ∧
          (∀ y ∈ D, ContDiffAt ℝ 2 u y) ∧
          ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
            ∀ y ∈ D, ∀ z ∈ D,
              ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ) ∧
        ∀ V : Set N, IsOpen V → V ⊆ Ω → stable G S (V \ {p}) →
          stable G (closure S ∩ Ω) V) ∨
        (0 < liminf (dyadicRate a) atTop ∧
          liminf (dyadicRate a) atTop ≤ limsup (dyadicRate a) atTop ∧
          bandStart M (limsup (dyadicRate a) atTop) ∧ bandNeighbors M)) := by
  intro e
  obtain ⟨r,l,hr,hl,hl',h⟩ :=
    growth_stable_alternative hdir hext hsch hG ho hΩ hs hp hstat ha hstable
  obtain ⟨V,hV,hpV,hsub,hstab⟩ := hstable
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hc := band_chart he (mem_chart_source E3 p) hV hpV hsub hG hstat hstab
  refine ⟨l,hl,hl',?_⟩
  filter_upwards [hc,self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds hr)] with t hchart ht ht'
  intro α M F
  obtain ⟨hM,hpM,hstatM,hstM,hcl,hF,hb,hα,hcases⟩ := h t ht ht'
  refine ⟨hM,hpM,hstatM,hstM,hcl,hF,hb,hα,?_⟩
  rcases hcases with hz | ⟨hlo,hup⟩
  · exact Or.inl hz
  have hf (y) (hy : y ∈ K) := (hF y hy).1
  have hh (y) (hy : y ∈ K) := (hF y hy).2.1
  have hlow (y) (hy : y ∈ K) n hn := ((hF y hy).2.2 n hn).1.1
  have hell (y) (hy : y ∈ K) n hn := ((hF y hy).2.2 n hn).2.2
  obtain ⟨η,C,hη,hη',hC,hinit⟩ := initial_moment (F := F) hl
    (fun y hy => hlow y (ball_subset_closedBall hy))
    (fun y hy => hh y (ball_subset_closedBall hy))
    (fun y hy => hf y (ball_subset_closedBall hy))
    (fun y hy => hell y (ball_subset_closedBall hy))
  refine Or.inr ⟨hlo,hup,⟨η,C,hη,hη',hC,
    hinit hM hpM hstatM hstM hb rfl (hlo.trans_le hup) hα⟩,?_⟩
  obtain ⟨φ,hφ,hK,_,hstatφ,hstabφ⟩ := hchart hpM
  obtain ⟨k,hk,hk',hfin,hball⟩ := band_window hl hf hh hlow hell hM hpM hstatM
  exact band_neighbors hN hW hφ hG hK hk hk' hfin hball hM hpM hstatφ hstabφ

end RemovableSingularityLean.Weights
