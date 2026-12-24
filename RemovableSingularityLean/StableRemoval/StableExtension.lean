/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastSelected
public import RemovableSingularityLean.Weights.BandAlternative
import RemovableSingularityLean.Weights.BandWindow

/-!
# Extension under local stability

§1 and §7. The positive growth alternative fails on
the same scaled surface on which the initial moment is obtained. The
zero growth alternative returns the disk and extends stability on each
open set independently of the original neighborhood of stability.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry RemovalCriteria
open OneSidedCurvature Weights
open scoped ENNReal RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem stable_extension
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack) :
    ∀ {N : Type*} [EMetricSpace N] [SecondCountableTopology N]
      [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
      [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
      [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
      [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
      (G : (x : N) → TangentSpace I₃ x → ℝ), elliptic_integrand G →
      ∀ (U : Set N) (p : N) (S : Set N), IsOpen U → p ∈ U →
        embedded_surface S → proper_in S (U \ {p}) →
        stationary G S (U \ {p}) → p ∈ closure S →
        (∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ stable G S (W \ {p})) →
        embedded_surface (closure S ∩ U) ∧ stationary G (closure S ∩ U) U ∧
        (∃ (O : Set N) (r : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (n : E3) (u : Plane → ℝ),
          let e := chartAt E3 p
          let D := Metric.ball (0 : Plane) r
          IsOpen O ∧ p ∈ O ∧ O ⊆ U ∩ e.source ∧ 0 < r ∧
          ‖n‖ = 1 ∧ (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
          e '' ((closure S ∩ U) ∩ O) = (fun y => e p + i y + u y • n) '' D ∧
          (∀ y ∈ D, ContDiffAt ℝ 2 u y) ∧
          ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
            ∀ y ∈ D, ∀ z ∈ D,
              ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ) ∧
        ∀ V : Set N, IsOpen V → V ⊆ U → stable G S (V \ {p}) →
          stable G (closure S ∩ U) V := by
  intro N _ _ _ _ _ _ _ _ _ G hG U p S ho hΩ hs hp hstat ha hstable
  obtain ⟨l,hl,_,hcases⟩ :=
    band_alternative hN hW hdir hext hsch hG ho hΩ hs hp hstat ha hstable
  obtain ⟨W,hopen,hpW,hsub,hstab⟩ := hstable
  have he : chartAt E3 p ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hc := band_chart he (mem_chart_source E3 p) hopen hpW hsub hG hstat hstab
  obtain ⟨t,ht,hchart⟩ := (hcases.and hc).exists
  obtain ⟨hM,hpM,hstatM,_,_,hF,_,hα,h⟩ := ht
  rcases h with hz | ⟨hlo,hup,hstart,_⟩
  · exact hz.2
  obtain ⟨φ,hφ,hK,_,hstatφ,hstabφ⟩ := hchart hpM
  obtain ⟨k,hk,hk',hfin,hball⟩ := band_window hl (fun y hy => (hF y hy).1)
    (fun y hy => (hF y hy).2.1) (fun y hy n hn => ((hF y hy).2.2 n hn).1.1)
    (fun y hy n hn => ((hF y hy).2.2 n hn).2.2) hM hpM hstatM
  exact (radial_last_selected hN hW hφ hG hK hk hk' hfin hball
    hM hpM hstatφ hstabφ hstart (hlo.trans_le hup) hα).elim

end RemovableSingularityLean.StableRemoval
