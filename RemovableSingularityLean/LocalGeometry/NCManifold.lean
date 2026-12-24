/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCComparison
import RemovableSingularityLean.LocalGeometry.NCEuclidean
import RemovableSingularityLean.LocalGeometry.NCChartData
import RemovableSingularityLean.LocalGeometry.NCChartFlow
import RemovableSingularityLean.LocalGeometry.NCChartTangent
import RemovableSingularityLean.LocalGeometry.NCChartWindow
import RemovableSingularityLean.LocalGeometry.NCLocalize

/-!
# Normal dependence on a Riemannian surface

§2. Every point has a normalized chart in which the
cofactor argument applies. The chart preserves each measured energy
function. Patch the differences over finitely many windows covering
the supports, without a common chart or a global unit normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle RemovalCriteria
open scoped Bundle Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W U : Set N}
  {X Y : (x : N) → TangentSpace I₃ x} {a b : ℝ → ℝ}
variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N]

/-- The measured comparison on a general relatively compact window. -/
theorem nc_manifold
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S V)
    (hstat : stationary G S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V) : ncComparison G S W := by
  apply nc_localize hG hstat ho hk hw
  intro x hx
  obtain ⟨e,U,he,_,_,hb,hV,hU,hxU,hkU,hu,hc,hk',ho'⟩ := nc_chart_window ho hx
  refine ⟨U,hU,hxU,hkU,subset_closure.trans (hu.trans inter_subset_left),?_⟩
  have hUV := hV.trans (subset_closure.trans hw)
  obtain ⟨l,hl,hlb,hh,hg,hs',hp',hbV,hstat'⟩ :=
    nc_chart_data he hG hs hp hstat hb hUV
  intro X Y hX hY hxW hyW a b ha hb'
  have hu' := hu.trans inter_subset_right
  obtain ⟨P,hP,hpW,hPX,hPa⟩ := nc_chart_flow he hG hX hU hkU hu' hxW ha
  obtain ⟨Q,hQ,hqW,hQY,hQb⟩ := nc_chart_flow he hG hY hU hkU hu' hyW hb'
  obtain ⟨q,hq,ht⟩ := nc_euclidean hl hlb hh hg hs' hp' hbV hstat' ho' hk' hc
    hP hQ hpW hqW hPa hQb
  exact ⟨q,hq,fun h => ht (nc_chart_tangent he (subset_closure.trans hu') hPX hQY h)⟩

end RemovableSingularityLean.LocalGeometry
