/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCancelLip
public import RemovableSingularityLean.Weights.BandCurlProduct

/-!
# Weighted Jacobian identity for two components of the extended field

§7. The coefficient is supported inside the annulus. Only the
component that multiplies its derivative needs value convergence.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature MeasureTheory Topology
open scoped ContDiff ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_moment_surface_jacobian {S O : Set E3} {N : E3 → E3}
    {v w : E3 → E3} {a u : E3 → ℝ} {g ψ : ℕ → E3 → ℝ}
    (hs : embedded_surface S) (ho : IsOpen O) (hp : proper_in S O)
    (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ L, LipschitzOnWith L a S) (hk : HasCompactSupport (S.domRestrict a))
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (hψ : ∀ n, ContDiff ℝ 1 (ψ n))
    (hg' : ∀ n, MemLp (gradient (g n)) 2 ((μ).restrict S))
    (hv : MemLp v 2 ((μ).restrict S)) (hw : MemLp w 2 ((μ).restrict S))
    (htv : Tendsto (fun n => eLpNorm (gradient (g n)-v) 2 ((μ).restrict S)) atTop (𝓝 0))
    (htw : Tendsto (fun n => eLpNorm (gradient (ψ n)-w) 2 ((μ).restrict S)) atTop (𝓝 0))
    (hpt : ∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (u y)))
    (htu : Tendsto (fun n => eLpNorm (ψ n - u) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let T := fun x => bandCurlPair (N x) (v x)
      (u x • gapBaseGradient S a x + a x • w x)
    IntegrableOn T S μ ∧ (∫ x in S, T x ∂μ) = 0 := by
  have hu : MemLp u 2 ((μ).restrict S) := by
    obtain ⟨n,hn'⟩ := (htu.eventually_lt_const ENNReal.zero_lt_top).exists
    have hi := band_curl_scale_bounded hs' hm (hψ n).continuous 2
    have hi' : MemLp (ψ n - u) 2 ((μ).restrict S) := hn'
    simpa only [sub_sub_cancel] using hi.sub hi'
  refine band_moment_cancel_lip hs ho hp hc hn hl hk hu hv hw ?_
  intro b hb hkb
  obtain ⟨hd,hk',hm',hL,hG,_⟩ := band_curl_product hs' hm hb hkb hψ hw htw hpt htu
  exact band_moment_cancellation_limit hs hc hn hg hd hk' hg' hm' hv hL htv hG

end RemovableSingularityLean.Weights
