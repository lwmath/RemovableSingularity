/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCancelLimit
public import RemovableSingularityLean.Weights.BandCurlProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Testing one field component in a rotated coordinate direction

§7. A fixed coordinate function in the first slot gives
the integration formula for the corresponding rotated direction.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature MeasureTheory Topology
open InnerProductSpace
open scoped ContDiff ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_moment_direction {S : Set E3} {N : E3 → E3}
    {L : E3 → E3} {a u : E3 → ℝ} {ψ : ℕ → E3 → ℝ}
    (hs : embedded_surface S) (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (v : E3) (ha : ContDiff ℝ 1 a) (hk : IsCompact (S ∩ tsupport a))
    (hψ : ∀ n, ContDiff ℝ 1 (ψ n)) (hl : MemLp L 2 ((μ).restrict S))
    (hd : Tendsto (fun n => eLpNorm (gradient (ψ n) - L) 2 ((μ).restrict S)) atTop (𝓝 0))
    (hp : ∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (u y)))
    (hv : Tendsto (fun n => eLpNorm (ψ n - u) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let T := fun x => bandCurlPair (N x) v (u x • gradient a x + a x • L x)
    IntegrableOn T S μ ∧ (∫ x in S, T x ∂μ) = 0 := by
  obtain ⟨hb,hk',hm',hL,hG,_⟩ := band_curl_product hs' hm ha hk hψ hl hd hp hv
  let g := toDual ℝ E3 v
  have he : gradient g = fun _ => v := by
    funext x
    rw [gradient,g.fderiv]
    exact (toDual ℝ E3).symm_apply_apply v
  have hi := band_curl_scale_bounded hs' hm (continuous_const (y := v)) 2
  refine band_moment_cancellation_limit (g := fun _ => g) (v := fun _ => v)
    hs hc hn (fun _ => g.contDiff) hb hk' (fun _ => by rw [he]; exact hi) hm' hi hL ?_ hG
  simp only [he,sub_self,eLpNorm_zero]
  exact tendsto_const_nhds

end RemovableSingularityLean.Weights
