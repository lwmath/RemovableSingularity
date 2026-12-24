/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleSlice
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The derivative on an active radial segment

§7. Use tangent projections of the three weak
component gradients. Only this tangential part is charged to
the surface energy in the trace estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped Topology ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


variable {S U V K P : Set E3} {H d k G : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_curl_scale_acl (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    {Y : E3 → E3} {L : Fin 3 → E3 → E3}
    (hY : ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      ∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (Y y i))) :
    let D := fun x => √(∑ i, ‖svProj (gapBaseNormal S x x) (L i x)‖^2)
    ∀ p ∈ fluxContributing S P V d k, let l := k * cappedRadius S d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      let y := fun t => ‖Y (A p (t,θ)).1‖
      AbsolutelyContinuousOnInterval y l (T p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (T p θ) → |deriv y t| ≤ D (A p (t,θ)).1 := by
  intro D p hp' l
  let I := fluxParams S P d k p (A p)
  let X := fun q => (A p q).1
  let W := fun q => (A p q).2
  let Z := fun q => (WithLp.toLp 2 (fun i => ⟪L i (X q),W q⟫) : E3)
  obtain ⟨_,hm,hi,hx,_,⟨C,hC,hle⟩,hw,hend⟩ := band_curl_scale_polar hs hp ho hd hd' hk hK
    hsel hG hsmall hGauss hp'
  have hc : ContinuousOn W I := fun q hq => (hw q hq).2.2.continuousAt.continuousWithinAt
  have ha (i : Fin 3) : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      AbsolutelyContinuousOnInterval (fun r => Y (X (r,θ)) i) l (T p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (T p θ) →
        HasDerivAt (fun r => Y (X (r,θ)) i) (Z (t,θ) i) t := by
    obtain ⟨ψ,hψ,hψ',hg,ht,hy⟩ := hY i
    have h := band_curl_scale_slice (f := fun z => Y z i) hm hi hx hc
      (fun q hq => (hw q hq).1) hC hle hψ hψ' hg ht
    filter_upwards [h] with θ hθ ht'
    obtain ⟨h₁,h₂,h₃⟩ := hend θ ht'
    exact hθ l (T p θ) h₁ h₂ (fun t h => (h₃ t h).2) (fun t h => hy _ (h₃ t h).1)
  filter_upwards [ae_all_iff.mpr ha] with θ hθ hθ'
  obtain ⟨h₁,h₂,_⟩ := hend θ hθ'
  obtain ⟨hac,hder⟩ := band_moment_norm_slice (Y := fun t => Y (X (t,θ)))
    (Z := fun t => Z (t,θ)) h₁ fun i => hθ i hθ'
  refine ⟨hac,?_⟩
  filter_upwards [hder] with t ht ht'
  have h : (t,θ) ∈ I := by
    change t ∈ {r | (r,θ) ∈ I}
    rw [h₂]
    exact Ioo_subset_Ioc_self ht'
  refine (ht ht').trans ?_
  unfold D
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hproj : svProj (gapBaseNormal S (X (t,θ)) (X (t,θ))) (W (t,θ)) = W (t,θ) := by
    change W (t,θ) - ⟪_,W (t,θ)⟫ • _ = _
    rw [(hw _ h).2.1,zero_smul,sub_zero]
  have h' := norm_inner_le_norm (𝕜 := ℝ)
    (svProj (gapBaseNormal S (X (t,θ)) (X (t,θ))) (L i (X (t,θ)))) (W (t,θ))
  rw [tube_proj_inner,hproj,show ‖W (t,θ)‖ = 1 from (hw _ h).1,mul_one] at h'
  simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h' 2

end RemovableSingularityLean.Weights
