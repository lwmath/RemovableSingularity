/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentSurfaceJacobian
public import RemovableSingularityLean.Weights.BandMomentJacobianWeight
public import RemovableSingularityLean.Weights.BandMomentJacobianCost
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith

/-!
# The three weighted minors on an annulus

§7. The cyclic order is chosen for the convention
bandCurlPair n v w = ⟪-n × v,w⟫. The error retained in the
pointwise bound has integral exactly zero, even across the seams.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux MeasureTheory Topology
open scoped ContDiff ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_moment_jacobian_sum {S O P : Set E3} {N Y : E3 → E3}
    {L : Fin 3 → E3 → E3} {f : E3 → ℝ} {M d k α c : ℝ}
    (hs : embedded_surface S) (ho : IsOpen O) (hp : proper_in S O)
    (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hf : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (hl : ∀ i : Fin 3, LocallyLipschitzOn S (fun z => N z i))
    (hD : ∀ i : Fin 3, ∀ᵐ x ∂(μ).restrict S,
      f x ≠ 0 → fluxRadius S P d k x * ‖gapBaseGradient S (fun z => N z i) x‖ ≤ 4)
    (hY : ∀ x ∈ S, f x ≠ 0 → fluxRadius S P d k x * ‖Y x‖ ≤ M)
    (hL : ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (Y y i))) ∧
      Tendsto (fun n => eLpNorm (ψ n - fun y => Y y i) 2 ((μ).restrict S)) atTop (𝓝 0))
    (hα : 0 < α) (hc' : 0 ≤ c) :
    let s := fluxRadius S P d k
    let B := fun x => ∑ i : Fin 3, N x (i+2) * bandCurlPair (N x) (L i x) (L (i+1) x)
    let D := fun x => ∑ i : Fin 3, ‖svProj (N x) (L i x)‖^2
    ∃ R : E3 → ℝ, IntegrableOn R S μ ∧ (∫ x in S, R x ∂μ) = 0 ∧
      ∀ᵐ x ∂(μ).restrict S, c * (f x^2 * s x^2 * B x) ≤
        α * (f x^2 * (s x^2 * D x)) +
        3*(c^2 / (2*α)) * (256*(f x^2 * ‖Y x‖^2) + 4*(M^2*‖gapBaseGradient S f x‖^2)) + R x := by
  intro s B D
  let a := fun i : Fin 3 => (f*s)^2 * (fun z => N z (i+2))
  let T := fun (i : Fin 3) x => bandCurlPair (N x) (L i x)
    (Y x (i+1) • gapBaseGradient S (a i) x + a i x • L (i+1) x)
  have hw (i : Fin 3) := band_moment_jacobian_weight hs hf hk (hl (i+2))
    (fun x hx => by simpa only [Real.norm_eq_abs,(hn x hx).1] using PiLp.norm_apply_le (N x) (i+2))
    (hD (i+2))
  have ht (i : Fin 3) : IntegrableOn (T i) S μ ∧ (∫ x in S, T i x ∂μ) = 0 := by
    obtain ⟨g,hg,hg',hv,htv,_⟩ := hL i
    obtain ⟨ψ,hψ,_,hw',htw,hpt,htu⟩ := hL (i+1)
    exact band_moment_surface_jacobian hs ho hp hs' hm hc hn (hw i).2.1 (hw i).1 hg hψ hg'
      hv hw' htv htw hpt htu
  have hi : IntegrableOn (fun x => ∑ i, T i x) S μ :=
    integrable_finsetSum _ (fun i _ => (ht i).1)
  refine ⟨fun x => c * ∑ i, T i x,hi.const_mul c,?_,?_⟩
  · rw [integral_const_mul,integral_finsetSum _ (fun i _ => (ht i).1)]
    simp only [fun i => (ht i).2,Finset.sum_const_zero,mul_zero]
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),
    ae_all_iff.mpr (fun i => (hw i).2.2)] with x hx hd
  have h (i : Fin 3) := band_moment_jacobian_cost (a := a i x) (w := L (i+1) x)
    (v := L i x) hα hc' (hn x hx).1 (norm_nonneg _)
    (show |Y x (i+1)| ≤ ‖Y x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Y x) (i+1))
    (hY x hx) (hd i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have he (i : Fin 3) : a i x * bandCurlPair (N x) (L i x) (L (i+1) x) =
      f x^2 * s x^2 * (N x (i+2) * bandCurlPair (N x) (L i x) (L (i+1) x)) := by
    simp only [a,Pi.mul_apply,Pi.pow_apply,mul_pow,mul_assoc]
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,he,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  unfold B D T
  linarith only [hh]

end RemovableSingularityLean.Weights
