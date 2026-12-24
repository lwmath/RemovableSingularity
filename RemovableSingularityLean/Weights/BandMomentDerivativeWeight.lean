/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentJacobianSum
public import RemovableSingularityLean.Weights.BandCurlNormalCost
public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusReal
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorption of the three signed minors

§7. Half of the coercivity pays for the cutoff. The other
half controls the field derivative alongside the flux derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux MeasureTheory Topology
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

private theorem band_moment_derivative_cost {ν K C Λ J M : ℝ} (hν : 0 < ν)
    (hC : 0 < C) (hΛ : 0 < Λ)
    {f s Y Z A b D D' B g W R : ℝ}
    (hw : g^2 ≤ W)
    (hy : f ≠ 0 → ν * Y^2 ≤ A) (hz : f ≠ 0 → Z^2 ≤ J^2*Y^2)
    (he : f ≠ 0 → s^2*D' ≤ C*(s^2*b+Y^2) +
      Λ*(4*ν^2*K*(s^2*B) - ν^3/2*(s^2*D))) :
    let c := 4*ν^2*K
    let α := ν^3/4
    let T := 3*(c^2 / (2*α))
    let U := (J^2+C+Λ*T*256) / ν
    c * (f^2 * s^2 * B) ≤ α * (f^2 * (s^2 * D)) +
      T * (256*(f^2 * Y^2) + 4*(M^2*g^2)) + R →
    f^2*(Z^2 + s^2*D') + Λ*α*(f^2*(s^2*D)) ≤
      C*(f^2*(s^2*b)) + U*(f^2*A) + Λ*T*4*M^2*W + Λ*R := by
  intro c α T U hj
  have ht : 0 ≤ T := by unfold T α; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  have h₀ : f^2 * (s^2*D') ≤ f^2 * (C*(s^2*b+Y^2) +
      Λ*(c*(s^2*B) - 2*α*(s^2*D))) := by
    by_cases h : f = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show 2*α = ν^3/2 by unfold α; ring]
    exact he h
  have h₁ : f^2*Z^2 ≤ J^2*(f^2*Y^2) := by
    rw [mul_left_comm (J^2)]
    by_cases h : f = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hz h) (sq_nonneg _)
  have h₂ : (J^2+C+Λ*T*256)*(f^2*Y^2) ≤ U*(f^2*A) := by
    rw [show J^2+C+Λ*T*256 = U*ν by unfold U; exact (div_mul_cancel₀ _ hν.ne').symm,
      mul_assoc U ν,mul_left_comm ν]
    by_cases h : f = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hy h) (sq_nonneg _)) hu
  have h₃ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ Λ*T*4*M^2)
  linarith only [h₀,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hj hΛ.le]

theorem band_moment_derivative_weight {ν K C Λ J M : ℝ} (hν : 0 < ν)
    (hK : 0 < K) (hC : 0 < C) (hΛ : 0 < Λ)
    {S O V W P : Set E3} {H d k : ℝ} {N Y Z : E3 → E3}
    {L L' : Fin 3 → E3 → E3} {f a b : E3 → ℝ}
    {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (ho : IsOpen O) (hp : proper_in S O)
    (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hsel : FluxTurnSelection S V W H d k P A T)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hf : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (hV : {x ∈ S | f x ≠ 0} ⊆ S ∩ V)
    (hY : ∀ x ∈ S, f x ≠ 0 → fluxRadius S P d k x * ‖Y x‖ ≤ M)
    (hy : ∀ x ∈ S, f x ≠ 0 → ν * ‖Y x‖^2 ≤ a x)
    (hz : ∀ x ∈ S, f x ≠ 0 → ‖Z x‖^2 ≤ J^2*‖Y x‖^2)
    (hL : ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (Y y i))) ∧
      Tendsto (fun n => eLpNorm (ψ n - fun y => Y y i) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let s := fluxRadius S P d k
    let B := fun x => ∑ i : Fin 3, N x (i+2) * bandCurlPair (N x) (L i x) (L (i+1) x)
    let D := fun x => ∑ i : Fin 3, ‖svProj (N x) (L i x)‖^2
    let D' := fun x => ∑ i : Fin 3, ‖svProj (N x) (L' i x)‖^2
    let c := 4*ν^2*K
    let α := ν^3/4
    let T₀ := 3*(c^2 / (2*α))
    let U := (J^2+C+Λ*T₀*256) / ν
    (∀ᵐ x ∂(μ).restrict {x ∈ S | f x ≠ 0},
      s x^2*D' x ≤ C*(s x^2*b x+‖Y x‖^2) +
        Λ*(c*(s x^2*B x) - ν^3/2*(s x^2*D x))) →
    ∃ R : E3 → ℝ, IntegrableOn R S μ ∧ (∫ x in S, R x ∂μ) = 0 ∧
      ∀ᵐ x ∂(μ).restrict S,
        f x^2*(‖Z x‖^2 + s x^2*D' x) + Λ*α*(f x^2*(s x^2*D x)) ≤
          C*(f x^2*(s x^2*b x)) + U*(f x^2*a x) +
            Λ*T₀*4*M^2*fluxOrdinaryEnergy S f x + Λ*R x := by
  intro s B D D' c α T₀ U he
  have hn' := band_curl_normal_cost hs hc hn hsel
  have hmS := measurableSet_gap_surface hs
  obtain ⟨R,hi,h₀,hj⟩ := band_moment_jacobian_sum hs ho hp hs' hm hc hn hf hk
    (fun i => (hn' i).1) (fun i => (ae_restrict_mem hmS).mono fun x hx hne =>
      (hn' i).2 x (hV ⟨hx,hne⟩)) hY hL (by unfold α; positivity : 0 < α)
      (by unfold c; positivity : 0 ≤ c)
  have hmD : MeasurableSet {x ∈ S | f x ≠ 0} := by
    obtain ⟨O',hO',ho'⟩ := continuousOn_iff'.mp hf.choose_spec.continuousOn
      ({0}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
    change MeasurableSet (S ∩ f ⁻¹' ({0}ᶜ : Set ℝ))
    rw [inter_comm,ho']
    exact hO'.measurableSet.inter hmS
  refine ⟨R,hi,h₀,?_⟩
  filter_upwards [ae_restrict_mem hmS,hj,ae_restrict_of_ae ((ae_restrict_iff' hmD).mp he)]
    with x hx hJ hE
  have hw : ‖gapBaseGradient S f x‖^2 ≤ fluxOrdinaryEnergy S f x :=
    le_add_of_nonneg_right (by positivity)
  exact band_moment_derivative_cost (K := K) (B := B x) (D := D x)
    (D' := D' x) (b := b x) (s := s x) (M := M) (R := R x) hν hC hΛ hw (hy x hx) (hz x hx)
    (fun h => hE ⟨hx,h⟩) hJ

end RemovableSingularityLean.Weights
