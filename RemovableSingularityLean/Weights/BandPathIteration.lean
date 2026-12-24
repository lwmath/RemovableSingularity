/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathFrames
public import RemovableSingularityLean.Weights.BandPathPropagate
public import RemovableSingularityLean.Weights.BandPathCentered
public import RemovableSingularityLean.Weights.BandIterateRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform Hölder estimate on the actual successive domains
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B₀" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B₀ \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_path_iteration (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {κ : ℝ → ℝ} (hc : ContDiff ℝ 1 κ) (hsup : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1)
    {α c J B : ℝ} (ε : ℝ) (ha : 0 < α) (ha' : α ≤ 1) (hJ : 1 ≤ J) (hB : 0 ≤ B)
    (hc' : c ∈ Ico (0:ℝ) 1) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1/4) (L : ℕ) :
    ∀ i ≤ L, ∃ η H : ℝ, 0 < η ∧ 0 < H ∧ ∀ᶠ M : ℝ in atTop,
      let W := bandIterate S α ε M δ κ J c
      let Φ := fun l => countPhi S (W l) κ (bandExponent α c l) (δ (l+1)*M) J
      0 < initialMass S α ε M →
      (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) →
      (∀ l < i, ∀ z ∈ countDomain S M δ l,
        relativeCurvatureRadius S z * ‖bandZ S (W l) (bandExponent α c l) z‖ ≤ B) →
      ∀ θ : ℝ, |θ| ≤ 1 → bandPathModulus S (countDomain S M δ i) (bandZ S (W i) θ) γ η H := by
  obtain ⟨R,hR⟩ := band_path_propagate hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hc hsup hn hone hγ
  have h := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have hf := band_path_frames hs hp h
    (hball.mono fun _ hm x hx => (hm x hx).trans inter_subset_left) hd hstep L
  have hreg := band_iterate_regular E3 hs hp h hd hstep L hc.continuous hsup hn hone
    (zero_lt_one.trans_le hJ)
  intro i hi
  induction i with
  | zero =>
    refine ⟨1/2,6*|α|+10*|ε|+6,by norm_num,by positivity,Eventually.of_forall ?_⟩
    intro M W Φ hmass _ _ θ hθ
    exact band_path_centered hs hp hγ.2.le le_rfl hθ (band_initial_modulus hs hp hmass hγ.2.le δ)
  | succ i ih =>
    have hi' : i < L := hi
    have hj := Finset.mem_range.mpr hi'
    obtain ⟨η,H,hη,_,hprev⟩ := ih hi'.le
    let r : ℝ := min (1/524288) (η/4)
    refine ⟨r,|R c B H|+6,by unfold r; positivity,by positivity,?_⟩
    filter_upwards [hR hd L,hf,hreg,hprev] with M hm hframe hw hold
    intro W Φ hmass hz hZ θ hθ
    have hz' := fun l (hl : l < i) => hz l (Nat.lt_succ_of_lt hl)
    obtain ⟨hpos,hregular,_⟩ := hw α ε c ha hc'.2 hmass i hi' hz'
    have h₀ := hold hmass hz' (fun l hl => hZ l (Nat.lt_succ_of_lt hl)) 0 (by norm_num)
    have hα : 0 < bandExponent α c i := mul_pos ha (pow_pos (sub_pos.mpr hc'.2) _)
    have hα' : bandExponent α c i ≤ 1 := (mul_le_of_le_one_right ha.le
      (pow_le_one₀ (sub_pos.mpr hc'.2).le (sub_le_self 1 hc'.1))).trans ha'
    apply band_path_centered hs hp hγ.2.le (show r ≤ 1/2 from (min_le_left _ _).trans (by norm_num)) hθ
    intro X hX hD ℓ hℓ hu hv
    obtain ⟨s,a,n,p,hp',ha₀⟩ := hframe i hj hX hD hℓ (hu.trans (min_le_left _ _)) hv
    exact (hm i hj hpos hregular hα hα' hJ hc'.1 hc'.2.le (hz i (Nat.lt_succ_self _))
      hp' ha₀ hD hℓ hu hv hB (hZ i (Nat.lt_succ_self _)) h₀).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))


end RemovableSingularityLean.Weights
