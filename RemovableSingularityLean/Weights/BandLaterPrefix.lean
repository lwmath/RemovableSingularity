/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterOscillation
public import RemovableSingularityLean.Weights.BandLaterDensity
public import RemovableSingularityLean.Weights.BandRareLater
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weight multiplier from the later counts

§6. Intersect the finitely many thresholds before
choosing the initial weight and the grid. The last required moment
is the one preceding the output weight.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature Real
open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_later_prefix (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hi : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {F : Set E3} (hF : IsCompact F) (hsub : F ⊆ φ.target)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖/20) ⊆ P₀ ∩ F)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    {k : ℝ → ℝ} (hk : Continuous k) (hsup : Function.support k ⊆ Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {α c ϑ B K J ξ : ℝ} (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hj : 0 < J) (hξ : 0 < ξ) {i j : ℕ} (hij : i < j)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12))
    (hθ : ∀ l < j, bandExponent α c l ∈ Icc (ϑ/2) 1) :
    ∀ᶠ M : ℝ in atTop, ∀ ε : ℝ,
      let U := bandIterate S α ε M δ k J c
      let Φ := fun l => countPhi S (U l) k (bandExponent α c l) (δ (l+1)*M) J
      let Z := fun l => countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c
      let T := fun z => ∑ l ∈ Finset.Ico (i+1) j, Φ l z
      let V := {x ∈ S ∩ countBand M j | bandCutoff (δ j*M) ≤ relativeCurvatureRadius S x}
      let p := bandIntermediate (δ (i+1)*M)
      (∀ l ∈ Finset.Ico (i+1) j,
        (∀ x ∈ countDomain S M δ l, 0 < U l x) ∧
        bandRegular E3 S (countDomain S M δ l) (U l) ∧
        (∀ x ∈ countDomain S M δ l,
          relativeCurvatureRadius S x * ‖bandZ S (U l) (bandExponent α c l) x‖ ≤ B) ∧
        (∫⁻ z in countInterior S M δ l, ENNReal.ofReal
          (U l z * relativeCurvatureRadius S z ^ (-2 : ℝ)) ∂radialMeasure) ≤ ENNReal.ofReal K) →
      ∀ t u, ∀ y ∈ V, ∀ x ∈ V, bandCube p t u x = bandCube p t u y →
        |c*(T y - T x)| ≤ ξ ∧
        ∀ v : ℝ, let m := U i x * exp (c*v) * ((∏ l ∈ Finset.Ico i j, Z l) * exp (c*T y))
        0 ≤ U j x →
        (|v - Φ i x| ≤ ξ → U j x * exp (-(2*ξ)) ≤ m ∧ m ≤ U j x * exp (2*ξ)) ∧
        (∀ C : ℝ, -C ≤ Φ i x → v ≤ δ (i+1)*M →
          m ≤ U j x * exp (c*(δ (i+1)*M)) * exp (c*C + ξ)) := by
  let I := Finset.Ico (i+1) j
  have hstep' (l) (hl : 1 ≤ l) := (hstep l hl).trans (min_le_left _ _)
  have hanti : Antitone (fun l => δ (l+1)) := antitone_nat_of_succ_le fun l => by
    have H := (div_le_iff₀ (hd (l+1))).mp (hstep' (l+1) (by omega))
    linarith only [H,hd (l+1)]
  have hsep (l) (hl : l ∈ I) :
      δ (l+1)/δ (i+1) ≤ min (1/4) ((1/1000+1/20)*ϑ/12) :=
    (div_le_div_of_nonneg_right (hanti (Finset.mem_Ico.mp hl).1) (hd _).le).trans
      (hstep (i+1) (by omega))
  let η := ξ/(I.card+1:ℝ)
  have hη : 0 < η := by unfold η; positivity
  have H := (Finset.eventually_all I).mpr fun l hl =>
    band_later_oscillation he hi hG hF hsub hball hs hp hstat hstable h hd hstep'
      hk hsup hnn hone (hd (i+1)) hϑ hϑ' hB hK hj hη l (hsep l hl)
  filter_upwards [H,eventually_ge_atTop (0:ℝ)] with M hM hM'
  intro ε U Φ Z T V p hU t u y hy x hx heq
  have H' (l) (hl : l ∈ I) : |Φ l y - Φ l x| ≤ η := by
    have hlj := (Finset.mem_Ico.mp hl).2
    have hx' := band_rare_nesting hd hstep' hM' hlj hx.1 hx.2
    have hy' := band_rare_nesting hd hstep' hM' hlj hy.1 hy.2
    obtain ⟨hw,hreg,hZ,hm⟩ := hU l hl
    exact hM l hl (U l) _ (hθ l hlj).1 (hθ l hlj).2 hw hreg hZ hm t u
      x ⟨hx'.1,hx'.2.1⟩ y ⟨hy'.1,hy'.2.1⟩ heq.symm
  have hmul {z : ℝ} (hz : |z| ≤ ξ) : |c*z| ≤ ξ := by
    rw [abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hz
  have hsum : |c*(T y - T x)| ≤ ξ := by
    apply hmul
    unfold T
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum H').trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    change (I.card:ℝ)*η ≤ ξ
    have hη' : (I.card+1:ℝ)*η = ξ := mul_div_cancel₀ _ (by positivity)
    linarith only [hη',hη]
  refine ⟨hsum,?_⟩
  intro v m hpos
  have hme : m = U j x * exp (c*(v-Φ i x) + c*(T y - T x)) :=
    band_later_density hij x y v
  rw [hme]
  constructor
  · intro hv
    have hd' := abs_le.mp (hmul hv)
    have ht := abs_le.mp hsum
    exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hd',ht])) hpos,
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hd',ht])) hpos⟩
  intro C hC hv
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hv hc.1,mul_le_mul_of_nonneg_left hC hc.1,
      (abs_le.mp hsum).2])) hpos

end RemovableSingularityLean.Weights
