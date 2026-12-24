/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellCore
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedArea
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Limit of the cellwise weak identities

§7. Only the two fixed volume errors need integrable
majorants. On the cores the interpolation either equals the
adjusted error or interpolates between equal errors.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

local notation "μ" => surfaceMeasure E3

private theorem band_moment_cell_dominated {u : ℕ → E3 → ℝ} {a b : E3 → ℝ}
    (hu : ∀ n x, u n x ∈ Icc (0:ℝ) 1) (hm : ∀ n, LocallyLipschitzOn S (u n))
    (hS : MeasurableSet S) (ha : IntegrableOn a S μ) (hb : IntegrableOn b S μ) :
    let c := fun n x => a x + u n x * (b x - a x)
    (∀ᵐ x ∂(μ).restrict S, a x = b x ∨ ∀ᶠ n in atTop, u n x = 1) →
      (∀ n, IntegrableOn (c n) S μ) ∧
      Tendsto (fun n => ∫ x in S, c n x ∂μ) atTop (𝓝 (∫ x in S, b x ∂μ)) := by
  intro c he
  have h₀ (n x) : ‖u n x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hu n x).1];exact (hu n x).2
  have hi (n) : IntegrableOn (c n) S μ :=
    ha.add ((hb.sub ha).bdd_mul ((hm n).continuousOn.aestronglyMeasurable hS)
      (ae_of_all _ (h₀ n)))
  refine ⟨hi,tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ + ‖b x-a x‖)
    (fun n => (hi n).1) (ha.norm.add (hb.sub ha).norm) ?_ ?_⟩
  · intro n
    filter_upwards with x
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₀ n x)
  filter_upwards [he] with x hx
  refine tendsto_const_nhds.congr' ?_
  rcases hx with h|h
  · exact Eventually.of_forall fun _ => by simp [c,h]
  filter_upwards [h] with n hn
  simp [c,hn]

theorem band_moment_cell_balance (hs : embedded_surface S)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {u : ℕ → E3 → ℝ}
    (hu : ∀ n x, u n x ∈ Icc (0:ℝ) 1) (hm : ∀ n, LocallyLipschitzOn S (u n))
    (he : ∀ n, ∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ),
      u n (A p (t,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) t)
    {f a b : E3 → ℝ} {g : ℕ → E3 → ℝ}
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (ha : IntegrableOn a S μ) (hb : IntegrableOn b S μ)
    (hg : ∀ n, IntegrableOn (g n) S μ ∧ (∫ x in S, g n x ∂μ) = 0)
    (hz : ∀ x ∈ S, f x = 0 → a x = b x ∧ ∀ n, g n x = a x)
    (hcore : ∀ x ∈ S, f x ≠ 0 → x ∉ fluxOmega S P d k →
      (a x = b x ∧ ∀ n, g n x = a x) ∨ (∀ n, u n x = 1 ∧ g n x = b x)) :
    let Z := fluxContributing S P V d k
    let J := fun p => fluxParams S P d k p (A p)
    let w := fun n x => svAreaFactor * (g n x - (a x + u n x * (b x - a x)))
    ∀ (v : Z → ℕ → Q → ℝ) (r : Z → ℝ),
    (∀ p : Z, (∀ n, IntegrableOn (v p n) (J p)) ∧
      Tendsto (fun n => ∫ q in J p, v p n q) atTop (𝓝 (r p))) →
    (∀ (p : Z) n, ∀ᵐ q ∂volume.restrict (J p),
      w n (A p q).1 * fluxPolarDensity (A p) q = v p n q) →
      (∫ x in S, b x ∂μ) = -(∑' p : Z, r p) := by
  intro Z J w v r hi hw
  let Ω := fluxOmega S P d k
  let c := fun n x => a x + u n x * (b x - a x)
  have hS := measurableSet_gap_surface hs
  have hΩ : Ω ⊆ S := fun _ h => h.1
  have hf : ∀ᵐ x ∂(μ).restrict S, a x = b x ∨ ∀ᶠ n in atTop, u n x = 1 := by
    have hh := (ae_restrict_iff' (measurableSet_fluxOmega hs hsel.1)).mp
      (band_moment_cell_exterior hs hd hk hsel he)
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hh] with x hx h
    by_cases hn : f x = 0
    · exact .inl (hz x hx hn).1
    by_cases h₁ : x ∈ Ω
    · exact .inr (h h₁ (hbuf x hx hn))
    exact (hcore x hx hn h₁).imp And.left (fun h => Eventually.of_forall fun n => (h n).1)
  obtain ⟨hc,hl⟩ := band_moment_cell_dominated hu hm hS ha hb hf
  have hzero (n x) (h : a x = b x ∧ ∀ n, g n x = a x) : w n x = 0 := by
    simp [w,h.2 n,h.1]
  have hsum (n) : (∫ x in S, c n x ∂μ) = -(∑' p : Z, ∫ q in J p, v p n q) := by
    have hz' (x) (hx : x ∈ S \ Ω) : w n x = 0 := by
      by_cases hn : f x = 0
      · exact hzero n x (hz x hx.1 hn)
      rcases hcore x hx.1 hn hx.2 with h|h
      · exact hzero n x h
      rw [show w n x = svAreaFactor * (g n x - (a x + u n x * (b x - a x))) from rfl,
        (h n).1,(h n).2,one_mul,← add_sub_assoc,add_sub_cancel_left,sub_self,mul_zero]
    have hm' : AEMeasurable (w n) ((μ).restrict Ω) :=
      (IntegrableOn.mono_set (show IntegrableOn (w n) S μ from
        ((hg n).1.sub (hc n)).const_mul svAreaFactor) hΩ).aemeasurable
    have he' := (flux_signed_area hsel (w := w n)
      (fun x hx hn => hbuf x hx fun h => hn (hzero n x (hz x hx h)))
      hm' (fun p => v p n) (fun p => (hi p).1 n) (fun p => hw p n)).2
    have he'' := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero («μ» := μ) hS hΩ hz').trans he'
    change (∫ x in S, svAreaFactor * (g n x - c n x) ∂μ) = _ at he''
    rw [integral_const_mul,integral_sub (hg n).1 (hc n),(hg n).2,zero_sub] at he''
    exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ svAreaFactor_pos.ne' he'')
  have hfin : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hfin.fintype
  have hlim := tendsto_finsetSum (f := fun (p : Z) (n : ℕ) => ∫ q in J p, v p n q)
    (a := r) Finset.univ (fun p _ => (hi p).2)
  rw [tsum_fintype]
  refine tendsto_nhds_unique hl (hlim.neg.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  have h := (hsum n).symm
  rw [tsum_fintype] at h
  exact h

end RemovableSingularityLean.Weights
