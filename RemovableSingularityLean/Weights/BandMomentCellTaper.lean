/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellLabels
public import RemovableSingularityLean.Weights.BandMomentCellTimes
public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusCut
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact support inside the open polar cells

§7. The lower cutoff changes only where the logarithmic
correction is zero. The upper cutoff separates its support from
the terminal graph without choosing a side on the graph.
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

/-- The selected positive radial segments, including the angular seam once. -/
@[expose] def bandMomentCell (S P V : Set E3) (d k : ℝ) (T : E3 → ℝ → ℝ)
    (A : E3 → Q → E3 × E3) (x : E3) : Prop :=
  ∃ p ∈ fluxContributing S P V d k, ∃ θ ∈ Θ, ∃ t ∈ Ioo 0 (T p θ), (A p (t,θ)).1 = x

/-- Scalar factor on a ray of core radius l. -/
@[expose] noncomputable def bandMomentTaper (l : ℝ) (n : ℕ) (T t : ℝ) : ℝ :=
  fluxRadiusCut (2*t/l) * fluxRadiusCut ((((n:ℝ)+1)/l)*(T-t))

theorem band_moment_taper_range (l : ℝ) (n : ℕ) (T t : ℝ) :
    bandMomentTaper l n T t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (flux_radius_cut.2.1 _).1 (flux_radius_cut.2.1 _).1,
    (mul_le_of_le_one_left (flux_radius_cut.2.1 _).1 (flux_radius_cut.2.1 _).2).trans
      (flux_radius_cut.2.1 _).2⟩

private theorem band_moment_taper_strip (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) (n : ℕ) :
    let l := k * R S d p / 20
    ∃ B : Set E3, IsCompact B ∧
      (∀ x ∈ B, bandMomentCell S P V d k T A x) ∧
      ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ), bandMomentTaper l n (T p θ) t ≠ 0 →
        (A p (t,θ)).1 ∈ B := by
  intro l
  obtain ⟨hA,_,_,ht⟩ := flux_turn_continuous hs hp ho hd hk hsel hp'
  obtain ⟨⟨_,hL⟩,_,he,_⟩ := flux_turn_lipschitz hs hp ho hd hk hsel hp'
  obtain ⟨τ,hτ,he'⟩ := hL.extend_real
  let c := ((n:ℝ)+1)/l
  let J := (Icc (l/4) (2*d) ×ˢ I) ∩ {z : Q | 1/2 ≤ c*(τ z.2 - z.1)}
  have hJ : IsCompact J := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_const.mul
      ((hτ.continuous.comp continuous_snd).sub continuous_fst)))
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp'.1).1)) (by norm_num)
  have hc : 0 < c := by unfold c; positivity
  have hi (z) (hz : z ∈ J) : z.1 ∈ Ioo 0 (2*d) ∧ z.1 < fluxClosedStop (T p) z.2 := by
    have hu : z.1 < τ z.2 := by
      by_contra! h
      exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h))))
        ((by norm_num : (0:ℝ) < 1/2).trans_le hz.2)
    rw [← he' hz.1.2] at hu
    exact ⟨⟨(by positivity : 0 < l/4).trans_le hz.1.1.1,hu.trans (ht _ hz.1.2).1.2⟩,hu⟩
  let X := fun z => (A p z).1
  have hx : ContinuousOn X J := fun z hz =>
    (hA _ (hi z hz).1 z.2).2.fst.continuousAt.continuousWithinAt
  refine ⟨X '' J,hJ.image_of_continuousOn hx,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨θ,hθ,heq,heX⟩ := band_moment_cell_seam hs hp ho hd hk hsel hp' _ hz.1.2
    exact ⟨p,hp',θ,hθ,z.1,⟨(hi z hz).1.1,(hi z hz).2.trans_eq heq⟩,
      (congrArg Prod.fst (heX _ (hi z hz).1)).symm⟩
  intro θ hθ t ht₀ hn
  have hI := Ioc_subset_Icc_self hθ
  have h₀ : l/4 ≤ t := by
    by_contra! h
    exact left_ne_zero_of_mul hn (flux_radius_cut.2.2.1 _
      ((div_le_iff₀ hl).mpr (by linarith only [h])))
  have h₁ : 1/2 ≤ c * (T p θ-t) :=
    le_of_not_gt fun h => right_ne_zero_of_mul hn (flux_radius_cut.2.2.1 _ h.le)
  have h₂ : T p θ < 2*d := by rw [← he hθ]; exact (ht θ hI).1.2
  refine ⟨(t,θ),⟨⟨⟨h₀,(ht₀.2.trans h₂).le⟩,hI⟩,?_⟩,rfl⟩
  change 1/2 ≤ c*(τ θ-t)
  rw [← he' hI,he hθ]
  exact h₁

theorem band_moment_taper_data (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T) (n : ℕ) :
    ∃ u : E3 → ℝ, (∀ x, u x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ tsupport u, bandMomentCell S P V d k T A x) ∧
      ∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ),
        u (A p (t,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) t := by
  let Z := fluxContributing S P V d k
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  choose! B hB hb hi using fun p (h : p ∈ Z) => band_moment_taper_strip hs hp ho hd hk hsel h n
  let C := ⋃ p ∈ Z, B p
  have hC : IsCompact C := hZ.isCompact_biUnion hB
  have h (x) : ∃ v : ℝ, v ∈ Icc (0:ℝ) 1 ∧ (v ≠ 0 → x ∈ C) ∧
      ∀ p ∈ Z, ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ), (A p (t,θ)).1 = x →
        v = bandMomentTaper (k * R S d p / 20) n (T p θ) t := by
    by_cases h : bandMomentCell S P V d k T A x
    · obtain ⟨p,hp',θ,hθ,t,ht,rfl⟩ := h
      refine ⟨_,band_moment_taper_range _ n (T p θ) t,
        fun hn => mem_iUnion₂.mpr ⟨p,hp',hi p hp' θ hθ t ht hn⟩,?_⟩
      intro q hq φ hφ u hu he
      obtain ⟨rfl,rfl,rfl⟩ := band_moment_cell_labels hs hp ho hd hk hsel hq hp' hφ hθ hu ht he
      rfl
    exact ⟨0,left_mem_Icc.mpr zero_le_one,fun h => (h rfl).elim,
      fun p hp' θ hθ t ht he => (h ⟨p,hp',θ,hθ,t,ht,he⟩).elim⟩
  choose u hu hv he using h
  have hc : tsupport u ⊆ C := closure_minimal (fun x hx => hv x hx) hC.isClosed
  refine ⟨u,hu,?_,fun p hp' θ hθ t ht => he _ p hp' θ hθ t ht rfl⟩
  intro x hx
  obtain ⟨p,hp',h⟩ := mem_iUnion₂.mp (hc hx)
  exact hb p hp' x h

end RemovableSingularityLean.Weights
