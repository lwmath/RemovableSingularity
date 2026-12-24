/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathRec
public import RemovableSingularityLean.Weights.BandDisplacement
public import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith

/-!
# Noncentral hits of an enlarged list in the range of the lift theorem
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_path_hit (hf : bandPathFrame S M δ i x p n s a)
    {j : ℝ} (hj : j ∈ s) (hne : j ≠ 0)
    (ht : |a j x| ≤ bandIntermediate (δ (i+1)*M)) :
    let b := a j ∘ p
    let m := n ∘ p
    let t := |b x| * ‖p x‖
    ContDiffAt ℝ 1 b x ∧ ContDiffAt ℝ 1 m x ∧
    (∀ᶠ z in 𝓝 x, bandPoint (p z) (m z) (b z) ∈ S) ∧
    (∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = m z ∨ gapBaseNormal S (p z) (p z) = -m z) ∧
    0 < t ∧ t ≤ 1 * bandIntermediate (δ (i+1)*M) * ‖x‖ ∧
    bandCutoff (δ (i+1)*M) / 20 ≤ relativeCurvatureRadius S x ∧
    ∃ e : E3, (e = m x ∨ e = -m x) ∧
      (e = gapBaseNormal S x x ∨ e = -gapBaseNormal S x x) ∧
      t • e = (b x * ‖p x‖) • m x ∧ x + t • e ∈ S := by
  intro b m t
  obtain ⟨hx,⟨hn,hz,ho,ha,hv⟩,_,hpx,hpc,hm,_,_⟩ := hf
  have hp : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hpc.continuousAt.tendsto,hm⟩
  have hh := hp.eventually hv
  have hit : ∀ᶠ z in 𝓝 x, bandPoint (p z) (m z) (b z) ∈ S :=
    hh.mono fun _ h => h.2.2.1 _ hj
  have hb : b x ≠ 0 := by
    simp only [b,Function.comp_apply,hpx]
    exact (ho.injOn.ne hj hz hne).trans_eq (hv.self_of_nhdsWithin hx.1.1).2.1
  have hr : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  refine ⟨(show ContDiffAt ℝ 1 (a j) (p x) by rw [hpx]; exact ha _ hj).comp x hpc,
    (show ContDiffAt ℝ 1 n (p x) by rwa [hpx]).comp x hpc, hit,hh.mono fun _ h => h.1,
    mul_pos (abs_pos.mpr hb) hr,?_,?_,?_⟩
  · simp only [t,b,Function.comp_apply,hpx,one_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  · have hc : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
    linarith only [hx.2.resolve_left (by omega),hc]
  obtain ⟨e,he,hvec⟩ : ∃ e : E3, (e = m x ∨ e = -m x) ∧ t • e = (b x * ‖p x‖) • m x := by
    rcases lt_or_gt_of_ne hb with hneg|hpos
    · exact ⟨-m x,Or.inr rfl,by rw [show t = |b x| * ‖p x‖ from rfl,abs_of_neg hneg,
        neg_mul,neg_smul,smul_neg,neg_neg]⟩
    exact ⟨m x,Or.inl rfl,by simp only [t,abs_of_pos hpos]⟩
  refine ⟨e,he,?_,hvec,?_⟩
  · have hsign : gapBaseNormal S (p x) (p x) = m x ∨ gapBaseNormal S (p x) (p x) = -m x :=
      hh.self_of_nhds.1
    rw [hpx] at hsign
    rcases hsign with h|h <;> rcases he with he|he <;> simp [h,he]
  rw [hvec]
  have h := hit.self_of_nhds
  unfold bandPoint at h
  rw [hpx] at h ⊢
  exact h


end RemovableSingularityLean.Weights
