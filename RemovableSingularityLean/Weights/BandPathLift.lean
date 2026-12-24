/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphAxis
public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed continuation of one hit on the common normal line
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

theorem band_path_coordinate {y m n : E3} {r : ℝ} (hy : 0 < ‖y‖) (hn : ‖n‖ = 1)
    (hm : m = n ∨ m = -n) (hr : 0 < r) :
    let a := r * ⟪n,m⟫ / ‖y‖
    bandPoint y n a = y + r • m ∧ |a| * ‖y‖ = r := by
  intro a
  unfold a bandPoint
  rw [div_mul_cancel₀ _ hy.ne',abs_div,abs_norm,div_mul_cancel₀ _ hy.ne']
  rcases hm with rfl|rfl <;> simp [hn,abs_of_pos hr]

theorem band_path_lift {C K ε b j : ℝ} {e : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hr : 0 < ‖x‖) (hb : 0 < b)
    (he : x + (|j| * ‖x‖) • e = bandPoint x (n x) j)
    (hf : tubeFixedHeight S x e b (|j| * ‖x‖) C K ε)
    {U : Set E3} (hxU : x ∈ U) (hn : ∀ y ∈ U,
      ContDiffAt ℝ 1 n y ∧
        ∀ᶠ z in 𝓝[S] y, gapBaseNormal S z z = n z ∨ gapBaseNormal S z z = -n z) :
    ∃ a : E3 → ℝ, a x = j ∧ ∀ y ∈ U, y ∈ S → 0 < ‖y‖ →
      intrinsicEDist S x y < ENNReal.ofReal (b / 2) →
      ContDiffAt ℝ 1 a y ∧ (∀ᶠ z in 𝓝[S] y, bandPoint z (n z) (a z) ∈ S) ∧
      |a y| * ‖y‖ ≤ C * (|j| * ‖x‖) := by
  obtain ⟨i,u,v,H,hunit,hi,hu,_,_,_,_,_,_,_,hg,hh,h₀,hcov,hl⟩ := hf
  let q := bandGraphCoord i x b
  let N := fun y => NormedSpace.normalize (e - i (gradient u (q y)))
  let a := fun y => (b * H (q y)) * ⟪n y,N y⟫ / ‖y‖
  have H' (y) (hyU : y ∈ U) (hy : y ∈ S) (hy' : 0 < ‖y‖)
      (hd : intrinsicEDist S x y < ENNReal.ofReal (b / 2)) :
      ContDiffAt ℝ 1 a y ∧ (∀ᶠ z in 𝓝[S] y, bandPoint z (n z) (a z) ∈ S) ∧
      bandPoint y (n y) (a y) = y + (b * H (q y)) • N y ∧
      |a y| * ‖y‖ ≤ C * (|j| * ‖x‖) := by
    obtain ⟨w,hw,hg'⟩ := hcov y hd
    obtain ⟨hq,hc,hN,haxis⟩ := band_graph_axis hs hb hunit hi hu hw hg'
    obtain ⟨hn',hsign⟩ := hn y hyU
    have hH : ContDiffAt ℝ 1 H (q y) := by rw [show q y = w from hq]; exact (hl w hw).1
    have hm : ∀ᶠ z in 𝓝[S] y, bandPoint z (n z) (a z) ∈ S ∧
        bandPoint z (n z) (a z) = z + (b * H (q z)) • N z ∧ |a z| * ‖z‖ = b * H (q z) := by
      filter_upwards [self_mem_nhdsWithin,haxis,hsign,
        mem_nhdsWithin_of_mem_nhds (continuousAt_id.norm.eventually (lt_mem_nhds hy'))]
        with z hz hax hsg hz'
      have hn₀ : ‖n z‖ = 1 := by
        have Hn := norm_gapBaseNormal hs hz
        rcases hsg with h|h <;> simpa only [h,norm_neg] using Hn
      have hN₀ : N z = n z ∨ N z = -n z := by
        rcases hax.2.2 with h|h <;> rcases hsg with h'|h' <;> simp [N,q,h,h']
      obtain ⟨_,hpos,_,_,_,_,_,_,hmem⟩ := hl _ hax.1
      obtain ⟨heq,habs⟩ := band_path_coordinate hz' hn₀ hN₀ (mul_pos hb hpos)
      refine ⟨?_,heq,habs⟩
      rw [show bandPoint z (n z) (a z) = z + (b * H (q z)) • N z from heq]
      dsimp only at hmem
      rw [hax.2.1] at hmem
      exact hmem
    refine ⟨((contDiffAt_const.mul (hH.comp y hc)).mul (hn'.inner ℝ hN)).div
      (contDiffAt_id.norm ℝ (norm_pos_iff.mp hy')) hy'.ne',hm.mono (fun _ h => h.1),
      (hm.self_of_nhdsWithin hy).2.1,?_⟩
    rw [(hm.self_of_nhdsWithin hy).2.2,show q y = w from hq]
    have h := mul_le_mul_of_nonneg_left (hl w hw).2.2.2.2.1 hb.le
    rw [hh,mul_left_comm,mul_div_cancel₀ _ hb.ne'] at h
    exact h
  have hd : intrinsicEDist S x x < ENNReal.ofReal (b / 2) := by
    rw [intrinsicEDist_self hx]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have heq := (H' x hxU hx hr hd).2.2.1
  have hq : q x = 0 := by simp [q,bandGraphCoord]
  have hnx : ‖n x‖ = 1 := by
    have h := norm_gapBaseNormal hs hx
    rcases (hn _ hxU).2.self_of_nhdsWithin hx with h'|h' <;> simpa only [h',norm_neg] using h
  refine ⟨a,?_,fun y hyU hy hy' h => ⟨(H' y hyU hy hy' h).1,(H' y hyU hy hy' h).2.1,(H' y hyU hy hy' h).2.2.2⟩⟩
  unfold N at heq
  rw [hq] at heq
  rw [hg] at h₀
  have h := heq.trans (h₀.trans he)
  exact mul_right_cancel₀ hr.ne' (smul_left_injective ℝ (norm_ne_zero_iff.mp
    (by rw [hnx]; norm_num)) (add_left_cancel h))


end RemovableSingularityLean.Weights
