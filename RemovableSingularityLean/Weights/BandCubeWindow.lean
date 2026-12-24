/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeMatch
public import RemovableSingularityLean.Weights.BandLinePullback
import Mathlib.Tactic.Abel

/-!
# The closed normal window on a vertical fiber

§6. Use exactly the retained labels in the
area formula. The common change of length unit is included in the error.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OneSidedCurvature LocalGeometry RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem band_cube_window {S : Set E3} {c e : E3} {j : Plane →ₗᵢ[ℝ] E3}
    {a L p t : ℝ} {u : Fin 3 → ℝ} {v : ℝ → Plane → ℝ}
    (ha : 0 < a) (hv : bandCommonList S c e a L j v)
    (hcover : ∀ z ∈ S, bandCube p t u z = bandCube p t u c →
      ∃ s ∈ bandAtoms S c e L, |s| ≤ L/8 ∧
        ∃ y ∈ ball (0:Plane) (1/4), c + a • (j y + v s y • e) = z)
    {r : ℝ} {y w : Plane} {b q σ : ℝ} {τ : ℝ → ℝ}
    {M : ℝ} {δ : ℕ → ℝ} {l : ℕ} {P n : E3 → E3} {s : Finset ℝ} {h : ℝ → E3 → ℝ}
    (hc : 0 < ‖c‖) (hp : 0 < p) (hsmall : 2*exp 1*p ≤ 1/2)
    (hy : y ∈ ball 0 (1/4)) (hr : r ∈ bandAtoms S c e L)
    (ht : τ r = 0) (hmono : StrictMonoOn τ (bandAtoms S c e L))
    (hq : q ≤ 1/2) (hgap : ∀ i ∈ bandAtoms S c e L, ∀ k ∈ bandAtoms S c e L, i < k →
      |(τ k-τ i)-(v k y-v i y)| ≤ q*(v k y-v i y)) :
    let x := c + a • (j y + v r y • e)
    let N := j w + b • e
    let T := bandLength (δ (l+1)*M)
    let I := hv.2.2.1.toFinset.filter (fun i =>
      bandCube p t u (c + a • (j y + v i y • e)) = bandCube p t u c)
    let z := fun i => a*v i y/‖c‖
    let d := fun i => a*τ i/‖x‖
    0 < ‖x‖ → ‖N‖ = 1 → σ^2 = 1 → N = σ • n x →
    bandFrame S M δ l x P n s h →
    (∀ z, ‖x-z‖ ≤ 2*T*‖x‖ → bandCube p t u z = bandCube p t u c) →
    (∀ i ∈ bandAtoms S c e L, x + (a*τ i) • N ∈ S ∧
      ∀ k : ℝ, y + k • w ∈ ball 0 1 → v r y + k*b = v i (y + k • w) → k = τ i) →
    r ∈ I ∧ StrictMonoOn z I ∧ StrictMonoOn d I ∧ d r = 0 ∧
    s.image (fun v => σ*v) = (I.image d).filter (fun v => |v| ≤ T) ∧
    ∀ i ∈ I, i ≠ r →
      |(d i-d r)-(z i-z r)| ≤ (2*q + 4*exp 1*p)*|z i-z r| := by
  intro x N T I z d hx hn hσ hN hf hint hh
  have hs : |σ| = 1 := by rw [← sqrt_sq_eq_abs,hσ,sqrt_one]
  have hT : 0 < T := by unfold T bandLength; positivity
  have hxc : bandCube p t u x = bandCube p t u c :=
    hint x (by rw [sub_self,norm_zero]; positivity)
  have hi (i) (h : i ∈ I) : i ∈ bandAtoms S c e L :=
    hv.2.2.1.mem_toFinset.mp (Finset.mem_filter.mp h).1
  have ho : StrictMonoOn (fun i => v i y) (bandAtoms S c e L) :=
    hv.2.2.2.2.2.2.2 _ (ball_subset_ball (by norm_num) hy)
  refine ⟨Finset.mem_filter.mpr ⟨hv.2.2.1.mem_toFinset.mpr hr,hxc⟩,
    fun _ hi' _ hj h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (ho (hi _ hi') (hi _ hj) h) ha) hc,
    fun _ hi' _ hj h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (hmono (hi _ hi') (hi _ hj) h) ha) hx,by simp [d,ht],?_,?_⟩
  · have H := band_cube_match ha hv hcover hy hr ht hmono hq hgap hx hn hσ hN hf hint hh
    have H' := band_line_normal_label (a := a) (τ := τ) hf hx hs hN
      (fun i hi => (hh i hi).1) id d (fun _ _ => rfl)
    ext v'
    constructor
    · intro hv'
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨i,⟨hi',he⟩,_⟩ := H k hk
      have hk' := (hf.2.2.2.2.2.2.2.2.1 k).mp hk
      rw [hf.1] at hk'
      change k ∈ bandAtoms S x (n x) T at hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,
        Finset.mem_filter.mpr ⟨hv.2.2.1.mem_toFinset.mpr hi'.1,hi'.2⟩,?_⟩,?_⟩
      · rw [he,← mul_assoc,← sq,hσ,one_mul]
      · rw [abs_mul,hs,one_mul]
        exact hk'.1
    · intro hv'
      obtain ⟨h,hT'⟩ := Finset.mem_filter.mp hv'
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨σ*d i,H' i ⟨i,hi i hi',rfl⟩ hT',by
        rw [← mul_assoc,← sq,hσ,one_mul]⟩
  have H (i) (hi' : i ∈ bandAtoms S c e L) (k) (hk : k ∈ bandAtoms S c e L) (hik : i < k) :
      |(d k-d i)-(z k-z i)| ≤ (2*q + 4*exp 1*p)*|z k-z i| := by
    have hd : 0 < v k y-v i y := sub_pos.mpr (ho hi' hk hik)
    unfold d z
    rw [← sub_div,← mul_sub,← sub_div,← mul_sub]
    exact band_tilt_scale hc hp hsmall hxc (by rw [abs_of_pos hd]; exact hgap i hi' k hk hik)
  intro i hi' hne
  rcases hne.lt_or_gt with hir|hri
  · rw [show d i-d r-(z i-z r) = -(d r-d i-(z r-z i)) by abel,
      abs_neg,abs_sub_comm (z i)]
    exact H i (hi i hi') r hr hir
  exact H r hr i (hi i hi') hri

end RemovableSingularityLean.Weights
