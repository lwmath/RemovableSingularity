/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeCover
public import RemovableSingularityLean.Weights.BandRareLater
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Retained cubes in the shell decomposition

§6. Keep every cube meeting the inner region. All its
surface points are in the plateau, including points on a face.
The remaining support is covered by the end and radius transitions.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real OneSidedCurvature LocalGeometry RemovalCriteria

variable {S : Set E3} {δ : ℕ → ℝ} {M p t : ℝ} {i j : ℕ} {u : Fin 3 → ℝ}

private theorem band_cube_indices {A : Set E3} (hp : 0 < p) (hA : A ⊆ initialBand M 0) :
    (bandCube p t u '' A).Finite := by
  let R (i : Fin 3) := Icc ⌊-(1/p)-u i⌋ ⌊1/p-u i⌋
  have hr : {f : Fin 3 → ℤ | ∀ i, f i ∈ R i}.Finite :=
    Set.Finite.pi' fun i => finite_Icc _ _
  refine ((finite_Icc ⌊M/2-t⌋ ⌊3*M/2-t⌋).prod hr).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hn,hl,hu⟩ := hA hx
  refine ⟨?_,?_⟩
  · change ⌊logRadius x - t⌋ ∈ Icc ⌊M/2-t⌋ ⌊3*M/2-t⌋
    exact ⟨Int.floor_mono (by linarith only [hl]),Int.floor_mono (by linarith only [hu])⟩
  intro l
  have h := (band_shell_radius t hn).1
  have hpos := hn.trans_le h
  have hb : |bandCubeCoord p t l x| ≤ 1/p := by
    rw [bandCubeCoord,abs_div,abs_of_pos (mul_pos hp hpos),div_le_div_iff₀ (by positivity) hp]
    have hh := PiLp.norm_apply_le x l
    rw [Real.norm_eq_abs] at hh
    rw [one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hh.trans h) hp.le
  change ⌊bandCubeCoord p t l x - u l⌋ ∈ Icc ⌊-(1/p)-u l⌋ ⌊1/p-u l⌋
  exact ⟨Int.floor_mono (by linarith only [abs_le.mp hb]),
    Int.floor_mono (by linarith only [abs_le.mp hb])⟩

theorem band_cube_retain (h : bandNeighbors S) (hd : ∀ l, 0 < δ l)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ 1/4) (hij : i < j) :
    ∀ᶠ M : ℝ in atTop, ∀ (t : ℝ) (u : Fin 3 → ℝ),
      let L := δ j*M
      let p := bandIntermediate (δ (i+1)*M)
      let Q := bandCube p t u
      let V := {x ∈ S ∩ countBand M j | bandCutoff L ≤ relativeCurvatureRadius S x}
      let R := {x ∈ V | |logRadius x - M| < M/4 ∧ 8*bandCutoff L < relativeCurvatureRadius S x}
      ∃ s : Finset (ℤ × (Fin 3 → ℤ)),
        (∀ l ∈ s, ∃ x ∈ R, Q x = l) ∧
        (∀ y ∈ S, Q y ∈ s → y ∈ countInterior S M δ j) ∧
        ∀ x ∈ V, Q x ∉ s → M/4 ≤ |logRadius x - M| ∨
          relativeCurvatureRadius S x ≤ 8*bandCutoff L := by
  classical
  obtain ⟨_,_,_,_,H⟩ := h
  filter_upwards [H _ (hd (i+1)) (2*exp 1) (1/4) (by norm_num),
    eventually_ge_atTop (400*(j:ℝ)+400),eventually_ge_atTop (0:ℝ)] with M hM hm hm'
  intro t u L p Q V R
  have hp : 0 < p := by unfold p;rw [band_intermediate];exact exp_pos _
  have hsub : R ⊆ initialBand M 0 := fun _ hx => count_band_subset _ _ hx.1.1.2
  have hf : (Q '' R).Finite := band_cube_indices hp hsub
  refine ⟨hf.toFinset,fun l hl => hf.mem_toFinset.mp hl,?_,?_⟩
  · intro y hy hl
    obtain ⟨x,hx,he⟩ := hf.mem_toFinset.mp hl
    have hn := hx.1.1.2.1
    have hcut := (band_rare_nesting hd hstep hm' hij hx.1.1 hx.1.2).2.1
    have ht : 0 < bandCutoff (δ (i+1)*M) := exp_pos _
    have hyx := band_cube_diameter hp hn he.symm
    obtain ⟨hr,hs⟩ := (hM x ⟨hx.1.1.1,hsub hx⟩).1 (by linarith only [hcut,ht]) y hy hyx
    have hxy : ⌊logRadius x - t⌋ = ⌊logRadius y - t⌋ := congrArg Prod.fst he
    have hu := Int.floor_eq_iff.mp hxy
    have h₀ := Int.floor_le (logRadius y - t)
    have h₁ := Int.lt_floor_add_one (logRadius y - t)
    have hr₀ := (le_div_iff₀ hn).mp (show (3:ℝ)/4 ≤ ‖y‖/‖x‖ by linarith only [abs_le.mp hr])
    have hr₁ := (div_le_iff₀ hn).mp (show ‖y‖/‖x‖ ≤ (5:ℝ)/4 by linarith only [abs_le.mp hr])
    have hny : 0 < ‖y‖ := by linarith only [hn,hr₀]
    have hcutoff : 0 < bandCutoff L := exp_pos _
    have hc := (lt_div_iff₀ hn).mp hx.2.2
    have hx₀ : 0 < cappedRadius S (‖x‖/100) x :=
      (by positivity : 0 < 8*bandCutoff L*‖x‖).trans hc
    have hs₀ := (le_div_iff₀ hx₀).mp (show (3:ℝ)/4 ≤
      cappedRadius S (‖y‖/100) y / cappedRadius S (‖x‖/100) x by linarith only [abs_le.mp hs])
    refine ⟨⟨hy,hny,?_,?_⟩,Or.inr ?_⟩
    · linarith only [hu.2,h₀,(abs_lt.mp hx.2.1).1,hm]
    · linarith only [hu.1,h₁,(abs_lt.mp hx.2.1).2,hm]
    exact (lt_div_iff₀ hny).mpr (by
      linarith only [hs₀,hc,mul_le_mul_of_nonneg_left hr₁ hcutoff.le,mul_pos hcutoff hn])
  intro x hx hn
  by_contra! hbad
  exact hn (hf.mem_toFinset.mpr ⟨x,⟨hx,hbad⟩,rfl⟩)

end RemovableSingularityLean.Weights
