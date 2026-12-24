/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.LevelLeaves
import RemovableSingularityLean.FiniteGenus.LevelDirection
import RemovableSingularityLean.FiniteGenus.LevelZero
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Direction and regularity of the implicit disk label

§3. The direction variable moves in an ambient neighborhood
of the sphere. The reference height uses the normalized direction.
All estimates use the same family, with the label centered at zero.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

local notation "B" => ball (0 : E3) (1 / 4)
local notation "D" => Set.ofPred (fun d : E3 => 1 / 2 < ‖d‖)
local notation "I" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "J" => Ioo (-(1 / 2 : ℝ)) (1 / 2)
local notation "P" => (E3 × E3) × ℝ

variable {W : P → ℝ} {η : ℝ}

private theorem mixed_direction_bound {x d : E3}
    (hc : ContDiffAt ℝ 1 (diskSpatial W) ((x,d),0))
    (h : ‖fderiv ℝ (diskSpatial W) ((x,d),0)‖ < η) :
    DifferentiableAt ℝ (fun b => fderiv ℝ (fun y => W ((y,b),0)) x) d ∧
    ‖fderiv ℝ (fun b => fderiv ℝ (fun y => W ((y,b),0)) x) d‖ ≤ η := by
  have hi := ((hasFDerivAt_const x d).prodMk (hasFDerivAt_id (𝕜 := ℝ) d)).prodMk
    (hasFDerivAt_const (0 : ℝ) d)
  have he := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp d
    (f := fun b => ((x,b),0)) hi
  refine ⟨he.differentiableAt, ?_⟩
  erw [he.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) h.le
  simp only [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_le_iff]
  exact ⟨⟨zero_le_one, ContinuousLinearMap.norm_id_le⟩, zero_le_one⟩

private theorem gradient_disk_bounds {q : P}
    (hc : ContDiffAt ℝ 1 (diskSpatial W) q) (h : ‖diskSpatial W q‖ < η)
    (h' : ‖fderiv ℝ (diskSpatial W) q‖ < η) :
    let G := fun z : P => gradient (fun y => W ((y,z.1.2),z.2)) z.1.1
    DifferentiableAt ℝ G q ∧ ‖G q‖ < η ∧ ‖fderiv ℝ G q‖ < η := by
  let L := (toDual ℝ E3).symm
  have hL := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨hL.differentiableAt, (L.norm_map _).trans_lt h, ?_⟩
  erw [hL.fderiv]
  refine lt_of_le_of_lt ?_ h'
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_of_le_one_left (norm_nonneg _) L.toLinearIsometry.norm_toContinuousLinearMap_le

/-- A common small bound on the spatial differential and its joint
derivative suffices for both direction tests. -/
theorem disk_labels {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, η ≤ ε → η ≤ 1 / 8 → ∀ W : P → ℝ,
      (∀ d ∈ D, W ((0,d),0) = 0) →
      (∀ p ∈ B ×ˢ D, ∀ s ∈ I, let q := (p,s)
        ContDiffAt ℝ 1 W q ∧ ‖fderiv ℝ W q‖ ≤ 2 ∧
        fderiv ℝ W q (0,1) ∈ Icc (1 / 2) (5 / 4) ∧ |W q - s| < 1 / 4 ∧
        ContDiffAt ℝ 1 (diskSpatial W) q ∧ ‖diskSpatial W q‖ < η ∧
        ‖fderiv ℝ (diskSpatial W) q‖ < η) →
      let u := graphHeight W (fun p : E3 × E3 => ⟪normalize p.2, p.1⟫) (-(1/2)) (1/2)
      ∀ d : E3, ‖d‖ = 1 → u (0,d) = 0 ∧ ∀ x ∈ B,
        u (x,d) ∈ J ∧ diskLeaf W d (u (x,d)) x = 0 ∧
        ContDiffAt ℝ 1 u (x,d) ∧ gradient (fun y => u (y,d)) x ≠ 0 ∧
        ContDiffAt ℝ 1 (sphereDiskNormal u) (x,d) ∧
        directionError (sphereDiskNormal u ∘ Prod.mk x) d < ζ ∧
        (u (x,d) = 0 → ∃ w, ⟪d,w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧
          ‖x‖ / 2 ≤ ‖fderiv ℝ (fun b => u (x,b)) d w‖) := by
  obtain ⟨ε, hε, hdir⟩ := level_direction_bound hζ
  refine ⟨ε, hε, ?_⟩
  intro η hη hsmall W h0 hW u
  have hD : IsOpen D := isOpen_lt continuous_const continuous_norm
  have he (d) (hd : d ∈ D) : ContDiffAt ℝ 1 (normalize : E3 → E3) d ∧
      ‖normalize d‖ = 1 := by
    have hn := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hd
    exact ⟨((contDiffAt_norm ℝ (norm_pos_iff.mp hn)).inv hn.ne').smul contDiffAt_id,
      norm_normalize (norm_pos_iff.mp hn)⟩
  obtain ⟨hu₀, hu⟩ := graphHeight_on_ball (W := W) hD he h0 (by
    intro p hp t ht
    obtain ⟨hc, _, ha, hb, _⟩ := hW p hp t ht
    exact ⟨hc, lt_of_lt_of_le (by norm_num) ha.1, hb⟩)
  have hopen : IsOpen (B ×ˢ D) := isOpen_ball.prod hD
  have heq (p : E3 × E3) (hp : p ∈ B ×ˢ D) :
      ∀ᶠ y in 𝓝 p, W (y, u y) = ⟪normalize y.2, y.1⟫ :=
    Filter.mem_of_superset (hopen.mem_nhds hp) fun y hy => (hu y hy).2.1
  have hn (p : E3 × E3) (hp : p ∈ B ×ˢ D) :
      sphereDiskNormal u p = normalize (normalize p.2 -
        gradient (fun y => W ((y,p.2),u p)) p.1) ∧
      ‖sphereDiskNormal u p‖ = 1 ∧ ContDiffAt ℝ 1 (sphereDiskNormal u) p := by
    obtain ⟨_, _, _, _, hg, hb, _⟩ := hW p hp _ (Ioo_subset_Icc_self (hu p hp).1)
    have h := normalized_gradient_regular (u := u) (W := W) (p := p) (e := NormedSpace.normalize)
      (he _ hp.2).1 (he _ hp.2).2 (hu p hp).2.2.2.1 (by
        filter_upwards [hopen.mem_nhds hp] with y hy
        obtain ⟨hc, _, ha, _⟩ := hW y hy _ (Ioo_subset_Icc_self (hu y hy).1)
        exact ⟨hc.differentiableAt one_ne_zero, lt_of_lt_of_le (by norm_num) ha.1,
          (hu y hy).2.1⟩) hg (hb.trans_le (hsmall.trans (by norm_num)))
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  intro d hd
  have hdD : d ∈ D := show 1 / 2 < ‖d‖ by rw [hd]; norm_num
  refine ⟨hu₀ d hdD, ?_⟩
  intro x hx
  have hp : (x,d) ∈ B ×ˢ D := ⟨hx, hdD⟩
  obtain ⟨ht, hw, _, hc, _⟩ := hu (x,d) hp
  obtain ⟨hWc, hWb, hWp, _, hg, hg₁, hg₂⟩ := hW _ hp _ (Ioo_subset_Icc_self ht)
  obtain ⟨_, hunit, hreg⟩ := hn _ hp
  refine ⟨ht, ?_, hc, ?_, hreg, ?_, ?_⟩
  · exact sub_eq_zero.mpr ((congrArg (fun z => ⟪z,x⟫)
      (normalize_eq_self_of_norm_eq_one hd).symm).trans hw.symm)
  · intro h
    simp [sphereDiskNormal, h] at hunit
  · obtain ⟨h₁, h₂, h₃⟩ := gradient_disk_bounds hg hg₁ hg₂
    exact hdir W u x d (mem_ball_zero_iff.mp hx) hd (hc.differentiableAt one_ne_zero)
      (hWc.differentiableAt one_ne_zero) hWb hWp.1 (heq _ hp) h₁ (h₂.trans_le hη)
      (h₃.trans_le hη) (Filter.mem_of_superset (hopen.mem_nhds hp) fun y hy => (hn _ hy).1)
  · intro hz
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hdD)
    have hzI : (0 : ℝ) ∈ I := by constructor <;> norm_num
    obtain ⟨h₁, _, h₂, _⟩ := hW _ hp _ hzI
    refine zero_leaf_direction hd (convex_ball _ _) (mem_ball_self (by norm_num)) hx
      (convex_ball d r) (ball_mem_nhds _ hr) (fun b hb => h0 b (hsub hb)) ?_ ?_
      (h₁.differentiableAt one_ne_zero) ⟨lt_of_lt_of_le (by norm_num) h₂.1, h₂.2⟩
      (hc.differentiableAt one_ne_zero) hz (heq _ hp)
    · intro y hy b hb
      obtain ⟨h₁, _, _, _, _, h₂, _⟩ := hW (y,b) ⟨hy,hsub hb⟩ _ hzI
      exact ⟨(h₁.differentiableAt one_ne_zero).comp y (f := fun z => ((z,b),0))
        ((differentiableAt_id.prodMk (differentiableAt_const b)).prodMk
          (differentiableAt_const 0)), h₂.le.trans hsmall⟩
    · intro y hy b hb
      obtain ⟨_, _, _, _, h₁, _, h₂⟩ := hW (y,b) ⟨hy,hsub hb⟩ _ hzI
      exact mixed_direction_bound h₁ (h₂.trans_le hsmall)

end RemovableSingularityLean.FiniteGenus
