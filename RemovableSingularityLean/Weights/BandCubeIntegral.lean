/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeArea
public import RemovableSingularityLean.Weights.BandLineTransfer
import Mathlib.Tactic.Ring

/-!
# From complete line sums to the two inequalities on a cube

§6. Sum over the vertical coordinates, undoing the
change of labels exactly once. Only the products on the surface
need to be integrable. The frozen weights and the choices of
fields on individual fibers need no joint measurability.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0:Plane) (1/4)
local notation "μ" => surfaceMeasure E3

theorem band_cube_integral {S : Set E3} {c e : E3} {a L p t : ℝ} {u : Fin 3 → ℝ}
    {j : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ}
    (hs : embedded_surface S) (ha : 0 < a) (hc : 0 < ‖c‖)
    (h : bandCommonList S c e a L j v)
    (hcover : ∀ z ∈ S, bandCube p t u z = bandCube p t u c →
      ∃ s ∈ bandAtoms S c e L, |s| ≤ L/8 ∧
        ∃ y ∈ B, c + a • (j y + v s y • e) = z)
    (w X O M r E : E3 → ℝ) (α β : ℝ) :
    let Q := bandCube p t u
    let V := S ∩ {z | Q z = Q c}
    let Y := fun i y => c + a • (j y + v i y • e)
    let I := fun y => h.2.2.1.toFinset.filter (fun i => Q (Y i y) = Q c)
    let z := fun y i => a*v i y/‖c‖
    let F := fun y => Function.invFunOn (z y) (I y : Set ℝ)
    let P := fun y b => Y (F y b) y
    let m := fun y b => joArea (Y (F y b)) y * w (P y b)
    let W := fun (f : E3 → ℝ) x => w x * f x
    let A := fun f => ∫ x in V, W f x ∂μ
    IntegrableOn (W X) V μ → IntegrableOn (W O) V μ → IntegrableOn (W M) V μ →
    IntegrableOn (W r) V μ → IntegrableOn (W E) V μ →
    (∀ y ∈ B,
      let s := (I y).image (z y)
      let H := fun (f : E3 → ℝ) => ∑ b ∈ s, m y b * f (P y b)
      H O ≤ α * (H X + H E) + H E ∧
      H M ≤ β * (4 * H r + H E) + H E) →
    A O ≤ α * (A X + A E) + A E ∧
    A M ≤ β * (4 * A r + A E) + A E := by
  intro Q V Y I z F P m W A hX hO hM hr hE hl
  let G := fun (f : E3 → ℝ) y => ∑ i ∈ I y, joArea (Y i) y * W f (Y i y)
  have area (f) (hf : IntegrableOn (W f) V μ) :
      IntegrableOn (G f) B ∧ A f = svAreaFactor * ∫ y in B, G f y :=
    band_cube_area hs ha h hcover (W f) hf
  have cmp (y) (hy : y ∈ B) :
      G O y ≤ α * (G X y + G E y) + G E y ∧
      G M y ≤ β * (4 * G r y + G E y) + G E y := by
    have mem (i) (hi : i ∈ I y) : i ∈ bandAtoms S c e L :=
      h.2.2.1.mem_toFinset.mp (Finset.mem_filter.mp hi).1
    have ho : StrictMonoOn (fun i => v i y) (bandAtoms S c e L) :=
      h.2.2.2.2.2.2.2 _ (ball_subset_ball (by norm_num) hy)
    have hz : StrictMonoOn (z y) (I y) := fun i hi k hk hik =>
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (ho (mem i hi) (mem k hk) hik) ha) hc
    have eq (f : E3 → ℝ) :
        (∑ b ∈ (I y).image (z y), m y b * f (P y b)) = G f y := by
      rw [Finset.sum_image hz.injOn]
      refine Finset.sum_congr rfl fun i hi => ?_
      have he : F y (z y i) = i := hz.injOn.leftInvOn_invFunOn hi
      simp only [m,P,he,W,mul_assoc]
    simpa only [eq] using hl y hy
  obtain ⟨hx,hx'⟩ := area X hX
  obtain ⟨ho,ho'⟩ := area O hO
  obtain ⟨hm,hm'⟩ := area M hM
  obtain ⟨hr₁,hr'⟩ := area r hr
  obtain ⟨he,he'⟩ := area E hE
  have h₁ := setIntegral_mono_on ho (((hx.add he).const_mul α).add he)
    measurableSet_ball (fun y hy => (cmp y hy).1)
  have h₂ := setIntegral_mono_on hm ((((hr₁.const_mul 4).add he).const_mul β).add he)
    measurableSet_ball (fun y hy => (cmp y hy).2)
  rw [integral_add' ((hx.add he).const_mul α) he,integral_const_mul,integral_add' hx he] at h₁
  rw [integral_add' (((hr₁.const_mul 4).add he).const_mul β) he,integral_const_mul,
    integral_add' (hr₁.const_mul 4) he,integral_const_mul] at h₂
  rw [ho',hx',he',hm',hr']
  constructor
  · exact (mul_le_mul_of_nonneg_left h₁ svAreaFactor_pos.le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h₂ svAreaFactor_pos.le).trans_eq (by ring)

end RemovableSingularityLean.Weights
