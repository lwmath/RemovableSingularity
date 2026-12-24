/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLineCompare
public import RemovableSingularityLean.Weights.BandPhi
public import RemovableSingularityLean.Weights.BandLineReflect
import RemovableSingularityLean.OrderedLine.ApplyLine
import Mathlib.Tactic.Linarith

/-!
# The perturbation estimate in the counting frame

§6. The normal on the upward list can have either sign
relative to the counting frame. Change the first field only at active
noncentral entries, and recover the physical count with its actual cap.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine MeasureTheory Real
open scoped ContDiff

private theorem band_line_orient {S : Set E3} {x n : E3} {L σ : ℝ}
    (hf : (bandAtoms S x n (bandLength L)).Finite) (hσ : σ^2 = 1)
    (k : ℝ → ℝ) (W : E3 → ℝ) (θ J : ℝ) (Y Z : ℝ → E3) :
    let T := bandLength L
    let g := scaledKernel k L J
    let s := bandSupport S x n T
    let r := s.image (fun z => σ*z)
    let w := bandMass W x n
    let m := fun z => w (σ*z)
    let V := fun z => Z (σ*z)
    (L + θ * log T + θ * ∫ u, ∫ t in Set.Ioc 0 T,
      (cumulative g (-log (intervalMass r m 0 u t * t ^ θ)) - 1) / t ∂volume ∂biasMeasure) =
        bandPhi S W k θ L J x n ∧
    interiorAverage r m g θ T V 0 = interiorAverage s w g θ T Z 0 ∧
    edgeAverage r m g θ T (fun _ _ z => Y (σ*z)) V 0 =
      edgeAverage s w g θ T (fun _ _ => Y) Z 0 := by
  intro T g s r w m V
  have he : σ = 1 ∨ σ = -1 := by
    exact (mul_eq_zero.mp (show (σ-1)*(σ+1) = 0 by linarith only [hσ])).imp
      sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases he with he | he
  · have hr : r = s := by simp [r,he]
    rw [hr]
    simp only [m,V,he,one_mul,and_true]
    rfl
  have hr : r = bandSupport S x (-n) T := by
    rw [band_support_neg hf]
    simp only [r,he,neg_one_mul]
    rfl
  have hm : m = bandMass W x (-n) := by
    funext z
    simp [m,w,he,bandMass,bandPoint,neg_mul]
  constructor
  · rw [hr,hm,← band_phi_neg hf W k θ J]
    rfl
  have h := band_line_reflect s w g θ T Y Z 0
  simpa only [r,m,V,he,neg_one_mul,neg_zero] using h

private theorem band_line_scale_H (s : Finset ℝ) (m g : ℝ → ℝ)
    (θ T : ℝ) (Z : ℝ → E3) (β x : ℝ) :
    interiorAverage s m g θ T (fun y => β • Z y) x =
      β • interiorAverage s m g θ T Z x := by
  rw [interiorAverage,interiorAverage,smul_comm β θ]
  apply congrArg (θ • ·)
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_comm β,Finset.smul_sum]

theorem band_line_physical {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {x n : E3} {W : E3 → ℝ} {I : Finset ℝ}
      {a b m : ℝ → ℝ} {i σ ε θ L J α β : ℝ},
      let T := bandLength L
      let s := bandSupport S x n T
      let w := bandMass W x n
      (bandAtoms S x n T).Finite → σ^2 = 1 →
      ∀ (hi : i ∈ I), StrictMonoOn a I → StrictMonoOn b I → b i = 0 →
      s.image (fun z => σ*z) = (I.image b).filter (fun y => |y| ≤ T) →
      ∀ (hm : ∀ z ∈ I.image a, 0 < m z),
      ε ∈ Set.Ioc (0:ℝ) (1/2) →
      (∀ j ∈ I, 0 < w (σ*b j) ∧ |log (w (σ*b j)) - log (m (a j))| ≤ ε) →
      (∀ j ∈ I, j ≠ i → |(b j-b i)-(a j-a i)| ≤ ε*|a j-a i|) →
      0 < α → 0 < β → ∀ (U R Y Z : ℝ → E3), (∀ j ∈ I, β*‖U j‖ ≤ 1) → (∀ j ∈ I, j ≠ i → α*‖R j‖ ≤ 1) →
      (∀ j ∈ I, |b j| ≤ T → β*‖U j-Z (σ*b j)‖ ≤ ε ∧ (j ≠ i → R j = Y (σ*b j))) →
      ∀ (hθ : 0 < θ), θ ≤ 1 → ∀ (hJ : 1 ≤ J),
      let g := scaledKernel k L J
      let F := logAverage hm (Finset.mem_image_of_mem a hi) hθ
        (WithTop.coe_pos.mpr (show 0 < T from exp_pos _)) (continuous_scaledKernel hk.continuous L J)
        (scaledKernel_support hs (zero_lt_one.trans_le hJ) L)
      let v := U ∘ Function.invFunOn a (I : Set ℝ)
      let y := R ∘ Function.invFunOn a (I : Set ℝ)
      |F - bandPhi S W k θ L J x n| ≤ C*ε ∧
      β*‖interiorAverage (I.image a) m g θ T v (a i) - interiorAverage s w g θ T Z 0‖ ≤ C*ε ∧
      (α*β)*|edgeAverage (I.image a) m g θ T (fun _ _ => y) v (a i) -
        edgeAverage s w g θ T (fun _ _ => Y) Z 0| ≤ C*ε := by
  obtain ⟨C,hC,H⟩ := band_line_compare hk hs hk₀ hone
  refine ⟨C,hC,?_⟩
  intro S x n W I a b m i σ ε θ L J α β T s w hf hσ hi ha hb h0 he hm hε hw hd hα hβ U R Y Z hu hr hmatch hθ hθ' hJ g F v y
  let r := s.image (fun z => σ*z)
  let p := fun z => w (σ*z)
  let V := fun z => Z (σ*z)
  let B := R ∘ Function.invFunOn b (I : Set ℝ)
  have ht : 0 < T := exp_pos _
  have hn (z) (hz : z ∈ I.image b) : 0 < p z := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact (hw j hj).1
  have hp (z) (hz : z ∈ r) : 0 < p z := by
    rw [show r = _ from he] at hz
    exact hn z (Finset.mem_filter.mp hz).1
  have hz : (0:ℝ) ∈ r := by
    rw [show r = _ from he,Finset.mem_filter,abs_zero]
    exact ⟨Finset.mem_image.mpr ⟨i,hi,h0⟩,ht.le⟩
  have hb' : edgeAverage r p g θ T (fun _ _ => B) V 0 =
      edgeAverage r p g θ T (fun _ _ z => Y (σ*z)) V 0 := by
    unfold edgeAverage
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => Finset.sum_congr rfl fun z h => ?_)
    obtain ⟨hz',hne,_⟩ := Finset.mem_filter.mp h
    rw [show r = _ from he] at hz'
    obtain ⟨hz'',hT⟩ := Finset.mem_filter.mp hz'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz''
    have eq : B (b j) = Y (σ*b j) :=
      (congrArg R (hb.injOn.leftInvOn_invFunOn hj)).trans
        ((hmatch j hj hT).2 (fun e => hne (e ▸ h0)))
    simp only [eq]
  obtain ⟨h₁,h₂,h₃⟩ := H hi ha hb h0 he hm hn hp hz hε (fun j hj => (hw j hj).2)
    hd (fun j => β • U j) (fun j => α • R j) (fun z => β • V z)
    (fun j hj => by rw [norm_smul,Real.norm_of_nonneg hβ.le]; exact hu j hj)
    (fun j hj h => by rw [norm_smul,Real.norm_of_nonneg hα.le]; exact hr j hj h)
    (fun j hj h => by rw [← smul_sub,norm_smul,Real.norm_of_nonneg hβ.le]; exact (hmatch j hj h).1)
    hθ hθ' hJ ht L
  obtain ⟨hc,hi',he'⟩ := band_line_orient hf hσ k W θ J Y Z
  have hj := zero_lt_one.trans_le hJ
  have hc' := (logAverage_eq_integral_cumulative hp hz hθ ht
    (continuous_scaledKernel hk.continuous L J) (scaledKernel_support hs hj L)
    ((integral_scaledKernel hj k L).trans hone)).trans hc
  rw [← hc',← hi',← he',← hb']
  change ‖interiorAverage (I.image a) m g θ T (fun z => β • v z) (a i) -
    interiorAverage r p g θ T (fun z => β • V z) 0‖ ≤ _ at h₂
  rw [band_line_scale_H,band_line_scale_H,← smul_sub,norm_smul,Real.norm_of_nonneg hβ.le] at h₂
  have he₁ := edgeAverage_smul (s := I.image a) (m := m) (k := g) (θ := θ)
    (T := T) (fun _ _ => y) v α β (a i)
  have he₂ := edgeAverage_smul (s := r) (m := p) (k := g) (θ := θ)
    (T := T) (fun _ _ => B) V α β 0
  change |edgeAverage (I.image a) m g θ T (fun _ _ z => α • y z) (fun z => β • v z) (a i) -
    edgeAverage r p g θ T (fun _ _ z => α • B z) (fun z => β • V z) 0| ≤ _ at h₃
  rw [he₁,he₂,← mul_sub,abs_mul,abs_of_pos (mul_pos hα hβ)] at h₃
  exact ⟨h₁,h₂,h₃⟩

end RemovableSingularityLean.Weights
