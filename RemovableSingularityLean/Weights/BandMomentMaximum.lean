/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlJoint
public import RemovableSingularityLean.Weights.BandMomentZCount
public import RemovableSingularityLean.Weights.BandMomentZSquare
public import RemovableSingularityLean.Weights.BandSwitchTensor
import RemovableSingularityLean.OrderedLine.PerturbEdgePath
import RemovableSingularityLean.OrderedLine.PerturbScaling
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# One maximal height energy for the norm recurrence

The seven fields are chosen simultaneously for each preceding step.
The maximizing index therefore retains the weak equations for exactly
the height field used in the recurrence. The finite sum is evaluated in
the scaled annuli and compared with each physical integral on the core.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux
open scoped RealInnerProductSpace InnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "μ" => surfaceMeasure E3

theorem band_moment_maximum {S : Set E3} {F : E3 → E3 → ℝ} {M J B₂ K A₀ η c ζ ρ : ℝ}
    {k ψ : ℝ → ℝ} {δ θ r : ℕ → ℝ} {j : ℕ} {U : ℕ → E3 → ℝ}
    {H Y₀ : ℕ → E3 → E3} {mixed curl square mass B₀ : ℕ → E3 → ℝ}
    {N : Finset ℕ} {R : ℕ → ℝ} {O : ℕ → Set E3} {χ w s : ℕ → E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hd : ∀ i, 0 < δ i) (hδ : ∀ i : ℕ, 1 ≤ i → δ (i+1)/δ i ≤ 1/4) (hM : 0 ≤ M)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J)
    (hθ : ∀ i < j+1, 0 < θ i) (hB₂ : 0 ≤ B₂) (hK : 0 ≤ K) (hψ : ∀ v, 0 ≤ ψ v)
    (hU : ∀ i ≤ j+1, ∀ x ∈ countDomain S M δ i, 0 < U i x)
    (hfr : ∀ i ∈ Finset.range (j+1), ∀ x ∈ countDomain S M δ (i+1),
      ∃ p n s a, bandFrame S M δ i x p n s a)
    (hfield : ∀ i ∈ Finset.range (j+1), ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a → ∀ y ∈ s,
        y ≠ 0 → relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ B₂)
    (hH : ∀ i ≤ j, Measurable (H i)) (hm : ∀ i ≤ j, Measurable (mixed i))
    (hq : ∀ i ≤ j, Measurable (square i))
    (hR : ∀ n ∈ N, 0 < R n) (hO : ∀ n ∈ N, MeasurableSet (O n)) :
    let V := countCore S M δ (j+1)
    let D := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    let Z := fun i => bandZ S (U i) (θ i)
    let a := fun n (x : E3) => (R n)⁻¹ • x
    let u := fun n x => (O n).indicator (χ n) (a n x)
    let f := fun n y => χ n y * √(w n y * ψ (s n y))
    let g := fun i n (y : E3) => (R n/‖R n • y‖)^2 * square i (R n • y)
    let X := fun i n x => u n x^2 * U (j+1) x * ψ (s n (a n x)) * square i x
    let A := fun i n y => f n y^2 * g i n y
    let b := fun i => ∑ n ∈ N, ∫ y in O n, A i n y ∂μ
    (∀ x ∈ V, ∀ v, 0 ≤ P x v v ∧ P x v v ≤ K*‖v‖^2) →
    (∀ n ∈ N, ∀ y ∈ O n, R n • y ∉ V → χ n y = 0) →
    (∀ n ∈ N, ∀ x ∈ V, u n x ≠ 0 → w n (a n x) = U (j+1) x) →
    (∀ x ∈ V, ∀ n ∈ N, u n x ≠ 0 → 0 < s n (a n x) ∧ s n (a n x) ≤ A₀*(‖x‖/R n)*D x) →
    (∀ n ∈ N, AEStronglyMeasurable (f n) ((μ).restrict (O n))) →
    (∀ n ∈ N, IntegrableOn (fun y => (f n y/s n y)^2) (O n) μ) →
    (∀ i ≤ j,
      let T := bandLength (δ (i+1)*M)
      let g := scaledKernel k (δ (i+1)*M) J
      ∀ x ∈ countDomain S M δ (i+1), ∀ p n s a, bandFrame S M δ i x p n s a →
      let ν := gapBaseNormal S x x
      let w := bandMass (U i) x (n x)
      let V := fun y => bandZ S (U i) (θ i) (bandPoint x (n x) y)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let P := joP F (x,ν)
      let Q := fun y => (toDual ℝ E3).symm (P (Y y))
      let b := fun y => a y x
      let m := fun y => bandMass (U i) (p x) (n x) (b y)
      let Z := fun y => bandZ S (U i) (θ i) (bandHit p n a y x)
      let av := fun D : ℝ → ℝ => ∫ u, bandA g (θ i) s 0 b m T D u ∂biasMeasure
      H i x = svProj ν (interiorAverage s w g (θ i) T V 0) ∧
      Y₀ i x = vectorDropAverage s w g (θ i) T Y 0 ∧
      mixed i x = edgeAverage s w g (θ i) T (fun _ _ => Q) V 0 ∧
      curl i x = |edgeAverage s w g (θ i) T (fun _ _ y => -tubeCross ν (Y y)) V 0| ∧
      H i x = (∫ u, bandH g (θ i) s b m T (fun y => svProj ν (Z y)) u ∂biasMeasure) ∧
      Y₀ i x = (∫ u, bandA g (θ i) s 0 b m T Y u ∂biasMeasure) ∧
      mixed i x = edgeAverage s m g (θ i) T (fun _ _ => Q) Z 0 ∧
      curl i x = |edgeAverage s m g (θ i) T (fun _ _ y => -tubeCross ν (Y y)) Z 0| ∧
      square i x = av (fun y => P (Y y) (Y y)) ∧ mass i x = av (fun _ => 1) ∧
      B₀ i x = ∑ j ∈ switchPairs s 0 T, bandSwitchFactor P Y j * switchRectangle s m g (θ i) j) →
    (∀ i < j+1, ∀ (H Y₀ : E3 → E3) (mixed square : E3 → ℝ),
      let I := countDomain S M δ (i+1)
      let T := bandLength (δ (i+1)*M)
      let g := scaledKernel k (δ (i+1)*M) J
      Measurable H → Measurable mixed →
      (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
        let w := bandMass (U i) x (n x)
        let V := fun y => Z i (bandPoint x (n x) y)
        let Y := fun y => bandRaise x (bandHeightForm p a x y)
        let Q := fun y => (toDual ℝ E3).symm (P x (Y y))
        let b := fun y => a y x
        let m := fun y => bandMass (U i) (p x) (n x) (b y)
        let Z' := fun y => svProj (ν x) (Z i (bandHit p n a y x))
        H x = svProj (ν x) (interiorAverage s w g (θ i) T V 0) ∧
        mixed x = edgeAverage s w g (θ i) T (fun _ _ => Q) V 0 ∧
        H x = (∫ u, bandH g (θ i) s b m T Z' u ∂biasMeasure) ∧
        Y₀ x = (∫ u, bandA g (θ i) s 0 b m T Y u ∂biasMeasure) ∧
        square x = (∫ u, bandA g (θ i) s 0 b m T (fun y => P x (Y y) (Y y)) u ∂biasMeasure)) →
      let G₀ := fun n x => u n x^2 * U (j+1) x * ψ (s n (a n x)) * square x
      ∀ {Q : ℝ}, 0 ≤ Q → (∀ n ∈ N, IntegrableOn (G₀ n) V radialMeasure) →
      (∑ n ∈ N, ∫ x in V, G₀ n x ∂radialMeasure) ≤ Q →
        r (i+1) ≤ (1+c*ζ)*r i + c*θ i * (exp (A₀*η) * √Q) + c*ρ) →
    ∃ i ≤ j, let B := b i
      0 ≤ B ∧ (∀ l ≤ j, b l ≤ B) ∧
      (∀ n ∈ N,
        (∀ y ∈ O n, f n y ≠ 0 → 0 ≤ g i n y ∧ s n y^2 * g i n y ≤ A₀^2*(K*B₂^2)) ∧
        IntegrableOn (A i n) (O n) μ ∧ IntegrableOn (X i n) V radialMeasure ∧
        (∫ x in V, X i n x ∂radialMeasure) = ∫ y in O n, A i n y ∂μ) ∧
      (∑ n ∈ N, ∫ x in V, X i n x ∂radialMeasure) = B ∧
      (∀ l < j+1, r (l+1) ≤ (1+c*ζ)*r l + c*θ l * (exp (A₀*η) * √B) + c*ρ) := by
  intro V D ν P Z a u f g X A b hP hz hw hscale hf hi hval hstep
  have hV := count_core_measurable hs hp M δ (j+1)
  have hx (x) (hx : x ∈ V) : 0 < ‖x‖ := hx.1.2.1
  have hD (x) (hx : x ∈ V) : 0 < D x :=
    lt_trans (exp_pos _) (hx.2.resolve_left (Nat.succ_ne_zero _))
  have hW (x) (hx : x ∈ V) := hU _ le_rfl x (count_core_subset S M δ (j+1) hx)
  have hbound (l) (hl : l < j+1) (x) (hx : x ∈ V) :
      square l x ∈ Icc (0:ℝ) (K*B₂^2/D x^2) := by
    have hl' := Finset.mem_range.mpr hl
    have hx' := (band_rare_nesting hd hδ hM hl hx.1 (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
    obtain ⟨p,n,t,e,h₀⟩ := hfr l hl' x hx'
    obtain ⟨_,_,_,_,_,_,_,_,h₁,_⟩ := hval l (Nat.le_of_lt_succ hl) x hx' p n t e h₀
    rw [h₁]
    let L := δ (l+1)*M
    have hgc := continuous_scaledKernel hk L J
    have hgs := scaledKernel_support hsupp hJ L
    have hgi : Integrable (scaledKernel k L J) :=
      hgc.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hgs)
    have hgu : Function.support (scaledKernel k L J) ⊆ Iic (L+J) := fun _ h' => (hgs h').2
    have hg1 := (integral_scaledKernel hJ k L).trans hone
    exact (band_moment_z_square_bound h₀ (hU l hl.le) hgc hgi hgu hg1 (hθ l hl)
      (show 0 < bandLength L from exp_pos _) (scaledKernel_nonneg hn hJ L) hB₂ hK
      (hP x hx) (hD x hx) (hfield l hl' x hx' p n t e h₀)).2.2
  have harea (l) (hl : l < j+1) (n) (hn' : n ∈ N) :
      (∀ y ∈ O n, f n y ≠ 0 → 0 ≤ g l n y ∧ s n y^2 * g l n y ≤ A₀^2*(K*B₂^2)) ∧
      IntegrableOn (A l n) (O n) μ ∧ IntegrableOn (X l n) V radialMeasure ∧
      (∫ x in V, X l n x ∂radialMeasure) = ∫ y in O n, A l n y ∂μ := by
    refine band_moment_z_square_area (S := S) (A := A₀) (K := K*B₂^2) (w := w n) (s := s n)
      (hR n hn') hV (hO n hn') hx hW hψ (hq l (Nat.le_of_lt_succ hl)) (hz n hn')
      ?_ (hf n hn') (hi n hn')
    intro x h₀ hu
    obtain ⟨hp',hs'⟩ := hscale x h₀ n hn' hu
    exact ⟨hw n hn' x h₀ hu,hp',hs',hD x h₀,hbound l hl x h₀⟩
  have heq (l) (hl : l < j+1) : (∑ n ∈ N, ∫ x in V, X l n x ∂radialMeasure) = b l :=
    Finset.sum_congr rfl fun n hn' => (harea l hl n hn').2.2.2
  obtain ⟨i,hi',hmax⟩ := (Finset.range (j+1)).exists_max_image b
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hi₀ := Finset.mem_range.mp hi'
  have hb : 0 ≤ b i := by
    refine Finset.sum_nonneg fun n hn' => setIntegral_nonneg (hO n hn') ?_
    intro y hy
    by_cases h : f n y = 0
    · simp [A,h]
    exact mul_nonneg (sq_nonneg _) ((harea i hi₀ n hn').1 y hy h).1
  refine ⟨i,Nat.le_of_lt_succ hi₀,hb,fun l hl => hmax l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)),
    harea i hi₀,heq i hi₀,?_⟩
  intro l hl
  have hl' := Nat.le_of_lt_succ hl
  refine hstep l hl (H l) (Y₀ l) (mixed l) (square l) (hH l hl') (hm l hl') ?_ hb
    (fun n hn' => (harea l hl n hn').2.2.1) ((heq l hl).trans_le (hmax l (Finset.mem_range.mpr hl)))
  intro x hx' p n t e h₀
  obtain ⟨h₁,_,h₃,_,h₅,h₆,_,_,h₉,_⟩ := hval l hl' x hx' p n t e h₀
  exact ⟨h₁,h₃,h₅,h₆,h₉⟩

end RemovableSingularityLean.Weights
