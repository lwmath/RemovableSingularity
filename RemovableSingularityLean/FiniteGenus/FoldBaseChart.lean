/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FoldField
public import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Lifting the base coordinates near an interior zero

§3. Below the seam the signed height is a C¹ function of
the foot. Differentiate the inverse projection on the surface at each
nearby foot. The tangent equation then determines the vertical velocity
uniquely, so the base field coordinates lift to the full ambient field.
-/

public section

open Set Filter Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {hs : embedded_surface S} {g u : E3 → ℝ} {ε c : ℝ} {x n : E3}
  {φ : Plane → E3} {Q : E3 →L[ℝ] Plane}

local notation "D" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y ≤ 0)
local notation "Y" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y = 0)
local notation "X" => cutField hs u ε
local notation "V" => gluedField X (outerNormal hs g) c
local notation "W" => foldedField hs g u ε c

private theorem base_inverse_tangent (hs : embedded_surface S) {p : Plane}
    {f : E3 → ℝ} {v : E3} (hy : φ p ∈ S) (hf : defines_surface_at 2 f S (φ p))
    (hφ : DifferentiableAt ℝ φ p) (hQ : Q (φ p - x) = p)
    (hi : ∀ᶠ y in 𝓝 (φ p), y ∈ S → φ (Q (y - x)) = y)
    (hv : fderiv ℝ f (φ p) v = 0) : fderiv ℝ φ p (Q v) = v := by
  obtain ⟨m, ψ, hψ⟩ := exists_normal_chart hs hy
  obtain ⟨w, hw⟩ := (hψ.tangent hf v).mp hv
  have hd := (hψ.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
  have ht : Tendsto ψ (𝓝 0) (𝓝 (φ p)) := hψ.2.1 ▸ hd.continuousAt.tendsto
  let T := fun a => Q (ψ a - x)
  have he : φ ∘ T =ᶠ[𝓝 0] ψ :=
    ((ht.eventually hi).and hψ.2.2.2.1).mono fun _ h => h.1 h.2
  have hdφ : HasFDerivAt φ (fderiv ℝ φ p) (T 0) := by
    rw [show T 0 = p by unfold T; rw [hψ.2.1, hQ]]
    exact hφ.hasFDerivAt
  have hh := hdφ.comp 0 (Q.hasFDerivAt.comp 0 (hd.sub_const x))
  have heq : fderiv ℝ φ p (Q (fderiv ℝ ψ 0 w)) = fderiv ℝ ψ 0 w :=
    DFunLike.congr_fun (hh.unique (hd.congr_of_eventuallyEq he)) w
  rwa [hw] at heq

private theorem base_lift_tangent (hs : embedded_surface S) {p : Plane}
    {θ : Plane → E3 × ℝ} {f : E3 → ℝ} {w : E3 × ℝ}
    (hθ : DifferentiableAt ℝ θ p) (hm : ∀ᶠ a in 𝓝 p, θ a ∈ foldedCut S g)
    (ha : (θ p).2 < 0) (hg : ContDiffAt ℝ 1 g (θ p).1)
    (hQ : Q ((θ p).1 - x) = p)
    (hi : ∀ᶠ y in 𝓝 (θ p).1, y ∈ S → (θ (Q (y - x))).1 = y)
    (hf : defines_surface_at 2 f S (θ p).1)
    (hw : fderiv ℝ (fun y : E3 × ℝ => (f y.1, foldLevel g y)) (θ p) w = 0) :
    fderiv ℝ θ p (Q w.1) = w := by
  let H := fun y : E3 × ℝ => (f y.1, foldLevel g y)
  have hy : (θ p).1 ∈ S := hm.self_of_nhds.1
  obtain ⟨hH, _, hD⟩ := folded_graph_regular (z := θ p) hs hy hf hg (.inl ha)
  have he : H ∘ θ =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hm, hθ.fst.continuousAt.eventually hf.2.2] with a ha he
    exact Prod.ext (he.mp ha.1) ha.2.1
  have hd : HasFDerivAt H (fderiv ℝ H (θ p)) (θ p) :=
    (hH.differentiableAt one_ne_zero).hasFDerivAt
  let v := fderiv ℝ θ p (Q w.1)
  have hv : fderiv ℝ H (θ p) v = 0 :=
    DFunLike.congr_fun ((hd.comp p hθ.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℝ × ℝ) p).congr_of_eventuallyEq he)) (Q w.1)
  have hd' (u : E3 × ℝ) : fderiv ℝ H (θ p) u =
      (fderiv ℝ f (θ p).1 u.1, fderiv ℝ g (θ p).1 u.1 - foldSpeed (θ p).2 * u.2) := hD u
  change fderiv ℝ H (θ p) w = 0 at hw
  rw [hd'] at hw hv
  have hfst : v.1 = w.1 :=
    (DFunLike.congr_fun hθ.hasFDerivAt.fst.fderiv.symm (Q w.1)).trans
      (base_inverse_tangent hs hy hf hθ.fst hQ hi (congrArg Prod.fst hw))
  refine Prod.ext hfst (mul_left_cancel₀ (foldSpeed_pos_iff.mpr ha).ne' ?_)
  have h₁ : fderiv ℝ g (θ p).1 v.1 = foldSpeed (θ p).2 * v.2 :=
    sub_eq_zero.mp (congrArg Prod.snd hv)
  rw [hfst] at h₁
  exact h₁.symm.trans (sub_eq_zero.mp (congrArg Prod.snd hw))

variable (hs) in
/-- Near an interior base zero, the very same coordinates used for
the saddle winding give the vector field in a regular parametrization
of the folded surface. -/
theorem foldedField_base_chart
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0)
    (hcut : ∀ x ∈ Y, c < ‖X x‖) (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x)
    (hc : 0 < c) (hN : ∀ x ∈ D, ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hx : g x < 0) (hφ : normal_chart S x n φ)
    (hQ : ∀ᶠ a in 𝓝 0, Q (φ a - x) = a)
    (hi : ∀ᶠ y in 𝓝 x, y ∈ S → φ (Q (y - x)) = y) (hv : V (x, 0) = 0) :
    let θ := fun p : Plane => (φ p, -√(-g (φ p)))
    let P := fun p => Q (V (φ p, 0))
    ContDiffAt ℝ 1 θ 0 ∧ Function.Injective (fderiv ℝ θ 0) ∧
      ∀ᶠ p in 𝓝 0, θ p ∈ foldedCut S g ∧ fderiv ℝ θ p (P p) = W (θ p) := by
  intro θ P
  have hφc : ContDiffAt ℝ 1 φ 0 := hφ.2.2.1.of_le (by norm_num)
  have hφt : Tendsto φ (𝓝 0) (𝓝 x) := hφ.2.1 ▸ hφc.continuousAt.tendsto
  have hx' : g (φ 0) < 0 := by rwa [hφ.2.1]
  have hgc := hg _ ⟨hφ.2.2.2.1.self_of_nhds, hx'.le⟩
  have hθ : ContDiffAt ℝ 1 θ 0 :=
    hφc.prodMk (((hgc.comp 0 hφc).neg.sqrt (neg_ne_zero.mpr hx'.ne)).neg)
  have hm : ∀ᶠ p in 𝓝 0, θ p ∈ foldedCut S g := by
    filter_upwards [hφ.2.2.2.1, (hgc.comp 0 hφc).continuousAt.eventually (gt_mem_nhds hx')]
      with p hp hp'
    have hm := foldLift_mem (S := S) (g := g) (z := (φ p, 0)) (.inl ⟨⟨hp, le_of_lt hp'⟩, rfl⟩)
    simpa only [zero_sub] using hm
  refine ⟨hθ, ?_, ?_⟩
  · have hd := Q.hasFDerivAt.comp 0
      ((hθ.differentiableAt one_ne_zero).hasFDerivAt.fst.sub_const x)
    have he := hd.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hQ)
    apply Function.LeftInverse.injective (g := fun z : E3 × ℝ => Q z.1)
    exact fun v => DFunLike.congr_fun he v
  have ha : (θ 0).2 < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr (neg_pos.mpr hx'))
  have hz : W (θ 0) = 0 := by
    apply (foldedField_zero hm.self_of_nhds hn hcut).mpr
    rw [show foldBack (θ 0) = (x, 0) from Prod.ext hφ.2.1 (max_eq_right ha.le)]
    exact hv
  have ht : Tendsto θ (𝓝 0) (𝓝[foldedCut S g] (θ 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ.continuousAt.tendsto, hm⟩
  filter_upwards [hθ.eventually (by norm_num), hm.eventually_nhds, hQ,
    hφt.eventually hi.eventually_nhds,
    ht.eventually (foldedField_near_zero hm.self_of_nhds hc hn hcut hN ha hz)]
    with p hp hmp hQp hip hw
  obtain ⟨f, hf, _, _, _, hw'⟩ := foldedField_tangent hs hg hn hcut hmp.self_of_nhds
  have hl := base_lift_tangent hs (hp.differentiableAt one_ne_zero) hmp hw.1
    (hg _ (foldedCut_fst hmp.self_of_nhds)) hQp hip hf hw'
  rw [hw.2] at hl
  exact ⟨hmp.self_of_nhds, hl⟩

end RemovableSingularityLean.FiniteGenus
