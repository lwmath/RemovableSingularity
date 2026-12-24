/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapEuler
import RemovableSingularityLean.LocalGeometry.LogGapApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compactly supported Lipschitz tests in the Euler equation

§2 of `gaplemma`. Integrability for localized affine tests controls
the operator norm of the first variation in chart coordinates on each compact
subset. This gives a common integrable bound for smooth approximations with
uniform value and Lipschitz bounds, even when the tangent spaces vary.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s k : Set E}

/-- Localize an affine test, keeping its entire first jet unchanged on the compact set. -/
private theorem exists_gap_affine_test (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s)
    (a : ℝ) (v : E →L[ℝ] ℝ) :
    ∃ η : E → ℝ, HasCompactSupport (s.domRestrict η) ∧ ContDiffOn ℝ 1 η s ∧
      ∀ x ∈ k, η x = a + v x ∧ fderiv ℝ η x = v := by
  obtain ⟨K, hK, hkK, hKs⟩ := exists_compact_between hk hs hks
  obtain ⟨U, hU, hKU, hUs⟩ := exists_compact_between hK hs hKs
  obtain ⟨χ, hχ, -, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hK.isClosed hKU
  let η := fun x => χ x * (a + v x)
  refine ⟨η, ?_, (hχ.mul (contDiff_const.add v.contDiff)).contDiffOn, ?_⟩
  · have hU' : IsCompact ((Subtype.val : s → E) ⁻¹' U) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hU
      · exact fun x hx => ⟨⟨x, hUs hx⟩, rfl⟩
    apply HasCompactSupport.of_support_subset_isCompact hU'
    intro x hx
    change (x : E) ∈ U
    apply interior_subset
    rw [← hsupp]
    intro hz
    exact hx (show χ x * (a + v x) = 0 by rw [hz, zero_mul])
  · intro x hx
    have he : η =ᶠ[𝓝 x] fun y => a + v y := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hkK hx)] with y hy
      exact congrArg (· * (a + v y)) ((hone y).mp hy) |>.trans (one_mul _)
    exact ⟨he.eq_of_nhds, he.fderiv_eq.trans ((fderiv_const_add _).trans v.fderiv)⟩

section FiniteBasis

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace X] {ν : Measure X}

/-- A finite family of integrable evaluations dominates the operator norm. -/
private theorem exists_gap_op_bound (A : X → V →L[ℝ] ℝ)
    (hi : ∀ v, Integrable (fun x => A x v) ν) :
    ∃ G : X → ℝ, Integrable G ν ∧ ∀ x, ‖A x‖ ≤ G x := by
  let b := Module.finBasis ℝ V
  obtain ⟨C, -, hC⟩ := b.exists_opNorm_le (F := ℝ)
  let H := fun x => ∑ i, ‖A x (b i)‖
  have hH : Integrable H ν := integrable_finsetSum _ (fun i _ => (hi (b i)).norm)
  refine ⟨fun x => C * H x, hH.const_mul C, fun x => hC ?_ ?_⟩
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · intro i
    exact Finset.single_le_sum (f := fun j => ‖A x (b j)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)

end FiniteBasis

variable {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {L : ∀ x, ℝ × T x → ℝ} {h : E → ℝ}

/-- The jet at `x` of the affine function with intercept `p.1` and slope `p.2`. -/
private noncomputable def affineTestJet
    (R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x) (x : E) :
    (ℝ × (E →L[ℝ] ℝ)) →ₗ[ℝ] ℝ × T x where
  toFun p := (p.1 + p.2 x, R x p.2)
  map_add' p q := by
    ext <;> simp [add_add_add_comm]
  map_smul' c p := by
    ext <;> simp [mul_add]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Derive a common bound for endpoint differences from integrability for C¹ tests.
No continuity of the integrand in the base variable is required. -/
theorem exists_gap_euler_bound (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s)
    (hi : ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) η - gapEulerIntegrand R L 0 η) s μ)
    (C : ℝ≥0) (M : ℝ) :
    ∃ G : E → ℝ, IntegrableOn G s μ ∧
      ∀ η : E → ℝ, tsupport η ⊆ k → LipschitzWith C η → (∀ x, ‖η x‖ ≤ M) →
      ∀ x, |gapEulerIntegrand R L (gapTestJet R h) η x -
        gapEulerIntegrand R L 0 η x| ≤ G x := by
  let D := fun x => fderiv ℝ (L x) (gapTestJet R h x) - fderiv ℝ (L x) 0
  let A := fun x => ((D x).toLinearMap.comp (affineTestJet R x)).toContinuousLinearMap
  have ha (p : ℝ × (E →L[ℝ] ℝ)) : IntegrableOn (fun x => A x p) k μ := by
    obtain ⟨η, hη, hd, he⟩ := exists_gap_affine_test hs hk hks p.1 p.2
    apply ((hi η hη hd).mono_set hks).congr_fun_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    change D x (η x, R x (fderiv ℝ η x)) = D x (p.1 + p.2 x, R x p.2)
    rw [(he x hx).1, (he x hx).2]
  obtain ⟨H, hH, hbound⟩ := exists_gap_op_bound (ν := μ.restrict k) A ha
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn (continuousOn_id (s := k))
  let N := max (M + C * B) (C : ℝ)
  let G := k.indicator (fun x => H x * N)
  have hG : Integrable G μ := (integrable_indicator_iff hk.measurableSet).mpr (hH.mul_const N)
  refine ⟨G, hG.integrableOn, ?_⟩
  intro η ht hC hM x
  change |D x (η x, R x (fderiv ℝ η x))| ≤ G x
  by_cases hx : x ∈ k
  · have hdx : ‖fderiv ℝ η x‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hC
    let p : ℝ × (E →L[ℝ] ℝ) := (η x - fderiv ℝ η x x, fderiv ℝ η x)
    have hp : ‖p‖ ≤ N := by
      rw [Prod.norm_def]
      apply max_le_max _ hdx
      exact (norm_sub_le _ _).trans (add_le_add (hM x) (((fderiv ℝ η x).le_opNorm x).trans
        (mul_le_mul hdx (hB x hx) (norm_nonneg _) C.coe_nonneg)))
    have he : A x p = D x (η x, R x (fderiv ℝ η x)) := by
      change D x (η x - fderiv ℝ η x x + fderiv ℝ η x x, R x (fderiv ℝ η x)) = _
      rw [sub_add_cancel]
    rw [← he, ← Real.norm_eq_abs, show G x = H x * N from indicator_of_mem hx _]
    exact ((A x).le_opNorm p).trans
      (mul_le_mul (hbound x) hp (norm_nonneg _) ((norm_nonneg _).trans (hbound x)))
  · have hn : x ∉ tsupport η := fun hmem => hx (ht hmem)
    have hz : η x = 0 := Function.notMem_support.mp fun hx' => hn (subset_tsupport η hx')
    rw [hz, fderiv_of_notMem_tsupport ℝ hn, map_zero, show G x = 0 from indicator_of_notMem hx _]
    change |D x 0| ≤ 0
    rw [map_zero, abs_zero]

/-- §2 in an open chart. Compactly supported Lipschitz tests follow from
the endpoint equations for compactly supported C¹ tests, using absolute continuity
of the chart measure for the almost-everywhere convergence of the test jets. -/
theorem gapWeakIntegrand_of_euler_lipschitz [∀ x, FiniteDimensional ℝ (T x)]
    {ν : Measure E} [ν.IsAddHaarMeasure] (hs : IsOpen s) (hμ : μ.restrict s ≪ ν)
    (hL : ∀ᵐ x ∂μ.restrict s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (L x) (t • gapTestJet R h x))
    (h₁ : ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) η) s μ ∧
        (∫ x in s, gapEulerIntegrand R L (gapTestJet R h) η x ∂μ) = 0)
    (h₀ : ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      IntegrableOn (gapEulerIntegrand R L 0 η) s μ ∧
        (∫ x in s, gapEulerIntegrand R L 0 η x ∂μ) = 0)
    (ψ : E → ℝ) (hc : HasCompactSupport (s.domRestrict ψ))
    (hlip : ∃ C, LipschitzOnWith C ψ s) :
    let w := gapTestJet R h
    let W := gapWeakIntegrand R (fun x => gapP (L x) (w x)) (fun x => gapB (L x) (w x))
      (fun x => gapC (L x) (w x)) h ψ
    IntegrableOn W s μ ∧ (∫ x in s, W x ∂μ) = 0 := by
  refine gapWeakIntegrand_of_euler_approx hL h₁ h₀ ?_ ψ hc hlip
  intro φ hφ hl
  obtain ⟨η, k, C, M, hk, hks, -, hη, hlim⟩ := exists_gap_test_approx hs hμ hφ hl
  obtain ⟨G, hG, hb⟩ := exists_gap_euler_bound (R := R) (L := L) (h := h) hs hk hks
    (fun f hf hd => (h₁ f hf hd).1.sub (h₀ f hf hd).1) C M
  refine ⟨η, G, fun n => ⟨(hη n).1, (hη n).2.1.contDiffOn⟩, ?_, hG, ?_⟩
  · filter_upwards [hlim] with x hx
    have hr := (R x).continuous_of_finiteDimensional.tendsto (fderiv ℝ φ x)
    exact hx.1.prodMk_nhds (hr.comp hx.2)
  · intro n
    obtain ⟨-, -, ht, hC, hM⟩ := hη n
    exact Eventually.of_forall (hb (η n) ht hC hM)

end RemovableSingularityLean.LocalGeometry
