/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.GenericSaddles
public import RemovableSingularityLean.FiniteGenus.SignedCount
import Mathlib.Tactic.NormNum

/-!
# The saddle count for almost every direction

§3. Use the same family and the same direction
in the generic tangency argument, the two signed exhaustions and the
integrable outer rim count.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {R ρ a b m : ℝ} {u : E3 × E3 → ℝ}
  {G : E3 → E3 → ℝ} {ℓ : E3 → ℝ → E3 → ℝ}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "K" => (insert (0 : E3) W : Set E3)
local notation "q" => (Subtype.mk (0 : E3) (mem_insert 0 W) : K)
local notation "Γ" => outer_rim S 0 R
local notation "U" => (fun d : E3 => fun y : E3 => u (y, d))
local notation "Z" => (fun d : E3 => surface_critical S 0 R (U d))
local notation "B" => (fun d : E3 => rim_critical S 0 R (U d))

private theorem direction_hessian_upper (hR : R < 1)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z)) :
    ∃ C : ℝ, ∀ x ∈ closedBall (0 : E3) R, ∀ n : E3, ‖n‖ = 1 →
      ∀ v, fderiv ℝ (fderiv ℝ (G x)) n v v ≤ C * ‖v‖ ^ 2 := by
  let V := fun y => fderiv ℝ (G y)
  let P := fun z : E3 × E3 => fderiv ℝ (V z.1) z.2
  have hc : ContinuousOn P (closedBall 0 R ×ˢ sphere 0 1) := by
    rintro ⟨x, n⟩ ⟨hx, hn⟩
    have h := hg x (closedBall_subset_ball hR hx) n
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hn).trans_ne one_ne_zero))
    have h₁ : ContDiffAt ℝ 2 (Function.uncurry fun p : E3 × E3 => G p.1) ((x, n), n) :=
      h.comp (f := fun p : (E3 × E3) × E3 => (p.1.1, p.2)) ((x, n), n)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have h₂ : ContDiffAt ℝ 1 (Function.uncurry V) (x, n) :=
      h₁.fderiv contDiffAt_snd (by norm_num)
    have h₃ : ContDiffAt ℝ 1 (Function.uncurry fun p : E3 × E3 => V p.1) ((x, n), n) :=
      h₂.comp (f := fun p : (E3 × E3) × E3 => (p.1.1, p.2)) ((x, n), n)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hp : ContDiffAt ℝ 0 P (x, n) := h₃.fderiv contDiffAt_snd (by norm_num)
    exact hp.continuousAt.continuousWithinAt
  have hk := (isCompact_closedBall (0 : E3) R).prod (isCompact_sphere (0 : E3) 1)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := P) hc
  refine ⟨C, ?_⟩
  intro x hx n hn v
  have hb := hC (x, n) ⟨hx, mem_sphere_zero_iff_norm.mpr hn⟩
  let L := P (x, n)
  have he := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  rw [sq, ← mul_assoc]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    (((L v).le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg v))))

/-- Use the generic critical-point and boundary conclusions directly
in the signed count. The direction measure is surface measure on the
unit sphere. The disk, sliding and annulus data remain explicit. -/
theorem generic_saddle_count (hclass : compact_surface_formula) (hph : outward_index_formula)
    {g₀ : ℕ} (hgen : genus_sum_le W g₀)
    (hs : embedded_surface S) (hp : proper_in S (ball 0 ρ \ {0}))
    (hρ : R < ρ) (hR : 0 < R) (hr : regular_radius S 0 R)
    (hu : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 1 u (x, d))
    (hgrad : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, gradient (U d) x ≠ 0)
    (hN : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 1 (sphereDiskNormal u) (x, d))
    (herr : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, directionError (sphereDiskNormal u ∘ Prod.mk x) d < 1)
    (hl : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, u (x, d) = 0 →
      ∃ w, ⟪d, w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧ ‖x‖ / 2 ≤ ‖fderiv ℝ (fun b => u (x, b)) d w‖)
    (hgraph : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ∀ᶠ y in 𝓝 x,
      u (y, d) ∈ Icc a b ∧ ℓ d (u (y, d)) y = 0 ∧ AntitoneOn (fun t => ℓ d t y) (Icc a b))
    (hℓ : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 2 (ℓ d (u (x, d))) x)
    (hc : ∀ d, ‖d‖ = 1 → ∀ x ∈ W,
      ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ d z.2 z.1) (x, u (x, d)))
    (ht : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, fderiv ℝ (fun z : E3 × ℝ => ℓ d z.2 z.1)
      (x, u (x, d)) (0, 1) < 0)
    (hd : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, DifferentiableAt ℝ
      (fun z : E3 × ℝ => fderiv ℝ (ℓ d z.2) z.1) (x, u (x, d)))

    (hcont : ∀ d, ‖d‖ = 1 → ContinuousOn (U d) (closedBall 0 R))
    (h0 : ∀ d, ‖d‖ = 1 → u (0, d) = 0)
    (hslide : ∀ d, ‖d‖ = 1 → ∀ v : E3 → ℝ, (v = U d ∨ v = -U d) →
      ∀ A : Set K, IsOpen A → q ∉ A → Disjoint A Γ → q ∈ closure A →
      ∀ s : ℝ, 0 < s → ∃ z ∈ frontier A, z ≠ q ∧ v z.val < s)
    (hcircles : ∀ d, ‖d‖ = 1 → ∀ v : E3 → ℝ, (v = U d ∨ v = -U d) → ∀ t : ℝ, 0 < t →
      regular_height S 0 R v t → t ∉ (v ∘ Subtype.val) '' rim_critical S 0 R v →
      level_annuli S 0 R v t)
    (hR1 : R < 1) (hm : 0 < m)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ x ∈ W, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hleaf : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, let f := ℓ d (u (x,d))
      leafOperator G f x (leafNormal f x) = 0) :
    let σ := (μH[2] : Measure E3).restrict (sphere 0 1)
    let count := fun d => (B d).ncard
    (∀ᵐ d ∂σ, (Z d).Finite ∧ (Z d).ncard ≤ 6 * g₀ + 6 * count d) ∧
    AEMeasurable count σ ∧ (∫⁻ d, (count d : ℝ≥0∞) ∂σ) < ∞ ∧
      Integrable (fun d => (count d : ℝ)) σ := by
  intro σ count
  obtain ⟨C, hC⟩ := direction_hessian_upper hR1 hg
  obtain ⟨hgood, hint⟩ := generic_saddle_window hs hp hρ hR hr hu hgrad hN herr hl
    hgraph hℓ hc ht hd hR1 hm hb hh hg
    (fun x hx n hn v hv => ⟨hP x hx n hn v hv, hC x hx.2 n hn v⟩) hstat hleaf
  refine ⟨?_, hint⟩
  filter_upwards [hgood, ae_restrict_mem isClosed_sphere.measurableSet] with d hd' hmem
  have he := mem_sphere_zero_iff_norm.mp hmem
  obtain ⟨hfin, hsimple, hoff, hsaddle, hloc, hext⟩ := hd'
  have hu' (x) (hx : x ∈ W) : ContDiffAt ℝ 1 (U d) x :=
    (hu d he x hx).comp (f := fun y => (y, d)) x (contDiffAt_id.prodMk contDiffAt_const)
  exact signed_critical_count (L := u) (e := d) (ℓ := ℓ d) hclass hph hgen hs hp hρ hR hr
    (hcont d he) (h0 d he) hu' (fun z hz hΓ h => hext z hz hΓ (.inr h))
    (fun z hz hΓ h => hext z hz hΓ (.inl h)) (hslide d he) hloc hfin
    (fun x hx => (hoff x hx).1) (hcircles d he) (hN d he) (fun x hx => (hoff x hx).2)
    hsimple (fun x hx => hgrad d he x hx.1)
    (fun x hx => (hgraph d he x hx.1).mono fun _ hy => hy.2.1)
    (fun x hx => hℓ d he x hx.1) (fun x hx => hc d he x hx.1)
    (fun x hx => ht d he x hx.1) (fun x hx => hd d he x hx.1) hsaddle

end RemovableSingularityLean.FiniteGenus
