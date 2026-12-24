/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Density
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Unoriented planes and the surface energy

§1. Identify an actual two-dimensional subspace of a
Riemannian tangent space with a normal up to sign. This is the
pointwise correspondence and the equality of the energy integrals.
-/

public section

open Bundle Set MeasureTheory Submodule
open scoped Bundle ContDiff Manifold RealInnerProductSpace InnerProductSpace

namespace RemovableSingularityLean

private theorem unit_normal_of_plane {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 3)
    {P : Submodule ℝ V} (hp : Module.finrank ℝ P = 2) :
    ∃ n : V, ‖n‖ = 1 ∧ (ℝ ∙ n)ᗮ = P := by
  have hr := P.finrank_add_finrank_orthogonal
  rw [hp, hd] at hr
  have hr' : Module.finrank ℝ Pᗮ = 1 := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℝ Pᗮ by omega)
  have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  let n := ‖(v : V)‖⁻¹ • (v : V)
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  have hs : ℝ ∙ n = Pᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem n Pᗮ).mpr
      (Pᗮ.smul_mem _ v.property))
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)), hr']
  exact ⟨n, hn, by rw [hs, orthogonal_orthogonal]⟩

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

/-- An unoriented two-plane at x, without a chosen normal. -/
abbrev PlaneAt (x : N) := {P : Submodule ℝ (TangentSpace I₃ x) // Module.finrank ℝ P = 2}

omit [RiemannianBundle (fun x : N => TangentSpace I₃ x)] in
theorem tangent_dimension (x : N) : Module.finrank ℝ (TangentSpace I₃ x) = 3 := by
  rw [(tangentSpaceCastModel I₃ x).toLinearEquiv.finrank_eq]
  exact finrank_euclideanSpace_fin

/-- The plane orthogonal to a unit normal. -/
@[expose] noncomputable def normalPlane (x : N) (n : TangentSpace I₃ x) (hn : ‖n‖ = 1) : PlaneAt x :=
  let : Fact (Module.finrank ℝ (TangentSpace I₃ x) = 2 + 1) := ⟨tangent_dimension x⟩
  ⟨(ℝ ∙ n)ᗮ, finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp
    (hn.trans_ne one_ne_zero))⟩

theorem exists_normal_of_plane {x : N} (P : PlaneAt x) :
    ∃ (n : TangentSpace I₃ x) (hn : ‖n‖ = 1), normalPlane x n hn = P := by
  obtain ⟨n, hn, he⟩ := unit_normal_of_plane (tangent_dimension x) P.property
  exact ⟨n, hn, Subtype.ext he⟩

/-- Two unit vectors represent the same plane precisely up to sign. -/
theorem normalPlane_eq_iff {x : N} {n m : TangentSpace I₃ x}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    normalPlane x n hn = normalPlane x m hm ↔ n = m ∨ n = -m := by
  constructor
  · intro h
    have he : (ℝ ∙ n)ᗮ = (ℝ ∙ m)ᗮ := congrArg Subtype.val h
    have hs : ℝ ∙ n = ℝ ∙ m := by
      simpa only [orthogonal_orthogonal] using congrArg (fun P : Submodule ℝ (TangentSpace I₃ x) => Pᗮ) he
    have ht : n ∈ ℝ ∙ m := hs ▸ mem_span_singleton_self n
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp ht
    rw [norm_smul, hm, Real.norm_eq_abs, mul_one] at hn
    rcases eq_or_eq_neg_of_abs_eq hn with he | he
    · exact .inl (by rw [he, one_smul])
    · exact .inr (by rw [he, neg_one_smul])
  · rintro (rfl | rfl)
    · rfl
    · apply Subtype.ext
      change (ℝ ∙ -m)ᗮ = (ℝ ∙ m)ᗮ
      ext v
      rw [mem_orthogonal_singleton_iff_inner_right, mem_orthogonal_singleton_iff_inner_right,
        inner_neg_left, neg_eq_zero]

/-- The extension relation in §1. -/
@[expose] def extends_plane_integrand
    (G : (x : N) → TangentSpace I₃ x → ℝ) (F : (x : N) → PlaneAt x → ℝ) : Prop :=
  ∀ (x : N) (n : TangentSpace I₃ x) (hn : ‖n‖ = 1) (t : ℝ),
    G x (t • n) = |t| * F x (normalPlane x n hn)

variable {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}

theorem extends_plane_integrand.unit (h : extends_plane_integrand G F)
    (x : N) (n : TangentSpace I₃ x) (hn : ‖n‖ = 1) : G x n = F x (normalPlane x n hn) := by
  simpa only [one_smul, abs_one, one_mul] using h x n hn 1

/-- Absolute homogeneity alone gives a unique pointwise integrand on
unoriented planes. -/
theorem existsUnique_plane_integrand
    (hg : ∀ (x : N) (v : TangentSpace I₃ x) (t : ℝ), G x (t • v) = |t| * G x v) :
    ∃! F, extends_plane_integrand G F := by
  choose n hn he using fun (x : N) (P : PlaneAt x) => exists_normal_of_plane P
  let F : (x : N) → PlaneAt x → ℝ := fun x P => G x (n x P)
  refine ⟨F, ?_, ?_⟩
  · intro x m hm t
    rw [hg]
    let P := normalPlane x m hm
    have hu : G x (n x P) = G x m := by
      rcases (normalPlane_eq_iff (hn x P) hm).mp (he x P) with h | h
      · rw [h]
      · rw [h]
        simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hg x m (-1)
    exact congrArg (|t| * ·) hu.symm
  · intro F' hF
    funext x P
    have h := hF.unit x (n x P) (hn x P)
    rw [he x P] at h
    exact h.symm

variable {S W : Set N} {x : N} {f : N → ℝ} {a : ℝ}

/-- The tangent plane obtained from a regular defining function. -/
@[expose] noncomputable def defines_surface_at.plane (hf : defines_surface_at 1 f S x) :
    PlaneAt x := ⟨(mfderiv I₃ I₁ f x).ker, hf.finrank_ker⟩

/-- The project density is precisely the value of F on the tangent
plane, for any choice of regular local equation. -/
theorem extends_plane_integrand.surface_density_iff (h : extends_plane_integrand G F)
    (hx : x ∈ S) (hf : defines_surface_at 1 f S x) :
    surface_density G S x a ↔ a = F x hf.plane := by
  constructor
  · rintro ⟨_, g, n, hg, hn, ht, rfl⟩
    have he : normalPlane x n hn = hf.plane := Subtype.ext
      ((hg.ker_eq_orthogonal hn ht).symm.trans (hg.ker_eq hf hx))
    exact (h.unit x n hn).trans (congrArg (F x) he)
  · intro ha
    obtain ⟨n, hn, ht⟩ := hf.exists_unit_normal
    have he : hf.plane = normalPlane x n hn :=
      Subtype.ext (hf.ker_eq_orthogonal hn fun v => (ht v).mp)
    exact ⟨hx, f, n, hf, hn, fun v => (ht v).mp,
      ha.trans ((congrArg (F x) he).trans (h.unit x n hn).symm)⟩

/-- The tangent plane at a point of the embedded surface. -/
@[expose] noncomputable def embedded_surface.tangentPlane (hs : embedded_surface S)
    (x : N) (hx : x ∈ S) : PlaneAt x :=
  let ht := (hs x hx).choose_spec
  let hf : defines_surface_at 1 (hs x hx).choose S x :=
    ⟨ht.1.of_le (by norm_num), ht.2⟩
  hf.plane

theorem embedded_surface.tangentPlane_eq (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 1 f S x) : hs.tangentPlane x hx = hf.plane := by
  have ht := (hs x hx).choose_spec
  have hg : defines_surface_at 1 (hs x hx).choose S x := ⟨ht.1.of_le (by norm_num), ht.2⟩
  exact Subtype.ext (hg.ker_eq hf hx)

/-- Extend the function F(x,TₓS) by zero away from the integration domain. -/
@[expose] noncomputable def embedded_surface.planeDensity (hs : embedded_surface S)
    (F : (x : N) → PlaneAt x → ℝ) (x : N) : ℝ := by
  classical
  exact if hx : x ∈ S then F x (hs.tangentPlane x hx) else 0

section Energy

variable [MeasurableSpace N] [BorelSpace N]

/-- Equality of the actual energy tests, including their integrability
and the normalization of the Hausdorff measure. -/
theorem extends_plane_integrand.has_energy_iff (h : extends_plane_integrand G F)
    (hs : embedded_surface S) :
    has_energy G S W a ↔ MeasurableSet (S ∩ W) ∧
      IntegrableOn (hs.planeDensity F) (S ∩ W) (surfaceMeasure N) ∧
      a = ∫ y in S ∩ W, hs.planeDensity F y ∂(surfaceMeasure N) := by
  have hd (y : N) (hy : y ∈ S ∩ W) (r : ℝ) :
      surface_density G S y r ↔ r = hs.planeDensity F y := by
    obtain ⟨f, hf⟩ := hs y hy.1
    have hg : defines_surface_at 1 f S y := ⟨hf.1.of_le (by norm_num), hf.2⟩
    rw [embedded_surface.planeDensity, dite_eq_left hy.1, hs.tangentPlane_eq hy.1 hg]
    exact h.surface_density_iff hy.1 hg
  constructor
  · rintro ⟨hm, d, hi, he, rfl⟩
    have hh : EqOn d (hs.planeDensity F) (S ∩ W) := fun y hy => (hd y hy _).mp (he y hy)
    exact ⟨hm, hi.congr_fun hh hm, setIntegral_congr_fun hm hh⟩
  · rintro ⟨hm, hi, ha⟩
    exact ⟨hm, hs.planeDensity F, hi, fun y hy => (hd y hy _).mpr rfl, ha⟩

end Energy

/-- H1 on the plane bundle and H1 on the unit sphere bundle are
equivalent with exactly the same constant. -/
theorem extends_plane_integrand.comparable_iff (h : extends_plane_integrand G F) (l : ℝ) :
    (∀ x, ∀ P : PlaneAt x, l ≤ F x P ∧ F x P ≤ l⁻¹) ↔
      ∀ x, ∀ n : TangentSpace I₃ x, ‖n‖ = 1 → l ≤ G x n ∧ G x n ≤ l⁻¹ := by
  constructor
  · intro hb x n hn
    rw [h.unit x n hn]
    exact hb x _
  · intro hb x P
    obtain ⟨n, hn, rfl⟩ := exists_normal_of_plane P
    rw [← h.unit x n hn]
    exact hb x n hn

/-- Each unit normal description gives the same scalar function
along any smooth family of oriented lifts. -/
theorem extends_plane_integrand.smooth_lift
    [IsManifold I₃ ∞ N] [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    (h : extends_plane_integrand G F) (hg : elliptic_integrand G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E → N} {n : (z : E) → TangentSpace I₃ (y z)} {a : E}
    (hn : ∀ z, ‖n z‖ = 1)
    (hc : ContMDiffAt 𝓘(ℝ, E) ((I₃).prod I₃) 3
      (fun z => (⟨y z, n z⟩ : TangentBundle I₃ N)) a) :
    ContDiffAt ℝ 3 (fun z => F (y z) (normalPlane _ _ (hn z))) a := by
  have he : (fun z => F (y z) (normalPlane _ _ (hn z))) = (fun z => G (y z) (n z)) :=
    funext fun z => (h.unit _ _ (hn z)).symm
  rw [he]
  have hv : n a ≠ 0 := norm_ne_zero_iff.mp ((hn a).trans_ne one_ne_zero)
  exact contMDiffAt_iff_contDiffAt.mp ((hg.2.1 _ _ hv).comp a hc)

end RemovableSingularityLean
