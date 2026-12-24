/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipContinuous
public import RemovableSingularityLean.LocalGeometry.SVLipWeighted
import RemovableSingularityLean.LocalGeometry.SVLipLimit

/-!
# Lipschitz stability in a regular chart

§2. Starting with nonnegativity on compact C¹ speeds,
extend to compactly supported Lipschitz speeds and absorb the
lower-order terms. No frame regularity or global curvature bound
is needed for the approximation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {s : Set Plane} {F : E3 → E3 → ℝ} {X N : Plane → E3}
  {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3}
local notation "Z" => (fun x => (X x,N x))
local notation "Y" => joDual X
local notation "ρ" => joArea X
local notation "q" => (fun x => joQ F (Z x) (f x) (fun i => A x (f x i)))
local notation "W" => (fun x => ∑ i, ‖A x (f x i)‖ ^ 2)
local notation "Jet" => ℝ × (Plane →L[ℝ] ℝ)
local notation "Domain" => Plane × (ℝ × (Plane →L[ℝ] ℝ))

private noncomputable def svJetGrad (X : Plane → E3) (z : Domain) :=
  ∑ i, z.2.2 (b i) • joDual X i z.1

private theorem svJetGrad_continuous (hY : ∀ i, ContinuousOn (Y i) s) :
    ContinuousOn (svJetGrad X) (s ×ˢ univ) :=
  continuousOn_finsetSum _ fun i _ =>
    ((continuous_snd.snd.clm_apply continuous_const).continuousOn).smul
      ((hY i).comp continuousOn_fst fun _ hx => hx.1)

/-- The weighted normal form is integrable and nonnegative for a Lipschitz speed. -/
theorem sv_lipschitz (hs : IsOpen s)
    (hc : ∀ x ∈ s, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ s, Function.Injective (D X x))
    (hN : ∀ x ∈ s, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1)
    (ht : ∀ x ∈ s, ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (ha : ∀ x ∈ s,
      (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧
      Orthonormal ℝ (f x) ∧ (∀ i, ⟪N x, f x i⟫ = 0))
    (hstab : ∀ v : Plane → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ s →
      0 ≤ ∫ x in s, svForm F X N A f v x)
    {u : Plane → ℝ} (hu : HasCompactSupport (s.domRestrict u))
    (hLip : ∃ C, LipschitzOnWith C u s) :
    IntegrableOn (svForm F X N A f u) s ∧ 0 ≤ ∫ x in s, svForm F X N A f u x := by
  obtain ⟨hr, hY, hP, hq, -⟩ := sv_coefficients_continuous hc hi hN hn ht hg ha
  have hG := svJetGrad_continuous hY
  let J := fun z : Domain => ρ z.1 *
    (joP F (Z z.1) (svJetGrad X z) (svJetGrad X z) - q z.1 * z.2.1 ^ 2)
  have hπ : MapsTo Prod.fst (s ×ˢ (univ : Set Jet)) s := fun _ hx => hx.1
  have hJ : ContinuousOn J (s ×ˢ univ) := (hr.comp continuousOn_fst hπ).mul
    ((((hP.comp continuousOn_fst hπ).clm_apply hG).clm_apply hG).sub
      ((hq.comp continuousOn_fst hπ).mul (continuous_snd.fst.continuousOn.pow 2)))
  have hz : ∀ x ∈ s, J (x, 0) = 0 := by
    intro x _
    simp [J, svJetGrad]
  obtain ⟨hI, hbound⟩ := sv_lipschitz_limit hs J hJ hz hu hLip
  exact ⟨hI, hbound hstab⟩

/-- Curvature estimate with a constant depending only on the ellipticity
and derivative bounds. Both weighted integrals are finite by compact support. -/
theorem sv_stability (hs : IsOpen s)
    (hc : ∀ x ∈ s, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ s, Function.Injective (D X x))
    (hN : ∀ x ∈ s, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1)
    (ht : ∀ x ∈ s, ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (ha : ∀ x ∈ s,
      (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧
      Orthonormal ℝ (f x) ∧ (∀ i, ⟪N x, f x i⟫ = 0))
    (hstab : ∀ v : Plane → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ s →
      0 ≤ ∫ x in s, svForm F X N A f v x)
    {u : Plane → ℝ} (hu : HasCompactSupport (s.domRestrict u))
    (hLip : ∃ C, LipschitzOnWith C u s)
    {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (h₂ : ∀ x ∈ s, ‖D (D (Function.uncurry F)) (X x,N x)‖ ≤ L)
    (h₃ : ∀ x ∈ s, ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (X x,N x)‖ ≤ L)
    (hell : ∀ x ∈ s, ∀ v, ⟪N x, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (X x,N x) v v) :
    IntegrableOn (fun x => ρ x * (W x * u x ^ 2)) s ∧
    IntegrableOn (fun x => ρ x * (‖svGrad X u x‖ ^ 2 + u x ^ 2)) s ∧
    (∫ x in s, ρ x * (W x * u x ^ 2)) ≤
      ((L ^ 2 / l + 3 * L) / (l / 2)) * ∫ x in s, ρ x * (‖svGrad X u x‖ ^ 2 + u x ^ 2) := by
  obtain ⟨hQ, h⟩ := sv_lipschitz hs hc hi hN hn ht hg ha hstab hu hLip
  obtain ⟨hr, hY, -, -, hw⟩ := sv_coefficients_continuous hc hi hN hn ht hg ha
  have hG := svJetGrad_continuous hY
  have hπ : MapsTo Prod.fst (s ×ˢ (univ : Set Jet)) s := fun _ hx => hx.1
  have hv : ContinuousOn (fun z : Domain => z.2.1 ^ 2) (s ×ˢ univ) :=
    continuous_snd.fst.continuousOn.pow 2
  have hW : IntegrableOn (fun x => ρ x * (W x * u x ^ 2)) s :=
    (sv_lipschitz_limit hs _ ((hr.comp continuousOn_fst hπ).mul
      ((hw.comp continuousOn_fst hπ).mul hv)) (by intro x _; simp) hu hLip).1
  have hE : IntegrableOn (fun x => ρ x * (‖svGrad X u x‖ ^ 2 + u x ^ 2)) s :=
    (sv_lipschitz_limit hs _ ((hr.comp continuousOn_fst hπ).mul
      ((hG.norm.pow 2).add hv)) (by intro x _; simp [svJetGrad]) hu hLip).1
  refine ⟨hW, hE, sv_coercive_weighted hs hr hg hn (fun x hx => (ha x hx).2.2.2.1)
    ?_ hl hL h₂ h₃ hell hQ hW hE h⟩
  intro x hx i
  obtain ⟨-, hsym, hz, -⟩ := ha x hx
  rw [← hsym, hz, inner_zero_left]

end RemovableSingularityLean.LocalGeometry
