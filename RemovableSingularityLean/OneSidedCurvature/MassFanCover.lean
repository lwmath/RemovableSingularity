/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassMinParams
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coverage from minimizing segments and the initial angles

§2 and §4. Apply the existence theorem for a minimizing
path to each actual cell point. For a family representing the resulting
geodesics, dropping the center, one angular seam and the last radii
leaves injective parameters covering almost every point of the cell.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal

local notation "Q" => ℝ × ℝ

variable {S U K C : Set E3} {P : Q → E3} {z : E3} {A : Set Q} {t : ℝ} {rank : E3 → ℕ}

theorem mass_fan_coverage (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U) (hc : C.Finite) (hz : z ∈ C)
    (hsub : ∀ w ∈ C, massCell S C rank t w ⊆ S ∩ K)
    {a : ℝ} (hA : IsSigmaCompact A)
    (hm : MapsTo P A S)
    (hd : ∀ q ∈ A, DifferentiableAt ℝ P q)
    (hd' : ∀ r ∈ Ioo 0 (2 * t), DifferentiableAt ℝ P (r,a))
    (hgeo : ∀ T ∈ Ioo 0 (2 * t), ∀ γ : ℝ → E3,
      γ 0 = z → MapsTo γ (Icc 0 T) (massCell S C rank t z) →
      LipschitzOnWith 1 γ (Icc 0 T) → intrinsicEDist S z (γ T) = ENNReal.ofReal T →
      IsLocallyUnitGeodesic S γ T →
      ∃ θ, ((T,θ) ∈ A ∨ θ = a) ∧ γ T = P (T,θ)) :
    surfaceMeasure E3 (massCell S C rank t z \ P '' massBeforeCut (massMinParams S z P A)) = 0 := by
  let L : Set Q := {q | q.1 ∈ Ioo 0 (2 * t) ∧ q.2 = a}
  have hD := mass_params_sigma (z := z) hs hA hm
    (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
  refine mass_cut_null (z := z) hD (L := L) (a := a) (fun _ h => h.2) ?_ ?_
  · rintro ⟨r,b⟩ (hq|⟨hr,hb⟩)
    · exact hd _ hq.1
    · change b = a at hb
      exact hb.symm ▸ hd' r hr
  intro x hx
  obtain ⟨T,γ,ht,ht',h0,hT,hmap,hl,he,hg⟩ :=
    mass_cell_minimizer hs hp ho hk hku hc hz hsub hx
  rcases ht.eq_or_lt with h|h
  · exact Or.inl (hT.symm.trans ((congrArg γ h.symm).trans h0))
  have hh := he 0 T le_rfl ht le_rfl
  rw [h0,sub_zero] at hh
  obtain ⟨θ,hθ,hx'⟩ := hgeo T ⟨h,ht'⟩ γ h0 hmap hl hh (hg h)
  refine Or.inr ⟨(T,θ),?_,hx'.symm.trans hT⟩
  rcases hθ with hθ|hθ
  · rw [hx'] at hh
    exact Or.inl ⟨hθ,hh⟩
  · exact Or.inr ⟨⟨h,ht'⟩,hθ⟩

theorem mass_fan_speed {γ : ℝ → E3} {T : ℝ}
    (h : ∀ r ∈ Icc 0 T, ContDiffAt ℝ 1 γ r ∧ (∀ᶠ u in 𝓝 r, γ u ∈ S) ∧ ‖deriv γ r‖ = 1) :
    MapsTo γ (Icc 0 T) S ∧ LipschitzOnWith 1 γ (Icc 0 T) := by
  refine ⟨fun _ hr => (h _ hr).2.1.self_of_nhds,?_⟩
  refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := deriv γ) ?_ ?_
  · exact fun r hr => ((h r hr).1.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt
  · intro r hr
    change ‖deriv γ r‖ ≤ 1
    exact (h r hr).2.2.le

end RemovableSingularityLean.OneSidedCurvature
