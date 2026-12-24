/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowAngle
public import RemovableSingularityLean.OneSidedCurvature.MassCell
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The unit geodesic fan at a genuine cell center

§4. Compact containment of the union of cells gives a
continuation region for all directions. The family realizes each
minimizer in the cell, with the single seam at angle π.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane

open scoped Real

local notation "Q" => ℝ × ℝ
local notation "State" => E3 × E3

variable {S U K C : Set E3} {rank : E3 → ℕ} {t d : ℝ} {z : E3} {F : Q → State}

/-- The initial angle derivative of velocity is the orthogonal unit
direction. Position and velocity continue jointly across the full cell. -/
theorem mass_cell_fan (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hc : C.Finite) (hz : z ∈ C) (hzs : z ∈ S)
    (hsub : ∀ w ∈ C, massCell S C rank t w ⊆ S ∩ K) (ht : 0 < t) :
    ∃ (a b : E3) (d : ℝ) (F : Q → State), 0 < d ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧
      MassFlowOn S F (Ioo (-d) (2 * t)) ∧
      (∀ θ, F (0, θ) = (z, rayDirection a b θ)) ∧
      (∀ θ, fderiv ℝ F (0, θ) (0, 1) = (0, rayTransverse a b θ)) ∧
      InjOn (rayDirection a b) (Ioc (-π) π) ∧
      ∀ T ∈ Ioo 0 (2 * t), ∀ γ : ℝ → E3, γ 0 = z →
        MapsTo γ (Icc 0 T) (massCell S C rank t z) → LipschitzOnWith 1 γ (Icc 0 T) →
        intrinsicEDist S z (γ T) = ENNReal.ofReal T →
        ∃ θ ∈ Ioc (-π) π, ∀ r ∈ Icc 0 T, γ r = (F (r, θ)).1 := by
  have hball (y) (hy : y ∈ S) (hd : intrinsicEDist S z y < ENNReal.ofReal (2 * t)) :
      y ∈ S ∩ K := by
    obtain ⟨w, hw, hmem⟩ :=
      massCell_cover hc hy hz ((intrinsicEDist_comm S y z).trans_lt hd) rank
    exact hsub w hw hmem
  have ht' : 0 < 2 * t := mul_pos zero_lt_two ht
  have hz' := hball z hzs ((intrinsicEDist_self hzs).trans_lt (ENNReal.ofReal_pos.mpr ht'))
  obtain ⟨a, b, ha, hb, hab, htan, _, hinj, hsurj⟩ := mass_angle_frame hs hp ho hzs
  have hv : ContDiff ℝ 1 (rayDirection a b) :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  obtain ⟨d, F, hd, h0, hF⟩ :=
    mass_flow_family hs hp ho (hp.isCompact_inter hk hku) inter_subset_left hz' hball hv
      (fun θ => ⟨(ray_orthonormal ha hb hab θ).1, htan θ⟩)
  refine ⟨a, b, d, F, hd, ha, hb, hab, hF, h0,
    hF.angle_initial ⟨neg_lt_zero.mpr hd, ht'⟩ h0, hinj, ?_⟩
  intro T hT γ hg hm hl he
  refine hF.match_minimizer hd hs hp ho hT (hm.mono_right (fun _ h => h.1)) hl
    (by rwa [hg]) ?_
  rw [hg]
  intro v hv htan
  obtain ⟨θ, hθ, rfl⟩ := hsurj v hv htan
  exact ⟨θ, hθ, h0 θ⟩

/-- The polar position alone gives the seam regularity and the radial
unit-speed data on the whole time interval, including time zero. -/
theorem MassFlowOn.position (h : MassFlowOn S F (Ioo (-d) (2 * t)))
    {r : ℝ} (hr : r ∈ Ioo (-d) (2 * t)) (θ : ℝ) :
    let P := fun q => (F q).1
    let γ := fun s => P (s, θ)
    ContDiffAt ℝ 1 P (r, θ) ∧ ContDiffAt ℝ 1 γ r ∧
      (∀ᶠ u in 𝓝 r, γ u ∈ S) ∧ HasDerivAt γ (F (r, θ)).2 r ∧
      ‖deriv γ r‖ = 1 ∧ fderiv ℝ P (r, θ) (1, 0) = (F (r, θ)).2 := by
  intro P γ
  obtain ⟨hu, hf⟩ := h r hr θ
  have hd : HasDerivAt γ (F (r, θ)).2 r := hu.2.2.1
  have hγ : ContDiffAt ℝ 1 (fun s => F (s, θ)) r :=
    hf.comp r (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨hf.fst, hγ.fst,
    (isOpen_Ioo.eventually_mem hr).mono fun _ hs => (h _ hs θ).1.1, hd,
    by rw [hd.deriv, hu.2.1], ?_⟩
  have hp : HasDerivAt (fun s => (s, θ)) (1, 0) r :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hP : HasFDerivAt P (fderiv ℝ P (r, θ)) (r, θ) :=
    (hf.fst.differentiableAt one_ne_zero).hasFDerivAt
  have hh := hP.comp_hasDerivAt_of_eq r hp rfl
  exact hh.unique hd

/-- Drop the seam for area computations. Any domain containing the
minimizing parameters away from the seam supplies the required coverage. -/
theorem mass_flow_seam {A : Set Q} {γ : ℝ → E3} {T : ℝ}
    (ht : T ∈ Ioo 0 (2 * t)) (he : intrinsicEDist S z (γ T) = ENNReal.ofReal T)
    (hmatch : ∃ θ ∈ Ioc (-π) π, ∀ r ∈ Icc 0 T, γ r = (F (r, θ)).1)
    (hA : ∀ r ∈ Ioo 0 (2 * t), ∀ θ ∈ Ioo (-π) π,
      intrinsicEDist S z (F (r, θ)).1 = ENNReal.ofReal r → (r, θ) ∈ A) :
    ∃ θ, ((T, θ) ∈ A ∨ θ = π) ∧ γ T = (F (T, θ)).1 := by
  obtain ⟨θ, hθ, hh⟩ := hmatch
  have h := hh _ (right_mem_Icc.mpr ht.1.le)
  refine ⟨θ, ?_, h⟩
  rcases hθ.2.eq_or_lt with heq | hlt
  · exact Or.inr heq
  · exact Or.inl (hA _ ht _ ⟨hθ.1, hlt⟩ (by rwa [← h]))

end RemovableSingularityLean.OneSidedCurvature
