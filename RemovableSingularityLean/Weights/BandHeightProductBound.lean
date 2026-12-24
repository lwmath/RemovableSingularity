/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightLabel
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport

/-!
# The same weak columns control the residual on the parameter disk

Transfer the surface null set by the inverse projection and restrict
the resulting estimate to the neighborhood of a fixed height germ.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {T : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}

local notation "U" => ball (0:Plane) (1/2)

theorem band_height_product_bound (hs : 0 < s) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    (h0 : u 0 = 0) (hd : ContDiffAt ℝ 1 h c)
    (he : ∀ᶠ z in 𝓝 (0:Plane), h (c + s • (i z + u z • n)) = s * H z)
    (W : Fin 2 → Fin 2 → Plane → ℝ) (ε : ℝ) (F : E3 → E3 → ℝ) :
    let Y := fun z => c + s • (i z + u z • n)
    let Q := i.toContinuousLinearMap.adjoint
    let E := nhGraphFrame i n u
    let g := nhChartGradient Q E H
    let B := fun x => s⁻¹ • nhHessianColumn Q E x (fun j => ⟪g x,E j x⟫)
      (nhSlopePartial Q E H W x)
    let ν := fun y => gapBaseNormal T y y
    let f := fun x j => E j x
    let A := fun y x j => gapTangentialShape T (gapBaseNormal T y) y (f x j)
    (∀ᵐ y ∂(surfaceMeasure E3).restrict (Y '' U),
      let x := s⁻¹ • Q (y-c)
      DifferentiableAt ℝ h y → (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) →
        |bandHeightResidual F y (ν y) (f x) (A y x) h (B x)| ≤
          ε / relativeCurvatureRadius T y ^ 2) →
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume.restrict (ball (0:Plane) r),
      h (Y x) = s * H x ∧
      |bandHeightResidual F (Y x) (ν (Y x)) (f x) (A (Y x) x) h (B x)| ≤
        ε / relativeCurvatureRadius T (Y x) ^ 2 := by
  intro Y Q E g B ν f A hres
  have hperp (v) : ⟪n,i v⟫ = 0 := (hi _).mpr ⟨v,rfl⟩
  have hc (x) (hx : x ∈ U) : ContDiffAt ℝ 2 Y x :=
    contDiffAt_const.add ((contDiffAt_const (c := s)).smul
      (nh_graph_diff hn hperp (hu.1 x (ball_subset_ball (by norm_num) hx))).1)
  obtain ⟨_,hqn,hqi⟩ := nh_graph_projection hperp
  have hq (x) (_ : x ∈ U) : (s⁻¹ • Q) (Y x - c) = x := by
    unfold Y Q
    rw [smul_apply,add_sub_cancel_left,map_smul,inv_smul_smul₀ hs.ne',map_add,hqi,
      map_smul,hqn,smul_zero,add_zero]
  have hres' := (higher_ae_image_iff hc hq _).mp hres
  have hy : Y 0 = c := by simp [Y,h0]
  have ht : Tendsto Y (𝓝 0) (𝓝 c) := by
    rw [← hy]
    exact (hc _ (mem_ball_self (by norm_num))).continuousAt.tendsto
  have hh : ∀ᶠ x in 𝓝 (0:Plane), x ∈ U ∧ DifferentiableAt ℝ h (Y x) ∧
      (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) := by
    filter_upwards [isOpen_ball.eventually_mem (mem_ball_self (show (0:ℝ) < 1/2 by norm_num)),
      ht.eventually (hd.eventually (by simp)),eventually_eventually_nhds.mpr he]
      with x hx hd' he' using ⟨hx,hd'.differentiableAt one_ne_zero,he'⟩
  obtain ⟨d,hd',hsub⟩ := Metric.mem_nhds_iff.mp hh
  filter_upwards [(eventually_lt_nhds hd').filter_mono nhdsWithin_le_nhds] with r hr
  have hsm : ball (0:Plane) r ⊆ U := fun _ hx => (hsub (ball_subset_ball hr.le hx)).1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsm hres',
    ae_restrict_mem measurableSet_ball] with x hx hx'
  obtain ⟨hx₀,h₁,h₂⟩ := hsub (ball_subset_ball hr.le hx')
  have hxq : s⁻¹ • Q (Y x - c) = x := hq x hx₀
  simp only [hxq] at hx
  exact ⟨h₂.self_of_nhds,hx h₁ h₂⟩

end RemovableSingularityLean.Weights
