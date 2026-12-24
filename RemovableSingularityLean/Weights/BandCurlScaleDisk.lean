/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightWeighted
import RemovableSingularityLean.OneSidedCurvature.NHTraceStationaryDisk
import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# A weak derivative for a scalar component of the physical field

§7. Apply the weak product rule on the actual disk.
The moving coefficient is Lipschitz. The frame and the reciprocal
height are continuously differentiable. The output uses the same
integrability exponent as the weak Hessian of the normal lift.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

variable {r : ℝ} {q : ℝ≥0∞}
local notation "U" => ball (0:Plane) r
local notation "K" => closedBall (0:Plane) r
local notation "μ" => volume.restrict U

theorem band_curl_scale_disk {E : Fin 2 → Plane → E3} {Q : E3 →L[ℝ] Plane}
    {H w a : Plane → ℝ} {B : Fin 2 → Fin 2 → Plane → ℝ} {L : Plane → Cov}
    (hp : 1 ≤ q) (hB : ∀ i j, nhWeakDisk r q (b j) (fun x => D H x (b i)) (B i j))
    (hE : ∀ i, ∀ x ∈ K, ContDiffAt ℝ 1 (E i) x)
    (hw : ∃ C, LipschitzOnWith C w K) (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ w x)
    (ha : ∀ x ∈ K, ContDiffAt ℝ 1 a x) (hL : ∀ x ∈ K, ContDiffAt ℝ 1 L x)
    (j : Fin 2) :
    ∃ g : Plane → ℝ, nhWeakDisk r q (b j)
      (fun x => L x ((w x * a x) • nhChartGradient Q E H x)) g := by
  obtain ⟨C,hC⟩ := hw
  let f := fun i x => (a x * L x (E i x)) * (w x * D H x (Q (E i x)))
  have ht (i : Fin 2) : ∃ g : Plane → ℝ, nhWeakDisk r q (b j) (f i) g := by
    have h := band_height_lip_mul hp (nh_trace_slope_disk hp hB hE Q i j) hC hd
    exact ⟨_,nh_weak_disk_mul hp h (fun x hx =>
      (ha x hx).mul ((hL x hx).clm_apply (hE i x hx)))⟩
  obtain ⟨g₀,h₀⟩ := ht 0
  obtain ⟨g₁,h₁⟩ := ht 1
  have he : (fun x => L x ((w x * a x) • nhChartGradient Q E H x)) =
      fun x => f 0 x + f 1 x := by
    funext x
    simp only [f,nhChartGradient,Fin.sum_univ_two,map_smul,map_add,smul_eq_mul]
    ring
  rw [he]
  exact ⟨_,nh_weak_disk_add hp h₀ h₁⟩

theorem band_curl_scale_disk_congr {f g h : Plane → ℝ} {v : Plane}
    (hf : nhWeakDisk r q v f g) (he : ∀ x ∈ K, h x = f x) :
    nhWeakDisk r q v h g := by
  refine ⟨hf.1.congr he,hf.2.1,?_⟩
  intro ψ hψ hs ht
  rw [hf.2.2 ψ hψ hs ht]
  exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_ball fun x hx =>
    congrArg (D ψ x v * ·) (he x (ball_subset_closedBall hx)).symm)

end RemovableSingularityLean.Weights
