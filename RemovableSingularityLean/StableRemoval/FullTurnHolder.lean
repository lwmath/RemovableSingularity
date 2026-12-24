/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnSlope
import RemovableSingularityLean.RemovalCriteria.WhiteDecay
import RemovableSingularityLean.RemovalCriteria.WhiteEquation
import RemovableSingularityLean.RemovalCriteria.WhiteHessian
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The terminal comparison at the curvature scale

§7. Apply the C² Hölder modulus with exponent 1/2 on
the actual stationary graph centered at the return. The horizontal
tangent identifies the central Hessian bound with the central
curvature in the rescaled metric.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "D" => fderiv ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "R" => (1/256 : ℝ)
local notation "U" => ball (0 : E3) 1

private theorem full_turn_center_hessian {S : Set E3} {p n : E3}
    {i : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ} {t : ℝ}
    (hs : embedded_surface S) (ht : 0 < t)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : v 0 = 0) (hd : D v 0 = 0) (hc : ContDiffAt ℝ 2 v 0)
    (hX : ∀ᶠ z in 𝓝 0, p + t • (i z + v z • n) ∈ S) :
    ‖D (D v) 0‖ ≤ t * gapBaseCurvature S p := by
  let T := (fun z : E3 => p + t • z) ⁻¹' S
  let g := fun z => i z + v z • n
  have hX' : ∀ᶠ z in 𝓝 0, g z ∈ T := hX
  have hK : gapBaseCurvature T (g 0) = t * gapBaseCurvature S p := by
    refine (gapBaseCurvature_dilation ht hs hX.self_of_nhds).trans ?_
    simp only [map_zero,hv,zero_smul,add_zero,smul_zero]
  rw [← hK]
  have hpos := gapBaseCurvature_nonneg T (g 0)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hpos fun u hu => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hpos fun w hw => ?_
  rw [Real.norm_eq_abs]
  have h := white_hessian_le_with_slope (embedded_surface_dilation ht hs) hn hi hc
    (show ‖D v 0‖ ≤ 0 by rw [hd,norm_zero]) hX' hu hw
  simpa only [add_zero,one_pow,one_mul] using h

/-- The constant is uniform over the chosen terminal disks.
The distance input may vanish. -/
theorem full_turn_terminal_modulus {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → L ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S K : Set E3} {N : E3 → E3} {p q : E3} {t d : ℝ},
      embedded_surface S → stationary F S (U \ {0}) →
      ContinuousOn N S → (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
      p ∈ S → q ∈ S → ‖p‖ < 1/4 → 0 < t → t < 1/4 →
      IsCompact K → K ⊆ S →
      (∀ z ∈ S, intrinsicEDist S p z < E t → z ∈ K ∧ t * gapBaseCurvature S z ≤ 1) →
      0 ≤ d → d < t/512 → intrinsicEDist S p q ≤ E d → ‖N p-N q‖ ≤ 1 →
      ‖N p - N q‖ ≤ 2*(d * gapBaseCurvature S p + C*(d/t)*Real.sqrt (d/t)) := by
  obtain ⟨C,hC,hmod⟩ := white_interior_modulus hL hh hf hell R
    (by constructor <;> norm_num)
  refine ⟨C,hC,?_⟩
  intro S K N p q t d hs hstat hc hn hp hq hr ht ht' hk hks hball hd hd' hne hclose
  obtain ⟨i,u,hu⟩ := exists_uniform_tangent_disk hs hp hk hks ht
    (ht'.le.trans (by norm_num)) zero_le_one (fun z hz h => (hball z hz h).1)
    (fun z hz h => (hball z hz h).2)
  let n := gapBaseNormal S p p
  obtain ⟨v,a,hn',hi,hv,hd₀,ha,hda,hq',hG⟩ := full_turn_disk ht hu hq hd hd' hne
  let g := fun y => i y + v y • n
  let X := fun y => p + t • g y
  have hnear (y) (hy : y ∈ ball (0:Plane) R) : ∀ᶠ z in 𝓝 y, X z ∈ S :=
    (isOpen_ball.eventually_mem hy).mono fun z hz => (hG z hz).2.2.2.1
  have hH := hmod p t hr ht ht' n i v hn' hi hv hd₀ (by
    intro y hy
    obtain ⟨h₁,h₂,h₃,_,h₄,h₅,h₆⟩ := hG y hy
    refine ⟨h₁,h₂,h₃,?_,?_⟩
    · intro u w hu hw
      have hh := ((D (D v) y u).le_of_opNorm_le ((D (D v) y).le_of_opNorm_le h₆ u) w)
      rwa [Real.norm_eq_abs,hu,hw,mul_one,mul_one] at hh
    · have hpos : X y ∈ U := by
        refine mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt ?_)
        rw [norm_smul_of_nonneg ht.le]
        linarith only [hr,ht',mul_le_of_le_one_right ht.le h₃]
      exact white_scalar_equation hL hb hh (fun y hy z hz => (hf y hy z hz).of_le
        (by norm_num)) hs hstat ht hn' hi h₁ hpos (hnear _ hy) h₄ h₅)
  have h₀ : (0:Plane) ∈ ball 0 R := mem_ball_self (by norm_num)
  have hB := full_turn_center_hessian hs ht hn' hi hv hd₀ (hG 0 h₀).1 (hnear 0 h₀)
  have hb' := full_turn_slope_bound hC hB hd₀ ha (fun y hy => (hG y hy).1) hH
  have ha' := ball_subset_ball (by norm_num : R/2 ≤ R) ha
  have hN := full_turn_graph_slope hs hc hn hp ht rfl hn' hi (hG a ha').1 (hnear a ha') hq' hclose
  have h₁ : ‖a‖ ≤ d/t := (le_div_iff₀' ht).mpr hda
  have h₂ := mul_le_mul_of_nonneg_right hda (gapBaseCurvature_nonneg S p)
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC) (Real.sqrt_le_sqrt h₁)
    (Real.sqrt_nonneg _) (by positivity)
  linarith only [hN,hb',h₂,h₃]

end RemovableSingularityLean.StableRemoval
