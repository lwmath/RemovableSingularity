/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphFrameData
public import RemovableSingularityLean.LocalGeometry.GraphBounds
public import RemovableSingularityLean.LocalGeometry.FlowFrame


/-!
# Jacobi maps in position and velocity coordinates

§2. The Jacobi map is constructed from the transported frame
and the solution operator in that frame. Bound it on a common compact
region without differentiating the connection or assuming a flow derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

local notation "Op" => E × E →L[ℝ] E × E
variable {u : E → ℝ} {T C : ℝ} {z : ℝ → E × E} {P : ℝ → E →L[ℝ] E}
  {Z : ℝ → E × E →L[ℝ] E × E} {U K L : Set E}
local notation "I" => Icc (-T) T

/-- Explicit initial data and both scalar-time equations of the model Jacobi pair. -/
@[expose] def IsGraphJacobi (u : E → ℝ) (z : ℝ → E × E) (P : ℝ → E →L[ℝ] E)
    (Z : ℝ → Op) (T : ℝ) : Prop :=
  Z 0 = graphToFrame u (z 0) (P 0) ∧
  (∀ w, ∀ t ∈ Icc (-T) T, HasDerivAt (fun r => (Z r w).1) (Z t w).2 t) ∧
  (∀ w, ∀ t ∈ Icc (-T) T, HasDerivAt (fun r => (Z r w).2)
    (-(graphCurvatureMatrix u (z t) (P t)) (Z t w).1) t)

/-- Return to position and velocity coordinates at the terminal time. -/
@[expose] noncomputable def graphVariation (u : E → ℝ) (z : ℝ → E × E)
    (P : ℝ → E →L[ℝ] E) (Z : ℝ → Op) (t : ℝ) : Op :=
  (graphFromFrame u (z t) (P t)).comp (Z t)

theorem exists_graph_variation (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hT : 0 ≤ T) (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) :
    ∃ (P : ℝ → E →L[ℝ] E) (Z : ℝ → Op), IsGraphParallel u z P T ∧
      IsGraphJacobi u z P Z T ∧ graphVariation u z P Z 0 = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨P, X, Y, hP, _, hi, hid, hx, hy⟩ := exists_graph_frame_data ho hu hT hz hm
  exact ⟨P, fun t => (X t).prod (Y t), hP, ⟨ContinuousLinearMap.ext hi, hx, hy⟩,
    ContinuousLinearMap.ext hid⟩

theorem graph_variation_bounds (hC : 1 ≤ C) (h : GraphBounds C K L u)
    (hm : MapsTo z I (K ×ˢ L)) (hp : ∀ t ∈ I, ‖P t‖ ≤ 1) (hj : IsGraphJacobi u z P Z T)
    {t : ℝ} (ht : t ∈ I) :
    ‖graphCurvatureMatrix u (z t) (P t)‖ ≤ C ∧ ‖graphFromFrame u (z t) (P t)‖ ≤ C ∧
    (∀ v, ‖v‖ = 1 → ‖Z 0 v‖ ≤ C) ∧ (∀ v, ‖v‖ = 1 → ‖Z t v‖ ≤ C * Real.exp (C * T)) ∧
    ‖graphVariation u z P Z t‖ ≤ C * (C * Real.exp (C * T)) := by
  have hC₀ := zero_le_one.trans hC
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hT, hT⟩
  have hi : ‖Z 0‖ ≤ C := hj.1 ▸ (h _ (hm h0) _ (hp 0 h0)).2.2.1
  have hv (v : E × E) (hv : ‖v‖ = 1) : ‖Z 0 v‖ ≤ C :=
    ((Z 0).le_opNorm v).trans (by rwa [hv, mul_one])
  have ha (s : ℝ) (hs : s ∈ I) : ‖graphCurvatureMatrix u (z s) (P s)‖ ≤ C :=
    (h _ (hm hs) _ (hp s hs)).2.2.2.2
  have hq : ‖graphFromFrame u (z t) (P t)‖ ≤ C := (h _ (hm ht) _ (hp t ht)).2.2.2.1
  refine ⟨ha t ht, hq, hv, ?_, ?_⟩
  · intro v h1
    exact (norm_jacobi_pair_le hC ha (hj.2.1 v) (hj.2.2 v) (hv v h1) ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hC₀)) hC₀)
  · refine norm_le_of_jacobi_coordinates hC hC₀ hC₀ ht hq ha ?_
    exact fun v h1 => ⟨_, _, hj.2.1 v, hj.2.2 v, hv v h1, rfl⟩

end RemovableSingularityLean.LocalGeometry
