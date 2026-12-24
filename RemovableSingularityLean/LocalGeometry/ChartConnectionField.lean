/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.LocalGeometry.ChartConnection
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth

/-!
# The Levi-Civita connection in a smooth chart

§2. Transport coordinate fields along the inverse chart.
The Koszul identity on constant coordinate fields recovers the coefficients
of the chart metric. Metric compatibility then gives the full formula.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter VectorField
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace

local notation "I₃" => 𝓘(ℝ, E3)

private theorem mdifferentiableAt_model_field {V : E3 → E3} {y : E3}
    (hV : DifferentiableAt ℝ V y) :
    MDifferentiableAt I₃ (I₃).tangent (fun x => (⟨x, V x⟩ : TangentBundle I₃ E3)) y := by
  erw [mdifferentiableAt_section]
  convert! hV.mdifferentiableAt with z
  simp

private theorem mlieBracket_const (u v : E3) :
    mlieBracket I₃ (fun _ : E3 => u) (fun _ => v) = 0 := by
  erw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  change lieBracket ℝ (fun _ : E3 => u) (fun _ => v) = (0 : E3 → E3)
  funext x
  simp [lieBracket]

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]

/-- Pull a field of coordinate vectors back to the manifold. -/
@[expose] noncomputable def chartField (e : OpenPartialHomeomorph N E3) (V : E3 → E3) :
    (x : N) → TangentSpace I₃ x :=
  mpullback I₃ I₃ e V

variable {e : OpenPartialHomeomorph N E3}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)

include he hs

theorem chartField_apply {y : E3} (hy : y ∈ e.target) (V : E3 → E3) :
    chartField e V (e.symm y) = chartLift e y (V y) := by
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  have hi : (mfderiv I₃ I₃ e (e.symm y)).IsInvertible := ⟨hd.mfderiv (e.map_target hy), rfl⟩
  apply hd.mfderiv_injective (e.map_target hy)
  erw [chartField, mpullback_apply, hi.self_apply_inverse]
  exact (congrArg V (e.right_inv hy)).trans (DFunLike.congr_fun (hd.comp_symm_deriv hy) (V y)).symm

variable [IsManifold I₃ ∞ N]

theorem mdifferentiableAt_chartField {y : E3} (hy : y ∈ e.target) {V : E3 → E3}
    (hV : DifferentiableAt ℝ V y) :
    MDifferentiableAt I₃ (I₃).tangent (T% (chartField e V)) (e.symm y) := by
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  have hi : (mfderiv I₃ I₃ e (e.symm y)).IsInvertible := ⟨hd.mfderiv (e.map_target hy), rfl⟩
  have hV' : DifferentiableAt ℝ V (e (e.symm y)) := by rwa [e.right_inv hy]
  exact (mdifferentiableAt_model_field hV').mpullback_vectorField
    (he.contMDiffAt (e.open_source.mem_nhds (e.map_target hy))) hi (by simp)

omit hs in
theorem mlieBracket_chartField_const {y : E3} (hy : y ∈ e.target) (u v : E3) :
    mlieBracket I₃ (chartField e (fun _ => u)) (chartField e (fun _ => v)) (e.symm y) = 0 := by
  have hu := mdifferentiableAt_model_field (differentiableAt_const (𝕜 := ℝ)
    (x := e (e.symm y)) u)
  have hv := mdifferentiableAt_model_field (differentiableAt_const (𝕜 := ℝ)
    (x := e (e.symm y)) v)
  have hef := he.contMDiffAt (e.open_source.mem_nhds (e.map_target hy))
  let : IsManifold I₃ (minSmoothness ℝ 2) N := by simp; infer_instance
  unfold chartField
  erw [← mpullback_mlieBracket hu hv hef (by simp), mlieBracket_const, mpullback_zero]
  rfl

variable [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- Directional derivative in the chart of the pairing with a constant coordinate field. -/
theorem mvfderiv_inner_chartField {y : E3} (hy : y ∈ e.target)
    {V : E3 → E3} (hV : DifferentiableAt ℝ V y) (u w : E3) :
    mvfderiv I₃ (fun x => ⟪chartField e V x, chartField e (fun _ => w) x⟫)
      (e.symm y) (chartLift e y u) =
    ⟪chartMetric e y (fderiv ℝ V y u) + fderiv ℝ (chartMetric e) y u (V y), w⟫ := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  let g (x : N) := ⟪chartField e V x, chartField e (fun _ => w) x⟫
  have hg : MDifferentiableAt I₃ 𝓘(ℝ, ℝ) g (e.symm y) :=
    MDifferentiableAt.inner_bundle (b := id) (v := chartField e V)
      (w := chartField e (fun _ => w)) (mdifferentiableAt_chartField he hs hy hV)
      (mdifferentiableAt_chartField he hs hy (differentiableAt_const w))
  have hf := (hs.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply y hg hf u
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (g ∘ e.symm) y u = mvfderiv I₃ g (e.symm y) (chartLift e y u) at hc
  have heq : g ∘ e.symm =ᶠ[𝓝 y] (innerSL ℝ w) ∘ (fun z => chartMetric e z (V z)) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    dsimp only [Function.comp_apply, g]
    rw [chartField_apply he hs hz, chartField_apply he hs hz, innerSL_apply_apply,
      real_inner_comm _ w, inner_chartMetric]
  have hmet := (contDiffAt_chartMetric hs hy).differentiableAt (by decide)
  have hd := (innerSL ℝ w).hasFDerivAt.comp y (hmet.hasFDerivAt.clm_apply hV.hasFDerivAt)
  apply hc.symm.trans
  rw [heq.fderiv_eq, hd.fderiv]
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm _ w]
  rfl

private theorem mvfderiv_inner_chartField_const {y : E3} (hy : y ∈ e.target)
    (u v w : E3) :
    mvfderiv I₃ (fun x => ⟪chartField e (fun _ => v) x, chartField e (fun _ => w) x⟫)
      (e.symm y) (chartLift e y u) = ⟪fderiv ℝ (chartMetric e) y u v, w⟫ := by
  rw [mvfderiv_inner_chartField he hs hy (differentiableAt_const v)]
  simp

open CovariantDerivative

/-- On constant coordinate vector fields the Levi-Civita connection is exactly
the bilinear map of Christoffel symbols lifted back through the chart. -/
theorem leviCivita_chartField_const {y : E3} (hy : y ∈ e.target) (u v : E3) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    leviCivitaConnection I₃ N (chartField e (fun _ => v)) (e.symm y) (chartLift e y u) =
      chartLift e y (chartConnection e y u v) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  apply ext_inner_right ℝ
  intro t
  obtain ⟨w, rfl⟩ := (chartLift_bijective he hs hy).2 t
  have hd (a : E3) := mdifferentiableAt_chartField he hs hy (differentiableAt_const a)
  have hk := leviCivitaConnection_apply_inner I₃ (hd u) (hd v) (hd w)
  dsimp only at hk
  simp only [mlieBracket_chartField_const he hy, inner_zero_right, sub_zero, add_zero,
    chartField_apply he hs hy, mvfderiv_inner_chartField_const he hs hy] at hk
  exact hk.trans (inner_chartConnection he hs hy u v w).symm

/-- The pulled-back Levi-Civita derivative differs from the ordinary derivative
by the chart connection evaluated on the direction and the field value. -/
theorem leviCivita_chartField {y : E3} (hy : y ∈ e.target)
    {V : E3 → E3} (hV : DifferentiableAt ℝ V y) (u : E3) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    leviCivitaConnection I₃ N (chartField e V) (e.symm y) (chartLift e y u) =
      chartLift e y (fderiv ℝ V y u + chartConnection e y u (V y)) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  apply ext_inner_right ℝ
  intro t
  obtain ⟨w, rfl⟩ := (chartLift_bijective he hs hy).2 t
  have hw := mdifferentiableAt_chartField he hs hy (differentiableAt_const w)
  have hc := isMetricCompatible_leviCivitaConnection I₃ (M := N)
  have h := hc.mvfderiv_inner_eq (chartField e (fun _ => u))
    (mdifferentiableAt_chartField he hs hy hV) hw
  have h₀ := hc.mvfderiv_inner_eq (chartField e (fun _ => u))
    (mdifferentiableAt_chartField he hs hy (differentiableAt_const (V y))) hw
  dsimp only at h h₀
  simp only [chartField_apply he hs hy] at h h₀
  rw [mvfderiv_inner_chartField he hs hy hV, inner_add_left, inner_chartMetric] at h
  rw [mvfderiv_inner_chartField_const he hs hy, leviCivita_chartField_const he hs hy] at h₀
  rw [h₀, ← add_assoc] at h
  rw [map_add, inner_add_left]
  exact (add_right_cancel h).symm

omit he hs in
/-- Uniform tensor estimate for the difference between the two connections
on a compact subset of any smooth chart. -/
theorem chart_connection_difference_bound
    (hatlas : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ k, ∀ V : E3 → E3, DifferentiableAt ℝ V y → ∀ u : E3,
      ‖(chartLift e y).inverse
        (leviCivitaConnection I₃ N (chartField e V) (e.symm y) (chartLift e y u)) -
        fderiv ℝ V y u‖ ≤ C * ‖u‖ * ‖V y‖ := by
  have he := contMDiffOn_of_mem_maximalAtlas hatlas
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hatlas
  obtain ⟨C, hC, hbound⟩ := chartConnection_bound he hs hk hsub
  refine ⟨C, hC, ?_⟩
  intro y hy V hV u
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  have hi : (chartLift e y).IsInvertible := ⟨hd.symm.mfderiv (hsub hy), rfl⟩
  rw [leviCivita_chartField he hs (hsub hy) hV, hi.inverse_apply_self, add_sub_cancel_left]
  exact (chartConnection e y).le_of_opNorm₂_le_of_le (hbound y hy) le_rfl le_rfl

end RemovableSingularityLean.LocalGeometry

end
