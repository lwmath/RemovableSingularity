/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOShapeApplication
public import RemovableSingularityLean.LocalGeometry.JODriftFlux
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Divergence form on actual tangent graphs

§2. Along the two coordinate curves through a horizontal
graph point, take the trace of the derivative of the ambient flux.
The speed is extended constantly in the vertical direction. Its
surface gradient is obtained by orthogonal projection.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
variable {f U : E3 → ℝ} {e : Fin 2 → E3}

/-- Orthogonal projection of the gradient of the vertical extension. -/
@[expose] noncomputable def joSurfaceGrad (n : E3) (f U : E3 → ℝ) (y : E3) : E3 :=
  let N := joGraphN n f y
  gradient U y - ⟪N, gradient U y⟫ • N

/-- Characterization by tangency and by the differential on lifted
horizontal directions. -/
theorem jo_surface_gradient (hn : ‖n‖ = 1) {y : E3}
    (hf : ⟪n, gradient f y⟫ = 0) (hU : ⟪n, gradient U y⟫ = 0) :
    ⟪joGraphN n f y, joSurfaceGrad n f U y⟫ = 0 ∧
      ∀ v, ⟪n, v⟫ = 0 → ⟪joSurfaceGrad n f U y, v + D f y v • n⟫ = D U y v := by
  obtain ⟨hu, ht⟩ := jo_graph_normal hn hf
  constructor
  · simp [joSurfaceGrad, inner_sub_right, real_inner_smul_right, hu]
  · intro v hv
    rw [joSurfaceGrad, inner_sub_left, real_inner_smul_left, ht _ hv, mul_zero,
      sub_zero, inner_add_right, real_inner_smul_right, real_inner_comm n, hU,
      mul_zero, add_zero, inner_gradient_left]

private theorem jo_dgraph (hf : ContDiffAt ℝ 2 f 0) (hn : ‖n‖ = 1)
    (h0 : gradient f 0 = 0) :
    joGraphN n f 0 = n ∧ DifferentiableAt ℝ (joGraphN n f) 0 := by
  have hw : DifferentiableAt ℝ (fun y => n - gradient f y) 0 :=
    (jo_grad_contdiff hf).differentiableAt one_ne_zero |>.const_sub n
  have hne : n - gradient f 0 ≠ 0 := by
    rw [h0, sub_zero]
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  exact ⟨by simp [joGraphN, NormedSpace.normalize, h0, hn],
    ((hw.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hw⟩

/-- Intrinsic divergence in the orthonormal basis at the center. -/
theorem jo_graph_divergence
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hf : ContDiffAt ℝ 2 f 0) (hU : ContDiffAt ℝ 2 U 0)
    (hx : f 0 = 0) (h0 : gradient f 0 = 0)
    (hUt : ∀ᶠ y in 𝓝 (0 : E3), ⟪n, gradient U y⟫ = 0) :
    let Z := fun i (s : ℝ) => (x + s • e i + f (s • e i) • n, joGraphN n f (s • e i))
    (∑ i, ⟪e i, deriv (fun s => joFlux F (Z i s) (joSurfaceGrad n f U (s • e i))) 0⟫) =
      joDiv F (x,n) e (joGraphColumns n e f) (gradient U 0)
        (fun i => D (gradient U) 0 (e i)) := by
  intro Z
  obtain ⟨hn₀, hd⟩ := jo_dgraph hf hn h0
  let c := fun z => ⟪joGraphN n f z, gradient U z⟫
  have hc : DifferentiableAt ℝ c 0 :=
    hd.inner ℝ ((jo_grad_contdiff hU).differentiableAt one_ne_zero)
  have hc₀ : c 0 = 0 := by unfold c; rw [hn₀, hUt.self_of_nhds]
  have hline (i) : HasDerivAt (fun s : ℝ => s • e i) (e i) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (e i)
  have hN (i) : HasDerivAt (fun s : ℝ => joGraphN n f (s • e i))
      (joGraphColumns n e f i) 0 := by
    simpa [joGraphColumns, ht, Function.comp_def] using
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline i) (by simp)
  refine jo_flux_div hg hh.self_of_nhds (Z := Z)
    (V := fun i s => joSurfaceGrad n f U (s • e i)) (c := fun i => -D c 0 (e i))
    (fun i => by simp [Z, hx, hn₀]) (fun i => by simp [joSurfaceGrad, hn₀, hUt.self_of_nhds])
    (fun i => ?_) (fun i => ?_)
  · have h := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hline i) (by simp)
    have hz := (((hline i).const_add x).add (h.smul_const n)).prodMk (hN i)
    simpa [Z, Function.comp_def, ← inner_gradient_left, h0] using! hz
  · have h := hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline i) (by simp)
    have h' := ((jo_grad_contdiff hU).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (hline i) (by simp)
    change HasDerivAt (fun s : ℝ => gradient U (s • e i) -
      c (s • e i) • joGraphN n f (s • e i)) _ _
    simpa [Function.comp_def, hn₀, hc₀, sub_eq_add_neg] using! h'.sub (h.smul (hN i))

end RemovableSingularityLean.LocalGeometry
