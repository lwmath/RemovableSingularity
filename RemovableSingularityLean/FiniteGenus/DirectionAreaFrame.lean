/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaTotal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.NormNum
import RemovableSingularityLean.FiniteGenus.Tangencies

/-!
# Squared curvature and changes of frame

The sum in the angular Jacobian estimate is the squared Hilbert–Schmidt
norm of the derivative of the unit normal on the tangent plane. Computing
it on the three projected ambient coordinate vectors removes the choice
of graph and tangent frame.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {x n : E3} {φ ν : Plane → E3} {d : E3 → E3}

private theorem normal_chart.entry_sq (h : normal_chart S x n φ)
    (hu : ‖ν 0‖ = 1) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0)
    (b : Frame) (i j : Fin 2) :
    normalMatrix φ ν b i j ^ 2 = ‖fderiv ℝ (fderiv ℝ φ) 0 (b i) (b j)‖ ^ 2 := by
  have h' : normal_chart S x (ν 0) φ := by
    rcases h.unit_normal_sign hu ht.self_of_nhds with he | he
    · rwa [he]
    · rw [he]
      exact h.neg
  rw [h'.shape_identity rfl hd ht, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg, sq_abs]
  rfl

private theorem normal_chart.sum_sq (h : normal_chart S x n φ)
    (b : Frame) {w : E3} (hw : ⟪n, w⟫ = 0) :
    ∑ i, ⟪w, fderiv ℝ φ 0 (b i)⟫ ^ 2 = ‖w‖ ^ 2 := by
  obtain ⟨i, hi, he⟩ := h.2.2.2.2.2.1
  obtain ⟨v, rfl⟩ := (he _).mp hw
  simp_rw [hi, i.inner_map_map, b.sum_sq_inner_left, i.norm_map]

private theorem normal_chart.sum_projected (h : normal_chart S x n φ)
    (b : Frame) (D : E3 →L[ℝ] E3) (hD : D n = 0) :
    ∑ j, ‖D (b₃ j)‖ ^ 2 = ∑ i, ‖D (fderiv ℝ φ 0 (b i))‖ ^ 2 := by
  have he (w : E3) :
      ∑ j, ⟪D (b₃ j), w⟫ ^ 2 = ∑ i, ⟪D (fderiv ℝ φ 0 (b i)), w⟫ ^ 2 := by
    have ht : ⟪n, D.adjoint w⟫ = 0 := by rw [D.adjoint_inner_right, hD, inner_zero_left]
    simp_rw [real_inner_comm w, ← D.adjoint_inner_left, (b₃).sum_sq_inner_left,
      h.sum_sq b ht]
  simp_rw [← (b₃).sum_sq_inner_left]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin 2)]
  exact Finset.sum_congr rfl fun j _ => he (b₃ j)

/-- Compute squared curvature on projected coordinate vectors using any
representative of the derivative of the ambient normal along the graph.
In particular the derivative can be taken relative to the surface. -/
theorem normal_chart.sum_normalMatrix_sq (h : normal_chart S x n φ)
    (hu : ‖ν 0‖ = 1) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0)
    (hm : ∀ᶠ a in 𝓝 0, ‖d (φ a)‖ = 1 ∧ ∀ v, ⟪d (φ a), fderiv ℝ φ a v⟫ = 0)
    {D : E3 →L[ℝ] E3} (hD : HasFDerivWithinAt d D S x) (b : Frame) :
    ∑ i, ∑ j, normalMatrix φ ν b i j ^ 2 =
      ∑ j, ‖D (b₃ j - ⟪d x, b₃ j⟫ • d x)‖ ^ 2 := by
  have hφ := (h.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
  have he := hD.comp_hasFDerivAt_of_eq 0 hφ h.2.2.2.1 h.2.1.symm
  have h1 : ‖d x‖ = 1 := h.2.1 ▸ hm.self_of_nhds.1
  have h' : normal_chart S x (d x) φ := by
    have hp : ∀ v, ⟪d x, fderiv ℝ φ 0 v⟫ = 0 := h.2.1 ▸ hm.self_of_nhds.2
    rcases h.unit_normal_sign h1 hp with hy | hy
    · rwa [hy]
    · rw [hy]
      exact h.neg
  let L := D.comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (d x)).smulRight (d x))
  have hl (v) : L v = D (v - ⟪d x, v⟫ • d x) := rfl
  have hz : L (d x) = 0 := by
    rw [hl, real_inner_self_eq_norm_sq, h1, one_pow, one_smul, sub_self, map_zero]
  change _ = ∑ j, ‖L (b₃ j)‖ ^ 2
  rw [h'.sum_projected b L hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hperp : ⟪d x, fderiv ℝ φ 0 (b i)⟫ = 0 := h.2.1 ▸ hm.self_of_nhds.2 (b i)
  have he' : L (fderiv ℝ φ 0 (b i)) = fderiv ℝ (d ∘ φ) 0 (b i) := by
    rw [hl, hperp, zero_smul, sub_zero, he.fderiv]
    rfl
  have ht' : ⟪d x, fderiv ℝ (d ∘ φ) 0 (b i)⟫ = 0 :=
    h.2.1 ▸ derivative_unit_orthogonal he.differentiableAt (hm.mono fun _ hy => hy.1) (b i)
  rw [he', ← h'.sum_sq b ht']
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (h.entry_sq hu hd ht b i j).trans
    (h.entry_sq (ν := d ∘ φ) hm.self_of_nhds.1 he.differentiableAt (hm.mono fun _ hy => hy.2)
      b i j).symm

variable {f : E3 → ℝ}

private theorem equation_normal (hf : defines_surface_at 2 f S x) :
    let d := NormedSpace.normalize ∘ gradient f
    ContDiffAt ℝ 1 d x ∧ ∀ᶠ y in 𝓝 x, ∀ m ψ, normal_chart S y m ψ →
      ∀ᶠ a in 𝓝 0, ‖d (ψ a)‖ = 1 ∧ ∀ v, ⟪d (ψ a), fderiv ℝ ψ a v⟫ = 0 := by
  intro d
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  have hg : ContDiffAt ℝ 1 (gradient f) x :=
    (InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp x
      (hc.fderiv_right (m := 1) (by norm_num))
  have hn : gradient f x ≠ 0 := by
    intro hz
    exact (strict_surface_equation hf).2 (ContinuousLinearMap.ext fun v => by
      rw [← inner_gradient_left, hz, inner_zero_left, zero_apply])
  refine ⟨(((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id).comp x hg, ?_⟩
  have hnear := (hg.continuousAt.eventually_ne hn).and
    ((hc.eventually (by norm_num)).and hf.2.2)
  filter_upwards [hnear.eventually_nhds] with y hy m ψ hψ
  have hl : Tendsto ψ (𝓝 0) (𝓝 y) := hψ.2.1 ▸ hψ.2.2.1.continuousAt
  have hnψ := hl.eventually hy
  have he : f ∘ ψ =ᶠ[𝓝 0] fun _ => 0 :=
    (hnψ.and hψ.2.2.2.1).mono fun _ hz => hz.1.2.2.mp hz.2
  filter_upwards [he.fderiv (𝕜 := ℝ), hnψ, hψ.2.2.1.eventually (by norm_num)] with a ha ha' hda
  refine ⟨norm_normalize ha'.1, fun v => ?_⟩
  rw [fderiv_comp _ (ha'.2.1.differentiableAt (by norm_num))
    (hda.differentiableAt (by norm_num)), fderiv_const_apply] at ha
  have hz : fderiv ℝ f (ψ a) (fderiv ℝ ψ a v) = 0 := DFunLike.congr_fun ha v
  change ⟪‖gradient f (ψ a)‖⁻¹ • gradient f (ψ a), fderiv ℝ ψ a v⟫ = 0
  rw [real_inner_smul_left, inner_gradient_left, hz, mul_zero]

/-- At the center, one can change both the choice of local normal and the
orthonormal graph coordinates, including the sign of the graph normal. -/
theorem normal_chart.sum_normalMatrix_sq_eq {m : E3} {ψ μ : Plane → E3}
    (h : normal_chart S x n φ) (h' : normal_chart S x m ψ) (hs : embedded_surface S)
    (hu : ‖ν 0‖ = 1) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0)
    (hu' : ‖μ 0‖ = 1) (hd' : DifferentiableAt ℝ μ 0)
    (ht' : ∀ᶠ a in 𝓝 0, ∀ v, ⟪μ a, fderiv ℝ ψ a v⟫ = 0)
    (b b' : Frame) :
    ∑ i, ∑ j, normalMatrix φ ν b i j ^ 2 = ∑ i, ∑ j, normalMatrix ψ μ b' i j ^ 2 := by
  obtain ⟨f, hf⟩ := hs x (h.2.1 ▸ h.2.2.2.1.self_of_nhds)
  obtain ⟨hc, hm⟩ := equation_normal hf
  have he := (hc.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt (s := S)
  exact (h.sum_normalMatrix_sq hu hd ht (hm.self_of_nhds n φ h) he b).trans
    (h'.sum_normalMatrix_sq hu' hd' ht' (hm.self_of_nhds m ψ h') he b').symm

/-- Any regular defining equation gives the same squared norm, even when
the chosen differential of the normal is only a relative derivative. -/
theorem normal_chart.sum_normalMatrix_sq_of_equation (h : normal_chart S x n φ)
    (hu : ‖ν 0‖ = 1) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0)
    (hf : defines_surface_at 2 f S x) (b : Frame) :
    let d := NormedSpace.normalize ∘ gradient f
    ∑ i, ∑ j, normalMatrix φ ν b i j ^ 2 =
      ∑ j, ‖fderivWithin ℝ d S x (b₃ j - ⟪d x, b₃ j⟫ • d x)‖ ^ 2 := by
  obtain ⟨hc, hm⟩ := equation_normal hf
  exact h.sum_normalMatrix_sq hu hd ht (hm.self_of_nhds n φ h)
    (hc.differentiableAt one_ne_zero).differentiableWithinAt.hasFDerivWithinAt b

private theorem normal_term_continuous (v : E3) (hd : ContDiffAt ℝ 1 d x) :
    ContinuousAt (fun z => ‖fderiv ℝ d z (v - ⟪d z, v⟫ • d z)‖ ^ 2) x := by
  have hc : ContinuousAt d x := hd.continuousAt
  have hD : ContinuousAt (fderiv ℝ d) x := hd.continuousAt_fderiv one_ne_zero
  have hv : ContinuousAt (fun _ : E3 => v) x := continuousAt_const
  have hi : ContinuousAt (fun z => ⟪d z, v⟫) x := hc.inner hv
  have hp : ContinuousAt (fun z => v - ⟪d z, v⟫ • d z) x := hv.sub (hi.smul hc)
  have he : ContinuousAt (fun z => fderiv ℝ d z (v - ⟪d z, v⟫ • d z)) x :=
    hD.clm_apply hp
  exact he.norm.pow 2

/-- Continuity of the geometric squared norm follows from its pointwise
graph formula. Chart and frame choices need no measurability assumptions. -/
theorem squared_curvature_on.continuousOn {T : Set E3} {k : E3 → ℝ}
    (hk : squared_curvature_on S T k) (hs : embedded_surface S) : ContinuousOn k T := by
  intro y hy
  obtain ⟨n, φ, _, h, _⟩ := hk y hy
  obtain ⟨f, hf⟩ := hs y (h.2.1 ▸ h.2.2.2.1.self_of_nhds)
  obtain ⟨hd, hm⟩ := equation_normal hf
  let d := NormedSpace.normalize ∘ gradient f
  let F := fun z => ∑ j, ‖fderiv ℝ d z (b₃ j - ⟪d z, b₃ j⟫ • d z)‖ ^ 2
  have hF : ContinuousAt F y := by
    have hterm (j : Fin 3) := normal_term_continuous (b₃ j) hd
    unfold F
    simp only [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  refine hF.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm,
    mem_nhdsWithin_of_mem_nhds (hd.eventually (by norm_num))] with z hz hmz hdz
  obtain ⟨m, ψ, μ, hψ, hμ, hμd, hu, ht, he⟩ := hk z hz
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  exact (he b).trans (hψ.sum_normalMatrix_sq hu.self_of_nhds
    (hμd.differentiableAt one_ne_zero) ht (hmz m ψ hψ)
    (hdz.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt b)

end RemovableSingularityLean.FiniteGenus
