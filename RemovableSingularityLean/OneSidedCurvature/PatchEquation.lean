/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteEquation
public import RemovableSingularityLean.FiniteGenus.DirectionArea
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NormNum

/-!
# Stationary equations on open patches

§2 and §4. At an interior point of the
stationary region, pull the surface and integrand back by a dilation
of a ball about that point. The scalar graph and curvature estimates
then follow from the same strong equation on the unit ball.
-/

public section

namespace RemovableSingularityLean

open Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1

variable {S U : Set E3} {F : E3 → E3 → ℝ} {x n : E3} {l : ℝ}

/-- Restrict stationary tests to a smaller window. -/
theorem stationary.mono {V : Set E3} (h : stationary F S U) (hv : V ⊆ U) :
    stationary F S V :=
  fun X hX W ho hk hcl => h X hX W ho hk (hcl.trans hv)

theorem patch_stationary_dilation
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (ho : IsOpen U) (hstat : stationary F S (U \ {x}))
    (hxU : x ∈ U) (hx : x ∈ B) :
    ∃ r : ℝ, 0 < r ∧
      let A := fun y : E3 => x + r • y
      let G := fun y z => F (A y) z
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ G y n) ∧
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z) ∧
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z)) ∧
      embedded_surface (A ⁻¹' S) ∧ stationary G (A ⁻¹' S) (B \ {0}) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (ho.inter isOpen_ball) x ⟨hxU, hx⟩
  let A := fun y : E3 => x + r • y
  have ha (y) (hy : y ∈ B) : A y ∈ U ∩ B := by
    apply hsub
    rw [mem_ball, dist_eq_norm, show A y = x + r • y from rfl, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hr).trans_eq (mul_one r)
  refine ⟨r, hr, fun y hy => hb _ (ha y hy).2, fun y hy => hh _ (ha y hy).2, ?_,
    embedded_surface_dilation hr hs, stationary_chart_dilation hr ?_⟩
  · intro y hy z hz
    exact (hf _ (ha y hy).2 _ hz).comp (g := Function.uncurry F)
      (f := fun q : E3 × E3 => (A q.1, q.2)) (y, z)
      ((contDiffAt_const.add (contDiffAt_fst.const_smul r)).prodMk contDiffAt_snd)
  · have hsur : Function.Surjective A := by
      intro z
      exact ⟨r⁻¹ • (z - x), by simp [A, smul_inv_smul₀ hr.ne']⟩
    change stationary F (A '' (A ⁻¹' S)) (A '' (B \ {0}))
    rw [hsur.image_preimage]
    apply hstat.mono
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(ha y hy.1).1, ?_⟩
    change x + r • y ≠ x
    exact fun he => hy.2 ((smul_eq_zero.mp (add_eq_left.mp he)).resolve_left hr.ne')

namespace RemovalCriteria

variable {p : E3} {ℓ : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : Plane}

local notation "A" => (fun y : E3 => p + ℓ • y)
local notation "Q" => i.toContinuousLinearMap.adjoint
local notation "φ" => (fun y : Plane => i y + u y • n)
local notation "d" => (fun z : E3 => ⟪n, z⟫ - u (Q z))

/-- The rescaled graph equation requires stationarity only in a punctured
neighborhood of the physical point. The scale of the given graph need
not fit inside that neighborhood. -/
theorem white_scalar_equation_on (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (ho : IsOpen U) (hstat : stationary F S (U \ {A (φ a)}))
    (hxU : A (φ a) ∈ U) (hℓ : 0 < ℓ) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a) (hx : A (φ a) ∈ B)
    (hg : ∀ᶠ y in 𝓝 a, A (φ y) ∈ S) (hq : Q (φ a) = a)
    (hinv : ∀ᶠ z in 𝓝 (φ a), A z ∈ S → φ (Q z) = z) :
    graphEquationAt (fun y z => F (A y) z) d n (φ a) := by
  obtain ⟨r, hr, hb', hh', hf', hs', hstat'⟩ :=
    patch_stationary_dilation hb hh hf hs ho hstat hxU hx
  let c := A (φ a)
  let q := r⁻¹ • (p - c)
  let L := r⁻¹ * ℓ
  have he (z : E3) : c + r • (q + L • z) = A z := by
    simp only [q, L, mul_smul, smul_add, smul_inv_smul₀ hr.ne', ← add_assoc,
      add_sub_cancel]
  have h0 : q + L • φ a = 0 := by
    simp [q, c, L, mul_smul]
  have hF : (fun y z => F (A y) z) = fun y z => F (c + r • (q + L • y)) z :=
    funext fun y => by rw [he]
  rw [hF]
  refine white_scalar_equation (p := q) (ℓ := L) (n := n) (i := i) (a := a) (u := u)
    (F := fun y z => F (c + r • y) z) hl hb' hh' hf' hs' hstat'
    (mul_pos (inv_pos.mpr hr) hℓ) hn hi hu ?_ ?_ hq ?_
  · change q + L • φ a ∈ B
    rw [h0]
    exact mem_ball_self one_pos
  · filter_upwards [hg] with y hy
    change c + r • (q + L • φ y) ∈ S
    rwa [he]
  · filter_upwards [hinv] with z hz
    change c + r • (q + L • z) ∈ S → _
    rwa [he]

end RemovalCriteria

namespace FiniteGenus

local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane

variable {φ ν : Plane → E3} {r : ℝ}

private theorem patch_normal_chart_translate (h : normal_chart S x n φ) :
    normal_chart ((fun y : E3 => x + y) ⁻¹' S) 0 n (fun v => φ v - x) := by
  obtain ⟨hn, h0, hc, hm, ⟨Q, hq, hv⟩, ⟨i, hi, he⟩, hA⟩ := h
  have hd : fderiv ℝ (fun v => φ v - x) = fderiv ℝ φ :=
    funext fun _ => fderiv_sub_const x
  refine ⟨hn, by simp only [h0, sub_self], hc.sub contDiffAt_const, ?_, ⟨Q, ?_, ?_⟩,
    ⟨i, by rw [hd]; exact hi, he⟩, ?_⟩
  · filter_upwards [hm] with v hv'
    change x + (φ v - x) ∈ S
    rwa [add_sub_cancel]
  · simpa only [sub_zero] using hq
  · have ht : Tendsto (fun y : E3 => x + y) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using
        (show Continuous (fun y : E3 => x + y) from continuous_const.add continuous_id).tendsto 0
    filter_upwards [ht.eventually hv] with y hy hy'
    have h' := hy hy'
    rw [add_sub_cancel_left] at h'
    rw [sub_zero, h', add_sub_cancel_left]
  · rw [hd]
    exact hA

private theorem patch_normal_chart_dilate (hr : 0 < r) (h : normal_chart S x n φ) :
    let ψ := fun y : Plane => r⁻¹ • (φ (r • y) - x)
    normal_chart ((fun y : E3 => x + r • y) ⁻¹' S) 0 n ψ ∧
      ∀ y, fderiv ℝ ψ y = fderiv ℝ φ (r • y) := by
  intro ψ
  have h' : normal_chart ((fun y : E3 => x + y) ⁻¹' S) (r • (0 : E3)) n
      (fun v => φ v - x) := by
    rw [smul_zero]
    exact patch_normal_chart_translate h
  refine ⟨(normal_chart_dilate hr h').1, ?_⟩
  · intro y
    change fderiv ℝ (r⁻¹ • fun v => φ (r • v) - x) y = _
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_sub_const, fderiv_comp_smul,
      inv_smul_smul₀ hr.ne']

private theorem patch_mixed_trace (F : E3 → E3 → ℝ) (x n : E3) (r : ℝ) :
    mixedNormalTrace (fun y => F (x + r • y)) 0 n = r * mixedNormalTrace F x n := by
  rw [mixedNormalTrace_dilate (G := fun y => F (x + y)), smul_zero]
  simp only [mixedNormalTrace, fderiv_comp_add_left (f := fun z => gradient (F z) n),
    add_zero]

private theorem patch_cancel_scale {m M H : ℝ} (hr : 0 < r)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h : (r • A).det ≤ (r * H) ^ 2 / (2 * m ^ 2) -
      m / (2 * M) * (∑ i, ∑ j, (r • A) i j ^ 2)) :
    A.det ≤ H ^ 2 / (2 * m ^ 2) - m / (2 * M) * (∑ i, ∑ j, A i j ^ 2) := by
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ (pow_pos hr 2)).mp
  rwa [mul_sub, ← mul_div_assoc, mul_left_comm (r ^ 2) (m / (2 * M))]

private theorem patch_moving_normal (hr : 0 < r) (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0) :
    let ψ := fun y : Plane => r⁻¹ • (φ (r • y) - x)
    let w := fun y : Plane => ν (r • y)
    normal_chart ((fun y : E3 => x + r • y) ⁻¹' S) 0 n ψ ∧
    fderiv ℝ ψ 0 = fderiv ℝ φ 0 ∧ w 0 = n ∧ DifferentiableAt ℝ w 0 ∧
    (∀ᶠ y in 𝓝 0, ∀ v, ⟪w y, fderiv ℝ ψ y v⟫ = 0) ∧
    ∀ b : Frame, normalMatrix ψ w b = r • normalMatrix φ ν b := by
  intro ψ w
  obtain ⟨hψ, hdψ⟩ := patch_normal_chart_dilate hr h
  change ∀ y, fderiv ℝ ψ y = fderiv ℝ φ (r • y) at hdψ
  refine ⟨hψ, by rw [hdψ, smul_zero], by simp only [w, smul_zero, hν], ?_, ?_, ?_⟩
  · have hd' : DifferentiableAt ℝ ν (r • (0 : Plane)) := by rwa [smul_zero]
    exact hd'.comp (f := fun y => r • y) 0 (differentiableAt_id.const_smul r)
  · have ht' : Tendsto (fun y : Plane => r • y) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero] using
        (show Continuous (fun y : Plane => r • y) from continuous_id.const_smul r).tendsto 0
    filter_upwards [ht'.eventually ht] with y hy v
    rw [hdψ]
    exact hy v
  · intro b
    ext i j
    simp only [normalMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      w, fderiv_comp_smul, smul_zero, smul_apply, real_inner_smul_left, hdψ]

/-- The trace equation at a point only uses stationary tests in a
punctured neighborhood of that point. Both traces scale by the radius. -/
theorem stationary_trace_of_moving_normal_on (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (ho : IsOpen U) (hstat : stationary F S (U \ {x}))
    (hxU : x ∈ U) (h : normal_chart S x n φ) (hx : x ∈ B)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (b : Frame) :
    (frameHessian (F x) n (fderiv ℝ φ 0 ∘ b) * normalMatrix φ ν b).trace =
      -mixedNormalTrace F x n := by
  obtain ⟨r, hr, hb', hh', hf', hs', hstat'⟩ :=
    patch_stationary_dilation hb hh hf hs ho hstat hxU hx
  obtain ⟨hψ, hD, hw, hd', ht', he⟩ := patch_moving_normal hr h hν hd ht
  let ψ := fun y : Plane => r⁻¹ • (φ (r • y) - x)
  let w := fun y : Plane => ν (r • y)
  have heq : (frameHessian (F (x + r • (0 : E3))) n (fderiv ℝ ψ 0 ∘ b) *
      normalMatrix ψ w b).trace = -mixedNormalTrace (fun y => F (x + r • y)) 0 n :=
    stationary_trace_of_moving_normal hl hb' hh' hf' hs' hstat'
      hψ (mem_ball_self one_pos) hw hd' ht' b
  rw [patch_mixed_trace, smul_zero, add_zero, show fderiv ℝ ψ 0 = _ from hD,
    show normalMatrix ψ w b = _ from he b, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← mul_neg] at heq
  exact mul_left_cancel₀ hr.ne' heq

/-- At each interior point of a stationary patch the same principal
curvature inequality holds with the original constants. The integrand
hypotheses are needed only on the unit ball. -/
theorem stationary_shape_bound_on {G : E3 → E3 → ℝ} {m M H : ℝ}
    (hs : embedded_surface S) (h : normal_chart S x n φ) (hx : x ∈ B)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (hm : 0 < m)
    (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ B, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ v, ⟪n, v⟫ = 0 → m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (ho : IsOpen U) (hstat : stationary G S (U \ {x})) (hxU : x ∈ U)
    (hH : |mixedNormalTrace G x n| ≤ H) :
    ∃ b : Frame, let A := normalMatrix φ ν b
      A.det ≤ H ^ 2 / (2 * m ^ 2) - m / (2 * M) * (∑ i, ∑ j, A i j ^ 2) := by
  obtain ⟨r, hr, hb', hh', hg', hs', hstat'⟩ :=
    patch_stationary_dilation hb hh hg hs ho hstat hxU hx
  obtain ⟨hψ, _, hw, hd', ht', he⟩ := patch_moving_normal hr h hν hd ht
  have hH' : |mixedNormalTrace (fun y => G (x + r • y)) 0 n| ≤ r * H := by
    rw [patch_mixed_trace, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hH hr.le
  obtain ⟨b, hb''⟩ := stationary_shape_bound (M := M) hs' hψ (mem_ball_self one_pos)
    hw hd' ht' hm hb' hh' hg' (by simpa only [smul_zero, add_zero] using hP) hstat' hH'
  dsimp only at hb''
  rw [he] at hb''
  exact ⟨b, patch_cancel_scale hr _ hb''⟩

end FiniteGenus

end RemovableSingularityLean
