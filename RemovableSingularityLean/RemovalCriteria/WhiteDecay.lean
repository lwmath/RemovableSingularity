/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteData
public import RemovableSingularityLean.RemovalCriteria.WhiteLower
public import RemovableSingularityLean.RemovalCriteria.WhiteJet
import RemovableSingularityLean.LocalGeometry.GBWeakGraph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature decay in the Euclidean chart

§3. Use the bounded Hessian on the normalized graph to apply
the interior estimate to its actual linear equation on a fixed disk.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace LocalGeometry MeasureTheory
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ

private theorem white_quadratic (P : Bilin) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane) :
    (∑ a, ∑ b, P (j (e a)) (j (e b)) * v a * v b) = P (j v) (j v) := by
  conv => rhs; rw [← (e).sum_repr v, map_sum, map_sum P, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_smul, smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr]
  ring

private theorem white_bilin_bound {P : Bilin} {K : ℝ} (h : ‖P‖ ≤ K) (v w : E3) :
    |P v w| ≤ K * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact (P v).le_of_opNorm_le (P.le_of_opNorm_le h v) w

private theorem white_mixed_scale (F : E3 → E3 → ℝ) (q : E3) (t : ℝ) (z N : E3) :
    mixedNormalTrace (fun y w => F (q + t • y) w) z N = t * mixedNormalTrace F (q + t • z) N := by
  rw [mixedNormalTrace_dilate (fun y => F (q + y)) t z N]
  unfold mixedNormalTrace
  simp only [fderiv_comp_add_left (f := fun y => gradient (F y) N)]

/-- The uniform interior modulus used both in the blow-up contradiction
and at every center on the boundary circle. -/
theorem white_scalar_holder {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    ∀ s ∈ Ioc (0 : ℝ) (1 / 16), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let g := fun y => j y + v y • m
        ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          let N := m - j (gradient v y)
          let P := fderiv ℝ (fderiv ℝ (F (q + t • g y))) N
          (∑ a, ∑ b, P (j (e a)) (j (e b)) * fderiv ℝ (fderiv ℝ v) y (e a) (e b)) =
            t * mixedNormalTrace F (q + t • g y) N) →
        ∀ y ∈ ball 0 (s / 2), ∀ z ∈ ball 0 (s / 2),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) z‖ ≤ C * dist y z ^ γ := by
  obtain ⟨K, hK, hsize, hlip⟩ := white_coefficient_bounds hf
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  intro s hs'
  obtain ⟨C, hC₀, hC⟩ := graphbound_linear_interior (p := 2) (γ := γ)
    (half_pos hs'.1) (half_lt_self hs'.1) (show 0 < l / 48 by positivity)
    (show 0 < K * 54 by positivity) (by norm_num) hγ hγ'
  refine ⟨C, hC₀, ?_⟩
  intro q t hq ht ht' m j v g hm hj hg
  let Z := fun y => (q + t • g y, m - j (gradient v y))
  let P := fun y => fderiv ℝ (fderiv ℝ (F (Z y).1)) (Z y).2
  let A := fun y => Matrix.of fun a b => P y (j (e a)) (j (e b))
  let f := fun y => t * mixedNormalTrace F (Z y).1 (Z y).2
  let U := ball (0 : Plane) s
  obtain ⟨hZ, hdist⟩ := white_graph_jet (s := s) (v := v) hq ht ht' hm hj (by
    intro y hy
    obtain ⟨h1,h2,h3,h4,_⟩ := hg y hy
    exact ⟨h1,h2,h3,h4⟩)
  have hmem (y) (hy : y ∈ U) :
      Z y ∈ Set.prod (closedBall (0 : E3) (1 / 2))
        (closedBall (0 : E3) 3 ∩ {z | 1 ≤ ‖z‖}) :=
    ⟨mem_closedBall_zero_iff.mpr (hZ y hy).1,
      mem_closedBall_zero_iff.mpr (hZ y hy).2.2.1, (hZ y hy).2.1⟩
  have hpos (y) (hy : y ∈ U) : (Z y).1 ∈ B :=
    closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) (hmem y hy).1
  have hreg (y) (hy : y ∈ U) (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (F (Z y).1) z :=
    ((hf _ (hpos y hy) z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (f := fun w => ((Z y).1, w)) z (contDiffAt_const.prodMk contDiffAt_id)
  have he (a : Fin 2) : ‖j (e a)‖ = 1 := (j.norm_map _).trans ((e).orthonormal.1 a)
  have hk : K ≤ K * 54 := by linarith
  have hscale {b : ℝ} : |t * b| ≤ |b| := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hdist' (y) (hy : y ∈ U) (z) (hz : z ∈ U) :
      K * dist (Z y) (Z z) ≤ K * 54 * dist y z := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdist y hy z hz) hK0.le
  refine (hC A f v (fun x hx => (hg x hx).1) ?_ ?_ ?_ ?_ ?_ ?_).1
  · intro x hx
    apply le_trans (b := (54 : ℝ)) _ (by linarith)
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun b hb => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun c hc => ?_
    rw [Real.norm_eq_abs]
    exact (hg x hx).2.2.2.1 b c hb hc
  · intro y hy a b
    have hn : (Z y).2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hZ y hy).2.1)
    have h := white_bilin_bound (hsize _ (hmem y hy)).1 (j (e a)) (j (e b))
    rw [he, he, mul_one, mul_one] at h
    exact ⟨(hreg y hy _ hn).isSymmSndFDerivAt (by norm_num) _ _, h.trans hk⟩
  · intro y hy w
    change l / 48 * ‖w‖ ^ 2 ≤ ∑ a, ∑ b, P y (j (e a)) (j (e b)) * w a * w b
    rw [white_quadratic]
    have h := white_graph_elliptic hl (hh _ (hpos y hy)) (hreg y hy)
      (hell _ (hpos y hy)) hm (hZ y hy).2.2.1 (hZ y hy).2.2.2.1 ((hj _).mpr ⟨w, rfl⟩)
    rw [j.norm_map] at h
    exact h
  · intro y hy z hz a b
    have h := white_bilin_bound (hlip _ (hmem y hy) _ (hmem z hz)).1 (j (e a)) (j (e b))
    rw [he, he, mul_one, mul_one] at h
    exact h.trans (hdist' y hy z hz)
  · intro y hy z hz
    unfold f
    rw [← mul_sub]
    exact hscale.trans ((hlip _ (hmem y hy) _ (hmem z hz)).2.trans (hdist' y hy z hz))
  · intro y hy
    exact (hg y hy).2.2.2.2

theorem white_scalar_modulus {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∀ s ∈ Ioc (0 : ℝ) (1 / 16), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let g := fun y => j y + v y • m
        ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          let N := m - j (gradient v y)
          let P := fderiv ℝ (fderiv ℝ (F (q + t • g y))) N
          (∑ a, ∑ b, P (j (e a)) (j (e b)) * fderiv ℝ (fderiv ℝ v) y (e a) (e b)) =
            t * mixedNormalTrace F (q + t • g y) N) →
        ∀ y ∈ ball 0 (s / 2),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖y‖ := by
  intro s hs
  obtain ⟨C,hC,h⟩ := white_scalar_holder hl hh hf hell (γ := 1 / 2)
    (by norm_num) (by norm_num) s hs
  refine ⟨C,hC,?_⟩
  intro q t hq ht ht' m j v g hm hj hg y hy
  rw [Real.sqrt_eq_rpow, ← dist_zero_right y]
  exact h q t hq ht ht' m j v hm hj hg y hy 0 (mem_ball_self (half_pos hs.1))

theorem white_interior_holder {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    ∀ s ∈ Ioc (0 : ℝ) (1 / 16), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let L := j.toContinuousLinearMap.adjoint
        let g := fun y => j y + v y • m
        let H := fun z : E3 => ⟪m, z⟫ - v (L z)
        ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          graphEquationAt (fun z w => F (q + t • z) w) H m (g y)) →
        ∀ y ∈ ball 0 (s / 2), ∀ z ∈ ball 0 (s / 2),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) z‖ ≤ C * dist y z ^ γ := by
  intro s hs
  obtain ⟨C,hC,h⟩ := white_scalar_holder hl hh hf hell hγ hγ' s hs
  refine ⟨C,hC,?_⟩
  intro q t hq ht ht' m j v L g D hm hj hg
  refine h q t hq ht ht' m j v hm hj ?_
  intro y hy
  obtain ⟨hc, hd, he, hb, hgraph⟩ := hg y hy
  refine ⟨hc, hd, he, hb, ?_⟩
  have hpos : q + t • g y ∈ B := by
    refine mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt ?_)
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    linarith [mul_le_of_le_one_right ht.le he]
  let α := fun z : E3 => q + t • z
  have hα : ContDiffAt ℝ 2 α (g y) := contDiffAt_const.add (contDiffAt_id.const_smul _)
  have hhom : ∀ᶠ z in 𝓝 (g y), ∀ (w : E3) (r : ℝ), F (α z) (r • w) = |r| * F (α z) w :=
    (hα.continuousAt.eventually (isOpen_ball.mem_nhds hpos)).mono
      fun z hz => hh _ hz
  have hG (w : E3) (hw : w ≠ 0) :
      ContDiffAt ℝ 2 (Function.uncurry fun z b => F (α z) b) (g y, w) :=
    ((hf _ hpos w hw).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (g := Function.uncurry F) (f := fun z : E3 × E3 => (α z.1, z.2)) (g y, w)
      ((hα.comp (f := Prod.fst) (g y, w) contDiffAt_fst).prodMk contDiffAt_snd)
  have h := white_planar_equation (G := fun z b => F (α z) b) hm hj hc
    hhom hG hgraph
  exact h.trans (white_mixed_scale F q t (g y) (m - j (gradient v y)))

/-- Specialize to the modulus at the center used in the decay and trace estimates. -/
theorem white_interior_modulus {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∀ s ∈ Ioc (0 : ℝ) (1 / 16), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let L := j.toContinuousLinearMap.adjoint
        let g := fun y => j y + v y • m
        let H := fun z : E3 => ⟪m, z⟫ - v (L z)
        ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
        v 0 = 0 → fderiv ℝ v 0 = 0 →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          graphEquationAt (fun z w => F (q + t • z) w) H m (g y)) →
        ∀ y ∈ ball 0 (s / 2),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖y‖ := by
  intro s hs
  obtain ⟨C, hC, hc⟩ := white_interior_holder hl hh hf hell (γ := 1 / 2)
    (by norm_num) (by norm_num) s hs
  refine ⟨C, hC, ?_⟩
  intro q t hq ht ht' m j v L g D hm hj _ _ hg y hy
  rw [Real.sqrt_eq_rpow, ← dist_zero_right y]
  exact hc q t hq ht ht' m j v hm hj hg y hy 0 (mem_ball_self (half_pos hs.1))

/-- Curvature decay in White's criterion, with the uniform estimate
applied to the normalized disks selected by the energy argument. -/
theorem white_decay_of_finite_curvature {F : E3 → E3 → ℝ} {S : Set E3} {l R : ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hstat : stationary F S (B \ {0}))
    (hR : 0 < R) (hp : proper_in S (B \ {0}))
    (hint : IntegrableOn (fun x => gapBaseCurvature S x ^ 2)
      (S ∩ ball (0 : E3) R) (surfaceMeasure E3)) :
    Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0) := by
  refine white_decay_of_interior_estimate hl hb hh
    (fun y hy z hz => (hf y hy z hz).of_le (by norm_num)) hs hstat hR hp hint ?_
  intro s hs'
  obtain ⟨C, _, hC⟩ := white_interior_modulus hl hh hf hell s hs'
  exact ⟨C, hC⟩

end RemovableSingularityLean.RemovalCriteria
