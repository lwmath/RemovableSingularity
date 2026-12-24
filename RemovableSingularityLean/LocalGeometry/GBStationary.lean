/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhitePlanar
import RemovableSingularityLean.LocalGeometry.LogGapTangential
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# The scalar equation of a relatively open stationary graph

§2. Recover the local inverse from relative
openness of the graph image. Other sheets can be arbitrarily close.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "U" => ball (0 : E3) 1

private theorem mixed_trace_shift (F : E3 → E3 → ℝ) (q : E3) (t : ℝ) (z N : E3) :
    mixedNormalTrace (fun y w => F (q + t • y) w) z N = t * mixedNormalTrace F (q + t • z) N := by
  rw [mixedNormalTrace_dilate (fun y => F (q + y)) t z N]
  unfold mixedNormalTrace
  simp only [fderiv_comp_add_left (f := fun y => gradient (F y) N)]

/-- The graph need only stay inside the open chart. -/
theorem graphbound_equation_open {F : E3 → E3 → ℝ} {l : ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    {S : Set E3} (hs : embedded_surface S) (hst : stationary F S (U \ {0}))
    {q n : E3} {t R : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    (ht : 0 < t) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hc : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y)
    (hp : ∀ y ∈ ball 0 R, q + t • (i y + u y • n) ∈ U)
    (hS : let g := fun y => q + t • (i y + u y • n)
          ∀ y ∈ ball 0 R, g y ∈ S ∧ g '' ball 0 R ∈ 𝓝[S] (g y)) :
    let Z := fun y => (q + t • (i y + u y • n), n - i (gradient u y))
    let P := fun y => fderiv ℝ (fderiv ℝ (F (Z y).1)) (Z y).2
    ∀ y ∈ ball 0 R,
      (∑ a, ∑ b, P y (i (e a)) (i (e b)) * fderiv ℝ (fderiv ℝ u) y (e a) (e b)) =
        t * mixedNormalTrace F (Z y).1 (Z y).2 := by
  intro Z P y hy
  let α := fun z : E3 => q + t • z
  let φ := fun a => i a + u a • n
  let Q := i.toContinuousLinearMap.adjoint
  have hj (w) : ⟪n, w⟫ = 0 ↔ ∃ z, i z = w := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← gap_frame_range hn hi]
    rfl
  have hQ (a) : Q (φ a) = a := by
    apply i.injective
    rw [show i (Q (φ a)) = _ from white_projection_split hn hj (φ a)]
    simp [φ, inner_add_right, hi, real_inner_smul_right, hn]
  have hα : ContDiffAt ℝ 2 α (φ y) := contDiffAt_const.add (contDiffAt_id.const_smul _)
  have hy' : α (φ y) ∈ U := hp y hy
  have hg : ∀ᶠ z in 𝓝 y, α (φ z) ∈ S :=
    (isOpen_ball.eventually_mem hy).mono fun z hz => (hS z hz).1
  have hinv : ∀ᶠ z in 𝓝 (φ y), α z ∈ S → φ (Q z) = z := by
    filter_upwards [hα.continuousAt.eventually (mem_nhdsWithin_iff_eventually.mp
      (hS y hy).2)] with z hz hmem
    obtain ⟨a, _, he⟩ := hz hmem
    have ha : φ a = z := smul_right_injective E3 ht.ne' (add_left_cancel he)
    rw [← ha, hQ]
  have he := white_scalar_equation hl hb hh
    (fun z hz v hv => (hf z hz v hv).of_le (by norm_num))
    hs hst ht hn hj (hc y hy) hy' hg (hQ y) hinv
  have hhom : ∀ᶠ z in 𝓝 (φ y), ∀ (w : E3) (s : ℝ), F (α z) (s • w) = |s| * F (α z) w :=
    (hα.continuousAt.eventually (isOpen_ball.mem_nhds hy')).mono fun z hz => hh _ hz
  have hG (w : E3) (hw : w ≠ 0) :
      ContDiffAt ℝ 2 (Function.uncurry fun z b => F (α z) b) (φ y, w) :=
    ((hf _ hy' w hw).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (g := Function.uncurry F) (f := fun z : E3 × E3 => (α z.1, z.2)) (φ y, w)
      ((hα.comp (f := Prod.fst) (φ y, w) contDiffAt_fst).prodMk contDiffAt_snd)
  exact (white_planar_equation (G := fun z b => F (α z) b) hn hj (hc y hy) hhom hG he).trans
    (mixed_trace_shift F q t (φ y) (Z y).2)

/-- Half-ball specialization used in the tangent-chart estimates. -/
theorem graphbound_equation {F : E3 → E3 → ℝ} {l : ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    {S : Set E3} (hs : embedded_surface S) (hst : stationary F S (U \ {0}))
    {q n : E3} {t R : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    (ht : 0 < t) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hc : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y)
    (hp : ∀ y ∈ ball 0 R, ‖q + t • (i y + u y • n)‖ ≤ 1 / 2)
    (hS : let g := fun y => q + t • (i y + u y • n)
          ∀ y ∈ ball 0 R, g y ∈ S ∧ g '' ball 0 R ∈ 𝓝[S] (g y)) :
    let Z := fun y => (q + t • (i y + u y • n), n - i (gradient u y))
    let P := fun y => fderiv ℝ (fderiv ℝ (F (Z y).1)) (Z y).2
    ∀ y ∈ ball 0 R,
      (∑ a, ∑ b, P y (i (e a)) (i (e b)) * fderiv ℝ (fderiv ℝ u) y (e a) (e b)) =
        t * mixedNormalTrace F (Z y).1 (Z y).2 := by
  exact graphbound_equation_open hl hb hh hf hs hst ht hn hi hc
    (fun y hy => mem_ball_zero_iff.mpr ((hp y hy).trans_lt (by norm_num))) hS

end RemovableSingularityLean.LocalGeometry
