/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionArea
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum

/-!
# Tangency directions in angular coordinates

§3. Invert the disk normal on each unit sphere. Differentiate its
matching with the moving normal, then use the stationary equation to
bound squared curvature by the Jacobian of the resulting planar map.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "Σ₁" => (sphere (0 : E3) 1)

variable {S : Set E3} {x n : E3} {φ ν θ : Plane → E3} {P : E3 → Plane}
  {N : E3 × E3 → E3} {r : ℝ}

/-- The planar map whose fibers record directions of tangency. -/
@[expose] noncomputable def angularDirection (N : E3 × E3 → E3)
    (φ ν : Plane → E3) (P : E3 → Plane) (a : Plane) : Plane :=
  P (directionInverse N (φ a, ν a))

private theorem inverse_matches (hr : r < 1)
    (hN : ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 N (x, e) ∧
      ‖N (x, e)‖ = 1 ∧ directionError (N ∘ Prod.mk x) e ≤ r) (hn : ‖n‖ = 1) :
    ‖directionInverse N (x, n)‖ = 1 ∧ N (x, directionInverse N (x, n)) = n := by
  obtain ⟨hu, he, _⟩ := directionInverse_spec (N := N)
    (fun e he => (((hN e he).1.differentiableAt one_ne_zero).hasFDerivAt.comp e
      ((hasFDerivAt_const x e).prodMk (hasFDerivAt_id e))).differentiableAt)
    (fun e he => (hN e he).2.1) hr (fun e he => (hN e he).2.2) hn
  exact ⟨hu, he⟩

/-- A local target chart only has to invert the projection on the sphere.
The second conclusion identifies the reconstructed direction on a whole
neighborhood, as needed to count its fibers. -/
theorem normal_chart.angular_derivative (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hd : ContDiffAt ℝ 1 ν 0) (hu : ∀ᶠ a in 𝓝 0, ‖ν a‖ = 1)
    (hr : r < 1)
    (hN : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 N (y, e) ∧
      ‖N (y, e)‖ = 1 ∧ directionError (N ∘ Prod.mk y) e ≤ r)
    (hP : ContDiff ℝ 1 P) (hθ : ContDiffAt ℝ 1 θ (P (directionInverse N (x, n))))
    (heq : ∀ᶠ e in 𝓝 (directionInverse N (x, n)), ‖e‖ = 1 → θ (P e) = e) :
    let F := angularDirection N φ ν P
    ContDiffAt ℝ 1 F 0 ∧
    (∀ᶠ a in 𝓝 0, ‖θ (F a)‖ = 1 ∧ N (φ a, θ (F a)) = ν a) ∧
    ∀ v, fderiv ℝ N (x, directionInverse N (x, n))
      (fderiv ℝ φ 0 v, fderiv ℝ θ (F 0) (fderiv ℝ F 0 v)) = fderiv ℝ ν 0 v := by
  intro F
  let j := fun a => (φ a, ν a)
  let w := directionInverse N ∘ j
  have hj : j 0 = (x, n) := Prod.ext h.2.1 hν
  have hw : w 0 = directionInverse N (x, n) := congrArg (directionInverse N) hj
  have hφ : ContDiffAt ℝ 1 φ 0 := h.2.2.1.of_le (by norm_num)
  have hc : ContDiffAt ℝ 1 w 0 := by
    refine ContDiffAt.comp 0 (f := j) ?_ (hφ.prodMk hd)
    rw [hj]
    exact contDiffAt_directionInverse hr hN h.1
  have hF : ContDiffAt ℝ 1 F 0 := hP.contDiffAt.comp 0 hc
  have hm : ∀ᶠ a in 𝓝 0, ‖θ (F a)‖ = 1 ∧ N (φ a, θ (F a)) = ν a := by
    have hl : Tendsto w (𝓝 0) (𝓝 (directionInverse N (x, n))) :=
      hw ▸ hc.continuousAt
    have hl' : Tendsto φ (𝓝 0) (𝓝 x) := h.2.1 ▸ hφ.continuousAt
    filter_upwards [hl.eventually heq, hl'.eventually hN, hu] with a ha hNa hua
    have hma : ‖w a‖ = 1 ∧ N (φ a, w a) = ν a := inverse_matches hr hNa hua
    rw [show θ (F a) = w a from ha hma.1]
    exact hma
  refine ⟨hF, hm, ?_⟩
  have hF0 : F 0 = P (directionInverse N (x, n)) := congrArg P hw
  have hθF : ContDiffAt ℝ 1 θ (F 0) := by rwa [hF0]
  have hw0 := (inverse_matches hr hN.self_of_nhds h.1).1
  let f := fun a => (φ a, θ (F a))
  have hf0 : f 0 = (x, directionInverse N (x, n)) :=
    Prod.ext h.2.1 ((congrArg θ hF0).trans (heq.self_of_nhds hw0))
  have hNa : ContDiffAt ℝ 1 N (f 0) := by rw [hf0]; exact (hN.self_of_nhds _ hw0).1
  have he : N ∘ f =ᶠ[𝓝 0] ν := hm.mono fun _ ha => ha.2
  have hcomp := (hNa.differentiableAt one_ne_zero).hasFDerivAt.comp 0 (f := f)
    ((hφ.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      ((hθF.differentiableAt one_ne_zero).hasFDerivAt.comp 0
        (hF.differentiableAt one_ne_zero).hasFDerivAt))
  have hd' := hcomp.unique ((hd.differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq he)
  rw [hf0] at hd'
  exact DFunLike.congr_fun hd'

variable {G : E3 → E3 → ℝ} {m M H L : ℝ}

/-- The absolute Jacobian of the angular inverse controls squared curvature
at the center of the normal graph. All constants are uniform in the charts
when the target chart has differential of norm at most two. -/
theorem angular_jacobian_bound
    (hs : embedded_surface S) (h : normal_chart S x n φ) (hx : x ∈ ball (0 : E3) 1)
    (hν : ν 0 = n) (hd : ContDiffAt ℝ 1 ν 0) (hu : ∀ᶠ a in 𝓝 0, ‖ν a‖ = 1)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ v, ⟪n, v⟫ = 0 → m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hH : |mixedNormalTrace G x n| ≤ H)
    (hr : r < 1)
    (hN : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 N (y, e) ∧
      ‖N (y, e)‖ = 1 ∧ directionError (N ∘ Prod.mk y) e ≤ r)
    (hL : ‖fderiv ℝ N (x, directionInverse N (x, n))‖ ≤ L)
    (hp : ContDiff ℝ 1 P) (hθ : ContDiffAt ℝ 1 θ (P (directionInverse N (x, n))))
    (hθ' : ‖fderiv ℝ θ (P (directionInverse N (x, n)))‖ ≤ 2)
    (heq : ∀ᶠ e in 𝓝 (directionInverse N (x, n)), ‖e‖ = 1 → θ (P e) = e) :
    let F := angularDirection N φ ν P
    let c := m / (2 * M)
    ContDiffAt ℝ 1 F 0 ∧
    (∀ᶠ a in 𝓝 0, ‖θ (F a)‖ = 1 ∧ N (φ a, θ (F a)) = ν a) ∧
    ∃ b : Frame,
      c / 2 * (∑ i, ∑ j, normalMatrix φ ν b i j ^ 2) -
        (H ^ 2 / (2 * m ^ 2) + (1 / 2 + 1 / (2 * c)) * (4 * L ^ 2)) ≤
        2 * (L * 2) ^ 2 * |(fderiv ℝ F 0).det| := by
  intro F c
  obtain ⟨hF, hmatch, hchain⟩ := h.angular_derivative hν hd hu hr hN hp hθ heq
  obtain ⟨b, hb'⟩ := stationary_shape_bound hs h hx hν (hd.differentiableAt one_ne_zero)
    ht hm hb hh hg hP hstat hH
  obtain ⟨i, hi, _⟩ := h.2.2.2.2.2.1
  have hunit (j) : ‖fderiv ℝ φ 0 (b j)‖ = 1 := by
    rw [hi, i.norm_map, b.orthonormal.norm_eq_one]
  have hF0 : F 0 = P (directionInverse N (x, n)) := by
    change P (directionInverse N (φ 0, ν 0)) = _
    rw [h.2.1, hν]
  have hH' : ‖fderiv ℝ θ (F 0)‖ ≤ 2 := by rwa [hF0]
  have hc : 0 < c := div_pos hm (mul_pos two_pos hM)
  refine ⟨hF, hmatch, b, ?_⟩
  exact matrix_area_bound _ _ _ _ (fderiv ℝ F 0) b hc hunit hL hH' hchain hb'

end RemovableSingularityLean.FiniteGenus
