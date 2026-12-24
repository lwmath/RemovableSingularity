/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Taylor expansion with varying base point and velocity

§2. Restrict the energy density to a line. The one-variable
Lagrange remainder evaluates the Hessian at an intermediate point,
which approaches the original base point jointly with the parameters.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x v : E} {t : ℝ}

private theorem nc_line_first (hf : ContDiffAt ℝ 2 f (x + t • v)) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hd

private theorem nc_line_second (hf : ContDiffAt ℝ 2 f (x + t • v)) :
    iteratedDeriv 2 (fun s : ℝ => f (x + s • v)) t =
      fderiv ℝ (fderiv ℝ f) (x + t • v) v v := by
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hm := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₀ : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v))
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v) t :=
    hm.hasFDerivAt.comp_hasDerivAt t hd
  have h := h₀.clm_apply (hasDerivAt_const t v)
  have he : deriv (fun s : ℝ => f (x + s • v)) =ᶠ[𝓝 t]
      fun s => fderiv ℝ f (x + s • v) v :=
    (hd.continuousAt.eventually (hf.eventually (by decide))).mono fun _ hs =>
      (nc_line_first hs).deriv
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  rw [map_zero,add_zero] at h
  exact h.deriv

private theorem nc_intermediate (ht : t ≠ 0)
    (hf : ∀ s ∈ uIcc 0 t, ContDiffAt ℝ 2 f (x + s • v)) :
    ∃ s ∈ uIcc 0 t, (f (x + t • v) - f x - t * fderiv ℝ f x v) / t ^ 2 =
      fderiv ℝ (fderiv ℝ f) (x + s • v) v v / 2 := by
  let g := fun s : ℝ => f (x + s • v)
  have hg : ContDiffOn ℝ 2 g (uIcc 0 t) := by
    intro s hs
    have hc : ContDiffAt ℝ 2 (fun a : ℝ => x + a • v) s :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((hf s hs).comp s hc).contDiffWithinAt
  have hd : derivWithin g (uIcc 0 t) 0 = fderiv ℝ f x v := by
    have d := nc_line_first (hf 0 left_mem_uIcc)
    simpa only [zero_smul,add_zero] using
      d.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc ht.symm _ left_mem_uIcc)
  have hp : taylorWithinEval g 1 (uIcc 0 t) 0 t = f x + t * fderiv ℝ f x v := by
    rw [taylorWithinEval_succ g 0, taylor_within_zero_eval]
    simp only [zero_add, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      sub_zero, one_mul, pow_one, iteratedDerivWithin_one, hd, smul_eq_mul]
    simp [g]
  obtain ⟨s,hs,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ht.symm
    (f := g) (by norm_num; exact hg)
  have hs' : s ∈ uIcc 0 t := ⟨hs.1.le,hs.2.le⟩
  refine ⟨s,hs',?_⟩
  have hd' : iteratedDeriv (1 + 1) g s = fderiv ℝ (fderiv ℝ f) (x + s • v) v v :=
    nc_line_second (hf _ hs')
  rw [hp,hd',sub_zero] at h
  change (g t - f x - t * fderiv ℝ f x v) / t ^ 2 = _
  rw [← sub_add_eq_sub_sub, h]
  norm_num [Nat.factorial]
  field_simp

/-- The second quotient converges as the base point and the direction
vary independently and the nonzero time tends to zero from either side. -/
theorem nc_taylor (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun u : ℝ × E × E =>
      (f (u.2.1 + u.1 • u.2.2) - f u.2.1 - u.1 * fderiv ℝ f u.2.1 u.2.2) / u.1 ^ 2)
      ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 (x,v)) (𝓝 (fderiv ℝ (fderiv ℝ f) x v v / 2)) := by
  let B := fun u : ℝ × E × E => u.2.1 + u.1 • u.2.2
  have hB : Continuous B := continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)
  have hc : ContDiffAt ℝ 2 f (B (0,x,v)) := by
    simpa only [B,zero_smul,add_zero] using hf
  have hD := ((hc.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero).comp
    (x := (0,x,v)) (f := B) hB.continuousAt
  have hq := ((hD.clm_apply continuousAt_snd.snd).clm_apply continuousAt_snd.snd).div_const 2
  intro S hS
  have he : ∀ᶠ u in 𝓝 ((0 : ℝ),x,v), ContDiffAt ℝ 2 f (B u) ∧
      fderiv ℝ (fderiv ℝ f) (B u) u.2.2 u.2.2 / 2 ∈ S := by
    refine (hB.continuousAt.eventually (hc.eventually (by decide))).and (hq ?_)
    simpa only [Function.comp_apply,B,zero_smul,add_zero] using hS
  rw [nhds_prod_eq] at he
  obtain ⟨A,hA,V,hV,h⟩ := mem_prod_iff.mp he
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hA
  have ht : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 ∧ s ∈ ball (0 : ℝ) r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)]
      with s hs hsr using ⟨hs,hsr⟩
  apply mem_prod_iff.mpr
  refine ⟨_,ht,_,hV,?_⟩
  rintro ⟨s,y,w⟩ ⟨⟨hs,hd⟩,hw⟩
  have hi (z : ℝ) (hz : z ∈ uIcc 0 s) : (z,y,w) ∈ A ×ˢ V := by
    refine ⟨hsub ?_,hw⟩
    exact (dist_comm _ _).trans_le (Real.dist_left_le_of_mem_uIcc hz) |>.trans_lt
      ((dist_comm _ _).trans_lt hd)
  obtain ⟨z,hz,hz'⟩ := nc_intermediate (x := y) (v := w) (f := f) hs
    (fun z hz => (h (hi z hz)).1)
  change (f (y + s • w) - f y - s * fderiv ℝ f y w) / s ^ 2 ∈ S
  rw [hz']
  exact (h (hi z hz)).2

end RemovableSingularityLean.LocalGeometry
