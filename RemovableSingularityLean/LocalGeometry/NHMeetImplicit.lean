/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMeetBounds
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local smoothness of a transverse height

§2. Solve the graph equation locally in the
height variable and retain the footpoint in the open chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "U" => ball (0 : Plane) 1
local notation "D" => fderiv ℝ
local notation "Nh" => graphNormalHorizontal
local notation "Nv" => graphNormalVertical

variable {u v : Plane → ℝ} {x : Plane} {s t : ℝ}

theorem nh_meet_implicit (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v (x + s • Nh (D u x)))
    (hy : x + s • Nh (D u x) ∈ U)
    (he : u x + s * Nv (D u x) = v (x + s • Nh (D u x)))
    (htr : 0 < Nv (D u x) - D v (x + s • Nh (D u x)) (Nh (D u x))) :
    ∃ f : Plane → ℝ, ContDiffAt ℝ 1 f x ∧ f x = s ∧
      ∀ᶠ z in 𝓝 x, z + f z • Nh (D u z) ∈ U ∧
        u z + f z * Nv (D u z) = v (z + f z • Nh (D u z)) := by
  let N := fun z => Nh (D u z)
  let a := fun z => Nv (D u z)
  let X := fun z : Plane × ℝ => z.1 + z.2 • N z.1
  let R := fun z : Plane × ℝ => u z.1 + z.2 * a z.1 - v (X z)
  have hc : ContDiffAt ℝ 1 (D u) x := hu.fderiv_right le_rfl
  have hN : ContDiffAt ℝ 1 N x :=
    (contDiff_graphNormalHorizontal.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x hc
  have ha : ContDiffAt ℝ 1 a x :=
    (contDiff_graphNormalVertical.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x hc
  have hX : ContDiffAt ℝ 1 X (x, s) :=
    contDiffAt_fst.add (contDiffAt_snd.smul (hN.comp (f := Prod.fst) (x, s) contDiffAt_fst))
  have hu' : ContDiffAt ℝ 1 u x := hu.of_le (by decide)
  have hv' : ContDiffAt ℝ 1 v (X (x, s)) := hv.of_le (by decide)
  have hR : ContDiffAt ℝ 1 R (x, s) :=
    ((hu'.comp (f := Prod.fst) (x, s) contDiffAt_fst).add
      (contDiffAt_snd.mul (ha.comp (f := Prod.fst) (x, s) contDiffAt_fst))).sub
      (hv'.comp (x, s) hX)
  have h₀ : R (x, s) = 0 := sub_eq_zero.mpr he
  have hdX : HasDerivAt (fun z => X (x, z)) (N x) s := by
    simpa only [X, one_smul] using ((hasDerivAt_id' s).smul_const (N x)).const_add x
  have hd : HasDerivAt (fun z => R (x, z)) (a x - D v (X (x, s)) (N x)) s := by
    have hl : HasDerivAt (fun z => u x + z * a x) (a x) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (a x)).const_add (u x)
    exact hl.sub ((hv'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hdX)
  have hi : (D R (x, s) ∘L ContinuousLinearMap.inr ℝ Plane ℝ).IsInvertible := by
    have hh : HasFDerivAt (fun z : ℝ => (x, z)) (ContinuousLinearMap.inr ℝ Plane ℝ) s :=
      (hasFDerivAt_const x s (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
    exact ⟨_, (hd.hasFDerivAt_equiv htr.ne').unique
      ((hR.differentiableAt one_ne_zero).hasFDerivAt.comp s hh)⟩
  let f := hR.implicitFunction one_ne_zero hi
  have hf : ContDiffAt ℝ 1 f x := hR.contDiffAt_implicitFunction one_ne_zero hi
  have hfx : f x = s := hR.implicitFunction_apply_self one_ne_zero hi
  refine ⟨f, hf, hfx, ?_⟩
  have ht : Tendsto (fun z => (z, f z)) (𝓝 x) (𝓝 (x, s)) := by
    rw [← hfx]
    exact continuousAt_id.prodMk hf.continuousAt
  have hm : ∀ᶠ z in 𝓝 x, X (z, f z) ∈ U :=
    (hX.continuousAt.tendsto.comp ht).eventually (isOpen_ball.mem_nhds hy)
  filter_upwards [hm, hR.eventually_apply_implicitFunction one_ne_zero hi] with z hz hz'
  exact ⟨hz, sub_eq_zero.mp (hz'.trans h₀)⟩

end RemovableSingularityLean.LocalGeometry
