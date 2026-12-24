/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Covectors in the first variation and its normal derivative

§2. The mixed covector uses a horizontal derivative in
the direction of the varying normal. Both fields are C¹ on a C² patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
local notation "J" => Function.uncurry F
local notation "R" => E3 →L[ℝ] ℝ
local notation "V" => E3 × E3
local notation "Iₙ" => ContinuousLinearMap.inr ℝ E3 E3
local notation "Iₓ" => ContinuousLinearMap.inl ℝ E3 E3

/-- The vertical differential of the integrand. -/
@[expose] noncomputable def svB (F : E3 → E3 → ℝ) (z : V) : R :=
  (D (Function.uncurry F) z).comp Iₙ

/-- The horizontal derivative of the vertical differential, along the normal. -/
@[expose] noncomputable def svC (F : E3 → E3 → ℝ) (z : V) : R :=
  (D (D (Function.uncurry F)) z (z.2,0)).comp Iₙ

theorem sv_fields (hg : ContDiffAt ℝ 3 J (x,n)) :
    ContDiffAt ℝ 1 (svB F) (x,n) ∧ ContDiffAt ℝ 1 (svC F) (x,n) := by
  have hc := hg.fderiv_right (m := 2) (by decide)
  have hd : ContDiffAt ℝ 1 (fun z : V => (z.2,(0 : E3))) (x,n) :=
    contDiffAt_snd.prodMk contDiffAt_const
  exact ⟨(hc.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).clm_comp contDiffAt_const,
    ((hc.fderiv_right (m := 1) (by decide)).clm_apply hd).clm_comp contDiffAt_const⟩

theorem sv_dB (hg : ContDiffAt ℝ 3 J (x,n)) (v a w : E3) :
    D (svB F) (x,n) (v,a) w = D (D J) (x,n) (v,a) (0,w) := by
  have h := ((sv_fields hg).1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const w (x,n))
  have k := ((hg.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E3),w) (x,n))
  simpa using DFunLike.congr_fun (h.unique k) (v,a)

theorem sv_dC (hg : ContDiffAt ℝ 3 J (x,n)) (v a w : E3) :
    D (svC F) (x,n) (v,a) w =
      D (D (D J)) (x,n) (v,a) (n,0) (0,w) + D (D J) (x,n) (a,0) (0,w) := by
  have h := ((sv_fields hg).2.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const w (x,n))
  have hd := (hasFDerivAt_snd (𝕜 := ℝ)).prodMk (hasFDerivAt_const (0 : E3) (x,n))
  have hc := (hg.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)
  have k := (((hc.differentiableAt one_ne_zero).hasFDerivAt.clm_apply hd).clm_apply
    (hasFDerivAt_const ((0 : E3),w) (x,n)))
  simpa [add_comm] using DFunLike.congr_fun (h.unique k) (v,a)

end RemovableSingularityLean.LocalGeometry
