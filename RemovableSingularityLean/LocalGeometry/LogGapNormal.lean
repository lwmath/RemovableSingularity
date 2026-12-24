/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-!
# Differentiating the normal graph energy

At a fixed base point, `normalL` (§2) evaluates the integrand at a
position and an area vector. We differentiate their polynomial expressions in
height and slope for the coefficients of `gaplemma` (§2).
The geometric identification of the determinant and cofactor coefficients
and the estimates on the ambient integrand are separate steps.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology

section ChainRule

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Second chain rule in two directions, using only local regularity. -/
theorem fderiv_fderiv_comp_apply {J : E → F} {G : F → H} {p : E}
    (hG : ContDiffAt ℝ 2 G (J p)) (hJ : ContDiffAt ℝ 2 J p) (u v : E) :
    fderiv ℝ (fderiv ℝ (G ∘ J)) p u v =
      fderiv ℝ (fderiv ℝ G) (J p) (fderiv ℝ J p u) (fderiv ℝ J p v) +
        fderiv ℝ G (J p) (fderiv ℝ (fderiv ℝ J) p u v) := by
  have he : fderiv ℝ (G ∘ J) =ᶠ[𝓝 p] fun y =>
      ((fderiv ℝ G ∘ J) y).comp (fderiv ℝ J y) := by
    filter_upwards [hJ.eventually (by simp), hJ.continuousAt.eventually (hG.eventually (by simp))]
      with y hJy hGy
    exact fderiv_comp y (hGy.differentiableAt (by simp)) (hJy.differentiableAt (by simp))
  have hdG := (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have hdJ := (hJ.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have hj := hJ.differentiableAt (by simp)
  rw [he.fderiv_eq, fderiv_clm_comp (hdG.comp p hj) hdJ, fderiv_comp p hdG hj,
    add_comm _ (fderiv ℝ G (J p) _)]
  rfl

private theorem fderiv_fderiv_apply_const {J : E → F} {p : E}
    (hJ : ContDiffAt ℝ 2 J p) (u v : E) :
    fderiv ℝ (fderiv ℝ J) p u v =
      fderiv ℝ (fun y => fderiv ℝ J y v) p u := by
  have hdJ := (hJ.fderiv_right (m := 1) le_rfl).differentiableAt_one
  exact congrArg (fun L : E →L[ℝ] F => L u)
    ((ContinuousLinearMap.apply ℝ F v).fderiv_comp_left hdJ).symm

end ChainRule

section NormalGraph

variable {T W : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The two arguments of the ambient integrand in §2, with height
`p.1` and slope `p.2`. For a tangent plane, `b` and `c` are the trace and
determinant of the shape operator, and `I + z D` is the cofactor of `I + z A`.
The map `i` includes the tangent plane in the ambient space. -/
@[expose] noncomputable def gapJet (x n : W) (i : T →ₗᵢ[ℝ] W)
    (D : T →L[ℝ] T) (b c : ℝ) (p : ℝ × T) : W × W :=
  (x + p.1 • n, (1 + p.1 * b + p.1 ^ 2 * c) • n - i (p.2 + p.1 • D p.2))

variable (x n : W) (i : T →ₗᵢ[ℝ] W) (D : T →L[ℝ] T) (b c : ℝ) (p : ℝ × T)

/-- Twice continuous differentiability for the second chain rule. -/
theorem contDiff_gapJet : ContDiff ℝ 2 (gapJet x n i D b c) := by
  unfold gapJet
  fun_prop

private theorem fderiv_gapJet_apply (q : ℝ × T) :
    fderiv ℝ (gapJet x n i D b c) p q =
      (q.1 • n, ((b + 2 * p.1 * c) * q.1) • n -
        i (q.2 + (p.1 • D q.2 + q.1 • D p.2))) := by
  have hz := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hξ := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hpos := (hz.smul_const n).const_add x
  have hdet := ((hz.mul_const b).const_add 1).fun_add ((hz.pow 2).mul_const c)
  have hcof := hξ.fun_add (hz.fun_smul (D.comp_hasFDerivAt hξ))
  have hd := hpos.prodMk ((hdet.smul_const n).fun_sub
    (i.toContinuousLinearMap.comp_hasFDerivAt hcof))
  refine (congrArg (fun L : (ℝ × T) →L[ℝ] W × W => L q) hd.fderiv).trans ?_
  change (q.1 • n, (b * q.1 + c * ((2 • p.1 ^ (1 : ℕ)) * q.1)) • n -
    i (q.2 + (p.1 • D q.2 + q.1 • D p.2))) = _
  rw [two_smul, pow_one]
  congr 3
  ring

/-- Slope variation of the jet, including the cofactor sign in §2. -/
theorem fderiv_gapJet_xi (v : T) :
    fderiv ℝ (gapJet x n i D b c) p (0, v) = (0, -i (v + p.1 • D v)) := by
  rw [fderiv_gapJet_apply]
  simp only [zero_smul, mul_zero, add_zero, zero_sub]

/-- Height variation of the position and the area vector. -/
theorem fderiv_gapJet_z :
    fderiv ℝ (gapJet x n i D b c) p (1, 0) =
      (n, (b + 2 * p.1 * c) • n - i (D p.2)) := by
  rw [fderiv_gapJet_apply]
  simp only [one_smul, mul_one, map_zero, smul_zero, zero_add]

private theorem fderiv_fderiv_gapJet_apply_xi (u : ℝ × T) (v : T) :
    fderiv ℝ (fderiv ℝ (gapJet x n i D b c)) p u (0, v) =
      (0, -i (u.1 • D v)) := by
  rw [fderiv_fderiv_apply_const (contDiff_gapJet x n i D b c).contDiffAt]
  simp_rw [fderiv_gapJet_xi]
  have hz := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have he := i.toContinuousLinearMap.comp_hasFDerivAt ((hz.smul_const (D v)).const_add v)
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (0 : W) p).prodMk he.fun_neg
  exact congrArg (fun L : (ℝ × T) →L[ℝ] W × W => L u) hd.fderiv

/-- The area vector is affine in the slope, so the pure slope term vanishes. -/
theorem fderiv_fderiv_gapJet_xi_xi (v : T) :
    fderiv ℝ (fderiv ℝ (gapJet x n i D b c)) p (0, v) (0, v) = 0 := by
  rw [fderiv_fderiv_gapJet_apply_xi]
  simp only [zero_smul, map_zero, neg_zero]
  rfl

/-- Mixed height and slope variation of the area vector. -/
theorem fderiv_fderiv_gapJet_z_xi (v : T) :
    fderiv ℝ (fderiv ℝ (gapJet x n i D b c)) p (1, 0) (0, v) = (0, -i (D v)) := by
  rw [fderiv_fderiv_gapJet_apply_xi]
  simp only [one_smul]

/-- The pure height variation of order two comes from the quadratic determinant term. -/
theorem fderiv_fderiv_gapJet_z_z :
    fderiv ℝ (fderiv ℝ (gapJet x n i D b c)) p (1, 0) (1, 0) = (0, (2 * c) • n) := by
  rw [fderiv_fderiv_apply_const (contDiff_gapJet x n i D b c).contDiffAt]
  simp_rw [fderiv_gapJet_z]
  have hz := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hξ := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hdet := (((hz.const_mul 2).mul_const c).const_add b).smul_const n
  have hcof := i.toContinuousLinearMap.comp_hasFDerivAt (D.comp_hasFDerivAt hξ)
  have hd := (hasFDerivAt_const (𝕜 := ℝ) n p).prodMk (hdet.fun_sub hcof)
  refine (congrArg (fun L : (ℝ × T) →L[ℝ] W × W => L (1, 0)) hd.fderiv).trans ?_
  change ((0 : W), (c * (2 * (1 : ℝ))) • n - i (D 0)) = _
  rw [map_zero, map_zero, sub_zero, mul_one, mul_comm c]

end NormalGraph

end RemovableSingularityLean.LocalGeometry
