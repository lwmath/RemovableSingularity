/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialError
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Variation under translation and scaling of the position

§5. The affine map on the joint variables scales the
position direction alone. The mixed trace also contains exactly one
position derivative. The formulas include the constant position map.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry RemovalCriteria

theorem flux_scale_change {F : E3 → E3 → ℝ} {c x n : E3} {r : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (c + r • x,n)) (e : Fin 2 → E3) :
    let G := fun y : E3 => F (c + r • y)
    fluxNormalChange G x n e = fluxNormalChange F (c + r • x) n e ∧
      (∀ w : E3, fluxFrameChange G x n e w 0 = r • fluxFrameChange F (c + r • x) n e w 0) ∧
      joH G (x,n) = r * joH F (c + r • x,n) := by
  intro G
  let T := fun p : E3 × E3 => (c + r • p.1,p.2)
  have hT := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x,n))).const_smul r).const_add c).prodMk
    hasFDerivAt_snd
  have hP := (joP_diff hf).hasFDerivAt.comp (x,n) (f := T) hT
  have he (u v : E3) : fderiv ℝ (joP G) (x,n) (u,v) =
      fderiv ℝ (joP F) (c + r • x,n) (r • u,v) := by
    change fderiv ℝ (joP F ∘ T) (x,n) (u,v) = _
    rw [hP.fderiv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro w
    let v := w 0 • e 0 + w 1 • e 1
    change fluxFrameChange G x n e 0 v = fluxFrameChange F (c + r • x) n e 0 v
    ext i j
    simp only [fluxFrameChange, Matrix.of_apply, he, smul_zero]
  · intro w
    have hw : (r • w, (0 : E3)) = r • (w,(0 : E3)) := by simp
    ext i j
    simp only [fluxFrameChange, Matrix.of_apply, he, hw, map_smul, smul_apply, Matrix.smul_apply]
  change mixedNormalTrace (fun y => F (c + r • y)) x n = r * mixedNormalTrace F (c + r • x) n
  rw [mixedNormalTrace_dilate (fun y => F (c + y)) r x n]
  unfold mixedNormalTrace
  simp only [fderiv_comp_add_left (f := fun y => gradient (F y) n)]

end RemovableSingularityLean.IntrinsicFlux
