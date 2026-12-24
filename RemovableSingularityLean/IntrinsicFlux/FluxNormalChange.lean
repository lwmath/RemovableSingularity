/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxParallelFrame

/-!
# Separating position and normal variations

§5. Express the normal velocity in frame coordinates.
Linearity of the joint derivative splits the resulting matrix into
its position term and the linear map of the normal velocity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

local notation "Vec" => Fin 2 → ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Variation of the fiber Hessian with respect to the normal in frame coordinates. -/
@[expose] noncomputable def fluxNormalChange (F : E3 → E3 → ℝ) (x n : E3)
    (e : Fin 2 → E3) : Vec →ₗ[ℝ] Mat where
  toFun w := fluxFrameChange F x n e 0 (w 0 • e 0 + w 1 • e 1)
  map_add' w v := by
    have h : ((0 : E3), (w + v) 0 • e 0 + (w + v) 1 • e 1) =
        (0, w 0 • e 0 + w 1 • e 1) + (0, v 0 • e 0 + v 1 • e 1) := by
      simp [add_smul, add_add_add_comm]
    ext i j
    simp only [fluxFrameChange, Matrix.of_apply, h, map_add, add_apply, Matrix.add_apply]
  map_smul' c w := by
    have h : ((0 : E3), (c • w) 0 • e 0 + (c • w) 1 • e 1) =
        c • ((0 : E3), w 0 • e 0 + w 1 • e 1) := by
      simp [smul_add, smul_smul]
    ext i j
    simp only [fluxFrameChange, Matrix.of_apply, h, map_smul, smul_apply, Matrix.smul_apply,
      RingHom.id_apply]

theorem flux_normal_change (F : E3 → E3 → ℝ) (x n : E3) (e : Fin 2 → E3) (u : E3) (w : Vec) :
    fluxFrameChange F x n e u (w 0 • e 0 + w 1 • e 1) =
      fluxFrameChange F x n e u 0 + fluxNormalChange F x n e w := by
  have h (v : E3) : (u,v) = (u,0) + (0,v) := by simp
  ext i j
  change fluxFrameChange F x n e u _ i j =
    (fluxFrameChange F x n e u 0 + fluxFrameChange F x n e 0 (w 0 • e 0 + w 1 • e 1)) i j
  rw [fluxFrameChange, Matrix.of_apply, h, map_add, add_apply, add_apply]
  rfl

end RemovableSingularityLean.IntrinsicFlux
