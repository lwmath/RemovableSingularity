/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrameVariations
public import RemovableSingularityLean.IntrinsicFlux.FluxPhase

/-!
# Logarithmic correction in the moving frame

§5. The frame already contains the
current radial and transverse directions, so the angle is zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

local notation "Data" => (E3 × E3) × (Fin 2 → E3)

/-- Logarithmic radius correction evaluated in the current tangent frame. -/
@[expose] noncomputable def fluxFrameRatio (F : E3 → E3 → ℝ) (p : Data) : ℝ :=
  fluxLogRatio (fluxFrameP F p) 0

end RemovableSingularityLean.IntrinsicFlux
