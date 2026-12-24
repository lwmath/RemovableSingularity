/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarWedge
import Mathlib.Tactic.FinCases

/-!
# Local regularity and orientation of the polar chart

§5. Work in a single regular level chart. The
signed Jacobian uses the positive quarter turn of the radial
velocity in that chart.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

local notation "Q" => ℝ × ℝ

/-- Signed angular Jacobi coefficient relative to the chosen local normal. -/
@[expose] noncomputable def fluxSignedJac (A : Q → E3 × E3) (G : E3 → Q)
    (g : E3 → ℝ) (p : Q) : ℝ :=
  ⟪D (fun y => (A y).1) p (0,1),fluxPolarFrame A G g 1 (A p).1⟫

theorem flux_polar_form_regular {A : Q → E3 × E3} {G : E3 → Q} {g : E3 → ℝ}
    {B : Data → Cov} {p : Q} {S : Set E3}
    (hA : ContDiffAt ℝ 1 A p) (hG : ContDiffAt ℝ 1 G (A p).1)
    (hi : G (A p).1 = p) (hg : defines_surface_at 2 g S (A p).1)
    (hB : ContDiff ℝ ∞ B) :
    ContDiffAt ℝ 1 (fluxMovingCovector B (gapLocalNormal g) (fluxPolarFrame A G g)) (A p).1 ∧
    ContinuousAt (fluxSignedJac A G g) p := by
  let x := (A p).1
  have hn := (gap_local_normal_eventually hg).self_of_nhds.1
  have hv : ContDiffAt ℝ 1 (fun y => (A (G y)).2) x :=
    (ContDiffAt.comp (g := A) x (by rw [show G x = p from hi]; exact hA) hG).snd
  have he (i) : ContDiffAt ℝ 1 (fluxPolarFrame A G g i) x := by
    fin_cases i
    · exact hv
    exact (tubeCrossL.contDiff.contDiffAt.comp x hn).clm_apply hv
  have hc : ContDiffAt ℝ 1 (fun y => ((y,gapLocalNormal g y),fun i => fluxPolarFrame A G g i y)) x :=
    (contDiffAt_id.prodMk hn).prodMk (contDiffAt_pi.mpr he)
  exact ⟨(hB.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.comp x hc,
    ((hA.fst.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).inner
      ((he 1).continuousAt.comp (f := fun y => (A y).1) (x := p) hA.fst.continuousAt)⟩


end RemovableSingularityLean.IntrinsicFlux
