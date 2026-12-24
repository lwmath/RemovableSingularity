/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.LevelLeaves
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Pulling a disk back by a moving projection

§3. The adjoint of the moving frame gives the two
horizontal coordinates. Only the spatial variable moves when computing
the disk differential. Both the frame and the planar gradient vary when
checking joint regularity of that differential.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P" => (E3 × E3) × ℝ
local notation "Q" => E3 × ℝ × ℝ

/-- A moving frame preserves joint C¹ regularity of the height and its spatial differential. -/
theorem direction_projection (i : E3 → (Plane →L[ℝ] E3)) (u : Q → Plane → ℝ)
    (g : Q → Plane → Plane) (q : ℝ × P) :
    let r := fun z : ℝ × P => ((z.2.1.2,z.1,z.2.2), (i z.2.1.2).adjoint z.2.1.1)
    let f := fun z : ℝ × P => Function.uncurry u (r z)
    ContDiffAt ℝ 1 i q.2.1.2 →
    ContDiffAt ℝ 1 (Function.uncurry u) (r q) →
    ContDiffAt ℝ 1 (Function.uncurry g) (r q) →
    (∀ᶠ z in 𝓝 (r q), HasFDerivAt (u z.1) (innerSL ℝ (g z.1 z.2)) z.2) →
    ContDiffAt ℝ 1 f q ∧
      ContDiffAt ℝ 1 (fun z : ℝ × P => diskSpatial (fun p => f (z.1,p)) z.2) q := by
  intro r f hi hu hg hD
  let A : (Plane →L[ℝ] E3) →L[ℝ] E3 →L[ℝ] Plane :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiffAt ℝ 1 (fun z : ℝ × P => z.2.1.2) q := contDiffAt_snd.fst.snd
  have hp : ContDiffAt ℝ 1 (fun z : ℝ × P => (i z.2.1.2).adjoint) q :=
    A.contDiff.contDiffAt.comp q (hi.comp q (f := fun z : ℝ × P => z.2.1.2) hd)
  have hr : ContDiffAt ℝ 1 r q :=
    (hd.prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd)).prodMk
      (hp.clm_apply contDiffAt_snd.fst.fst)
  refine ⟨hu.comp q hr, ?_⟩
  have hG := (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp q (hg.comp q hr)
  apply (hG.clm_comp hp).congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.eventually hD] with z hz
  exact (hz.comp z.2.1.1 (i z.2.1.2).adjoint.hasFDerivAt).fderiv

end RemovableSingularityLean.FiniteGenus
