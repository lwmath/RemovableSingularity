/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVAreaChart
public import RemovableSingularityLean.LocalGeometry.AVCoordinates
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth

/-!
# Moving a position and area vector in one chart

§2. The initial density for the coordinate change is divided
out. The terminal density is already part of the chart integrand.
The spatial map and the starting point can vary together.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}
open RemovalCriteria
local notation "End₃" => E3 →L[ℝ] E3
local notation "J" => (E3 × E3) × (E3 × (E3 →L[ℝ] E3))
local notation "T" => TangentBundle I₃ N

/-- Image of a unit area vector, retaining its Jacobian as length. -/
@[expose] noncomputable def avMoved (φ : N → N) (p : AVUnit N) : T :=
  ⟨φ p.val.1,avArea (mfderiv I₃ I₃ φ p.val.1) p.val.2⟩

/-- Deformed density on unit normals. -/
@[expose] noncomputable def avValue (G : (x : N) → TangentSpace I₃ x → ℝ)
    (Φ : ℝ → N → N) (t : ℝ) (p : AVUnit N) : ℝ :=
  G (Φ t p.val.1) (avArea (mfderiv I₃ I₃ (Φ t) p.val.1) p.val.2)

/-- The chart formula for the transported vector. -/
@[expose] noncomputable def avChartArea (e : OpenPartialHomeomorph N E3) (q : J) : T :=
  ⟨e.symm q.2.1,chartNormal e q.2.1
    ((chartWeight e q.2.1 / chartWeight e q.1.1) • cofactorNormal q.2.2 q.1.2)⟩

/-- The chart formula for energy per initial unit of area. -/
@[expose] noncomputable def avChartValue (e : OpenPartialHomeomorph N E3)
    (G : (x : N) → TangentSpace I₃ x → ℝ) (q : J) : ℝ :=
  chartIntegrand e G (q.2.1,cofactorNormal q.2.2 q.1.2) / chartWeight e q.1.1

theorem av_chart_area_continuous
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (q : J) (hy : q.1.1 ∈ e.target) (hw : q.2.1 ∈ e.target) :
    ContinuousAt (avChartArea e) q := by
  let Z := fun r : J => (chartWeight e r.2.1 / chartWeight e r.1.1) •
    cofactorNormal r.2.2 r.1.2
  have hc : ContinuousAt Z q :=
    (((contDiffAt_chartWeight he hs hw).continuousAt.comp (x := q) (f := fun r : J => r.2.1) continuousAt_snd.fst).div
      ((contDiffAt_chartWeight he hs hy).continuousAt.comp (x := q) (f := fun r : J => r.1.1) continuousAt_fst.fst)
      (chartWeight_pos he hs hy).ne').smul
        (contDiff_cofactorNormal.continuous.continuousAt.comp (x := q) (f := fun r : J => (r.2.2,r.1.2))
          (continuousAt_snd.snd.prodMk continuousAt_fst.snd))
  exact (contMDiffAt_chartNormal he hs hw (Z q)).continuousAt.comp (x := q) (f := fun r : J => (r.2.1,Z r))
    (continuousAt_snd.fst.prodMk hc)

theorem av_chart_value_smooth
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) {y z : E3} (hy : y ∈ e.target) (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (avChartValue e G) ((y,z),y,ContinuousLinearMap.id ℝ E3) := by
  let q : J := ((y,z),y,ContinuousLinearMap.id ℝ E3)
  let f := fun r : J => (r.2.1,cofactorNormal r.2.2 r.1.2)
  have hc : ContDiffAt ℝ 1 f q := contDiffAt_snd.fst.prodMk
    (contDiff_cofactorNormal.contDiffAt.comp q (f := fun r : J => (r.2.2,r.1.2)) (contDiffAt_snd.snd.prodMk contDiffAt_fst.snd))
  have hg : ContDiffAt ℝ 1 (chartIntegrand e G) (f q) := by
    change ContDiffAt ℝ 1 (chartIntegrand e G) (y,cofactorNormal (ContinuousLinearMap.id ℝ E3) z)
    rw [cofactorNormal_id]
    exact (contDiffAt_chartIntegrand he hs hG hy hz).of_le (by decide)
  exact (hg.comp q hc).div (((contDiffAt_chartWeight he hs hy).of_le
    (show (1 : ℕ∞ω) ≤ 4 by decide)).comp q (f := fun r : J => r.1.1) contDiffAt_fst.fst) (chartWeight_pos he hs hy).ne'

end RemovableSingularityLean.LocalGeometry
