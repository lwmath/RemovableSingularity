/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import RemovableSingularityLean.LocalGeometry.GraphUniform
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform convergence on the coordinate tangent bundle

§2. Pair the position-dependent slope and Hessian with the
velocity. All convergence statements use the same height sequence and
any compact set of velocities.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

local notation "Jet" => (Dual × Hess) × E

/-- Graph derivatives and velocity needed for the connection and Jacobi operator. -/
@[expose] noncomputable def graphJet (u : E → ℝ) (z : E × E) : Jet :=
  ((fderiv ℝ u z.1, fderiv ℝ (fderiv ℝ u) z.1), z.2)

variable {ι : Type*} {l : Filter ι} {U K L : Set E} {u : E → ℝ} {f : ι → E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem continuousOn_graphJet (ho : IsOpen U) (hsub : K ⊆ U) (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (graphJet u) (K ×ˢ L) := by
  have hp := hu.fderiv_of_isOpen ho (m := 1) (by decide)
  have hc := hp.continuousOn.prodMk (hp.continuousOn_fderiv_of_isOpen ho le_rfl)
  exact (hc.comp (continuousOn_fst (s := K ×ˢ L)) (fun _ hx => hsub hx.1)).prodMk continuousOn_snd

omit [FiniteDimensional ℝ E] in
theorem tendstoUniformlyOn_graphJet
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) l K) :
    TendstoUniformlyOn (fun i => graphJet (f i)) (graphJet u) l (K ×ˢ L) := by
  have hv : TendstoUniformlyOn (fun _ : ι => Prod.snd) Prod.snd l (K ×ˢ L) :=
    fun d hd => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hd
  exact graph_uniform_pair (((graph_uniform_pair h1 h2).comp Prod.fst).mono
    (fun _ hx => hx.1)) hv

theorem continuous_graphGamma_jet :
    Continuous (fun j : Jet => graphConnection j.1.1 (j.1.2 j.2)) :=
  contDiff_graphConnection.continuous.comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.clm_apply continuous_snd))

theorem tendstoUniformlyOn_graphSpray
    (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U) (hL : IsCompact L)
    (hu : ContDiffOn ℝ 2 u U)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) l K) :
    TendstoUniformlyOn (fun i => graphGamma (f i)) (graphGamma u) l (K ×ˢ L) ∧
    TendstoUniformlyOn (fun i => graphSpray (f i)) (graphSpray u) l (K ×ˢ L) := by
  have hc := continuousOn_graphJet (L := L) ho hsub hu
  have h := tendstoUniformlyOn_graphJet (L := L) h1 h2
  exact ⟨graph_uniform_compact h (hk.prod hL) hc continuous_graphGamma_jet,
    graph_uniform_compact h (hk.prod hL) hc
      (continuous_snd.prodMk (continuous_graphGamma_jet.clm_apply continuous_snd).neg)⟩

end RemovableSingularityLean.LocalGeometry
