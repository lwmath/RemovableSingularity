/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Uniform convergence of graph data

Composition along moving curves requires a common compact range for the curves,
but no continuity in the parameter indexing those curves.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Uniformity

variable {ι X Y Z : Type*} [UniformSpace Y] [UniformSpace Z] {l : Filter ι} {S : Set X}
  {f : ι → X → Y} {a : X → Y}

theorem graph_uniform_pair {g : ι → X → Z} {b : X → Z}
    (hf : TendstoUniformlyOn f a l S) (hg : TendstoUniformlyOn g b l S) :
    TendstoUniformlyOn (fun i x => (f i x, g i x)) (fun x => (a x, b x)) l S :=
  fun d hd => ((hf.prodMk hg) d hd).diag_of_prod

theorem graph_uniform_comp {K : Set Y} {g : Y → Z} (hf : TendstoUniformlyOn f a l S)
    (hk : IsCompact K) (ha : MapsTo a S K) (hg : Continuous g) :
    TendstoUniformlyOn (fun i x => g (f i x)) (fun x => g (a x)) l S := by
  intro d hd
  filter_upwards [hf _ (hk.uniformContinuousAt_of_continuousAt g
    (fun _ _ => hg.continuousAt) hd)] with i hi x hx
  exact hi x hx (ha hx)

theorem graph_uniform_compact [TopologicalSpace X] {g : Y → Z}
    (hf : TendstoUniformlyOn f a l S) (hs : IsCompact S) (ha : ContinuousOn a S)
    (hg : Continuous g) :
    TendstoUniformlyOn (fun i x => g (f i x)) (fun x => g (a x)) l S :=
  graph_uniform_comp hf (hs.image_of_continuousOn ha) (mapsTo_image a S) hg

theorem graph_uniform_along {K : Set Y} {g : ι → Y → Z} {b : Y → Z}
    (hk : IsCompact K) (hb : ContinuousOn b K) (hg : TendstoUniformlyOn g b l K)
    (hf : TendstoUniformlyOn f a l S) (hfi : ∀ i, MapsTo (f i) S K) (ha : MapsTo a S K) :
    TendstoUniformlyOn (fun i x => g i (f i x)) (fun x => b (a x)) l S := by
  have hc := (hk.uniformContinuousOn_of_continuous hb).comp_tendstoUniformlyOn_eventually
    (Eventually.of_forall hfi) ha hf
  intro d hd
  obtain ⟨r, hr, _, hrd⟩ := comp_symm_mem_uniformity_sets hd
  filter_upwards [hc r hr, hg r hr] with i hi hi' x hx
  exact hrd ⟨b (f i x), hi x hx, hi' (f i x) (hfi i hx)⟩

end RemovableSingularityLean.LocalGeometry
