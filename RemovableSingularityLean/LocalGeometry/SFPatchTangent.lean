/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVBundle
import RemovableSingularityLean.LocalGeometry.ChartDensity
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal

/-!
# Continuity of the unoriented tangent-plane map

§2. A local defining function gives a continuous normal covector
in coordinates. Raise its index with the chart metric, normalize and
project to the unoriented Grassmann bundle. Different charts need no
agreement of the signs of their normals.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Metric
open scoped Bundle ContDiff Manifold Topology RealInnerProductSpace

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {S : Set N}

private theorem sf_project_continuousAt {A : Type*} [TopologicalSpace A] {a : A}
    {f : A → TangentBundle I₃ N} {P : A → AVPlane N} (hc : ContinuousAt f a)
    (he : ∀ᶠ q in 𝓝 a, ∃ p : AVUnit N, p.val = f q ∧ avForget p = P q) :
    ContinuousAt P a := by
  classical
  let g (q : A) : AVUnit N :=
    if h : ‖(f q).2‖ = 1 then ⟨f q,h⟩ else avRep (P q)
  have heq : ∀ᶠ q in 𝓝 a, (g q).val = f q ∧ avForget (g q) = P q := by
    filter_upwards [he] with q h
    obtain ⟨p,hp,hP⟩ := h
    have hu : ‖(f q).2‖ = 1 := by rw [← hp]; exact p.property
    have hg : g q = p := by simp only [g,dite_eq_left hu]; exact Subtype.ext hp.symm
    rw [hg]
    exact ⟨hp,hP⟩
  have hg : ContinuousAt g a :=
    tendsto_subtype_rng.mpr (hc.congr (heq.mono fun _ h => h.1.symm))
  exact (av_forget_continuous.continuousAt.comp hg).congr (heq.mono fun _ h => h.2)

private theorem sf_normal_lift
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hd : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hs : embedded_surface S) {y : E3} (hy : y ∈ e.target) (hx : e.symm y ∈ S)
    {g : E3 → ℝ} (hg : defines_surface_at 2 g (e '' (S ∩ e.source)) y)
    {n : E3} (hn : ‖n‖ = 1) (ht : ∀ v, fderiv ℝ g y v = 0 ↔ ⟪n,v⟫ = 0) :
    ∃ p : AVUnit N, p.val = TotalSpace.mk' E3 (e.symm y)
      (NormedSpace.normalize (chartNormal e y n)) ∧
      avForget p = ⟨e.symm y, hs.tangentPlane (e.symm y) hx⟩ := by
  have hne : chartNormal e y n ≠ 0 := fun h =>
    norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
      ((chartNormal_bijective he hd hy).1 (h.trans (map_zero _).symm))
  have hu := NormedSpace.norm_normalize hne
  refine ⟨⟨⟨e.symm y,_⟩,hu⟩,rfl,?_⟩
  obtain ⟨f,hf⟩ := hs _ hx
  have hf' : defines_surface_at 1 f S (e.symm y) := ⟨hf.1.of_le (by norm_num),hf.2⟩
  have hg' : defines_surface_at 1 g (e '' (S ∩ e.source)) y :=
    ⟨hg.1.of_le (by norm_num),hg.2⟩
  have hy' : y ∈ e '' (S ∩ e.source) := ⟨e.symm y,⟨hx,e.map_target hy⟩,e.right_inv hy⟩
  rw [hs.tangentPlane_eq hx hf']
  apply congrArg (AVPlane.mk (e.symm y))
  apply Subtype.ext
  apply Eq.symm
  apply hf'.ker_eq_orthogonal hu
  intro w hw
  obtain ⟨v,rfl⟩ := (chartLift_bijective he hd hy).2 w
  rw [NormedSpace.normalize,real_inner_smul_left,inner_chartNormal_chartLift he hd hy]
  have h := mfderiv_comp_apply y (hf'.1.mdifferentiableAt one_ne_zero)
    ((hd.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at h
  have h₀ : fderiv ℝ (f ∘ e.symm) y v = 0 := h.trans hw
  have h₁ := (gap_surface_ker_iff hy' (defines_surface_at_chart he hd hy hf') hg' v).mp h₀
  rw [(ht v).mp h₁,mul_zero]

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

private theorem sf_normal_continuousAt
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hd : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {y : E3} (hy : y ∈ e.target) {n : E3 → E3} (hc : ContinuousAt n y)
    (hn : ‖n y‖ = 1) :
    ContinuousAt (fun z => (TotalSpace.mk' E3 (e.symm z)
      (NormedSpace.normalize (chartNormal e z (n z))) : TangentBundle I₃ N)) y := by
  have hne : chartNormal e y (n y) ≠ 0 := fun h =>
    norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
      ((chartNormal_bijective he hd hy).1 (h.trans (map_zero _).symm))
  have h := contMDiffAt_chartNormal he hd hy (n y)
  have hm : ContinuousAt (fun p : E3 × E3 => ‖chartNormal e p.1 p.2‖) (y,n y) := by
    simp_rw [norm_eq_sqrt_real_inner]
    exact (h.inner_bundle h).continuousAt.sqrt
  let m := fun z => ‖chartNormal e z (n z)‖⁻¹ • n z
  have hm' : ContinuousAt m y :=
    ((hm.comp (f := fun z => (z,n z)) (continuousAt_id.prodMk hc)).inv₀
      (norm_ne_zero_iff.mpr hne)).smul hc
  have h' := (contMDiffAt_chartNormal he hd hy (m y)).continuousAt.comp
    (f := fun z => (z,m z)) (continuousAt_id.prodMk hm')
  simpa only [Function.comp_def,m,map_smul,NormedSpace.normalize] using h'

/-- The tangent map on any embedded surface is continuous in the
quotient topology from its ambient unit normal bundle. -/
theorem sf_tangent_continuous (hs : embedded_surface S) :
    Continuous (fun x : S => (⟨x.val,hs.tangentPlane x.val x.property⟩ : AVPlane N)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := chartAt E3 x.val
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x.val
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hd := contMDiffOn_symm_of_mem_maximalAtlas he
  have hx : x.val ∈ e.source := mem_chart_source E3 x.val
  have hy := e.map_source hx
  obtain ⟨f,hf⟩ := hs _ x.property
  have hg := defines_surface_at_chart hc hd hy (f := f) (T := S) (k := 2)
    (by rwa [e.left_inv hx])
  have hn := gap_local_normal_eventually hg
  have hq := sf_normal_continuousAt hc hd hy hn.self_of_nhds.1.continuousAt
    hn.self_of_nhds.2.1
  have ht : ContinuousAt (fun u : S => e u.val) x :=
    (e.continuousAt hx).comp continuousAt_subtype_val
  apply sf_project_continuousAt (hq.comp (f := fun u : S => e u.val) ht)
  filter_upwards [ht.eventually hn, continuousAt_subtype_val.eventually
    (e.open_source.eventually_mem hx)] with u h hu
  obtain ⟨q,hq',hu'⟩ := sf_normal_lift hc hd hs (e.map_source hu)
    (by rw [e.left_inv hu]; exact u.property) h.2.2.1 h.2.1 h.2.2.2
  refine ⟨q,hq',hu'.trans ?_⟩
  let w : S := ⟨e.symm (e u.val),by rw [e.left_inv hu]; exact u.property⟩
  have heq : w = u := Subtype.ext (e.left_inv hu)
  exact congrArg (fun z : S => (⟨z.val,hs.tangentPlane z.val z.property⟩ : AVPlane N)) heq

end RemovableSingularityLean.LocalGeometry
