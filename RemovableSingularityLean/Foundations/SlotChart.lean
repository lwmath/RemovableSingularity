/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.HorizontalExtension
public import RemovableSingularityLean.LocalGeometry.ChartConnectionField
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Joint regularity of the H2 arguments in a chart

§1. Express the normal and the three evaluation directions
in the differential of an inverse chart. Joint regularity in these
coordinates gives regularity in the preferred tangent trivialization.
-/

public section

open Bundle FiberBundle Filter Set
open scoped Bundle ContDiff Topology Manifold

namespace RemovableSingularityLean.LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃
local notation "Args" => (E3 × E3 × (Fin 3 → E3))

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    {e : OpenPartialHomeomorph N E3} {f : SlotFunction N} {k : ℕ}

@[expose] noncomputable def slotChart (e : OpenPartialHomeomorph N E3) (f : SlotFunction N)
    (p : Args) : ℝ :=
  f (e.symm p.1) (chartLift e p.1 p.2.1) (fun j => chartLift e p.1 (p.2.2 j))

@[expose] def slotChartDomain (e : OpenPartialHomeomorph N E3) : Set Args :=
  e.target ×ˢ (({0}ᶜ : Set E3) ×ˢ univ)

omit [ChartedSpace E3 N] in
theorem slotChartDomain_open (e : OpenPartialHomeomorph N E3) : IsOpen (slotChartDomain e) :=
  e.open_target.prod (isOpen_compl_singleton.prod isOpen_univ)

variable (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)

include he

private theorem slotChart_back {x : N} (hx : x ∈ e.source) (v : T x) (w : Fin 3 → T x) :
    slotChart e f (e x, mfderiv I₃ I₃ e x v, fun j => mfderiv I₃ I₃ e x (w j)) =
      f x v w := by
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  have hi (u : T (e.symm y)) : chartLift e y (mfderiv I₃ I₃ e (e.symm y) u) = u :=
    hd.mfderiv_injective (e.map_target hy) (DFunLike.congr_fun (hd.comp_symm_deriv hy) _)
  rw [e.right_inv hy]
  exact congrArg₂ (f _) (hi v) (funext fun j => hi (w j))

variable [IsManifold I₃ ∞ N]

theorem slotChart_smooth_comp
    (hf : ContDiffOn ℝ k (slotChart e f) (slotChartDomain e))
    {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
    [TopologicalSpace M] [ChartedSpace B M] {p : M} {b : M → N}
    {V : (z : M) → T (b z)} {W : (z : M) → Fin 3 → T (b z)}
    (hb : b p ∈ e.source) (hne : V p ≠ 0)
    (hV : ContMDiffAt I (I₃).tangent k
      (fun z => (⟨b z, V z⟩ : TangentBundle I₃ N)) p)
    (hW : ∀ j, ContMDiffAt I (I₃).tangent k
      (fun z => (⟨b z, W z j⟩ : TangentBundle I₃ N)) p) :
    ContMDiffAt I I₁ k (fun z => f (b z) (V z) (W z)) p := by
  let C := fun z => mfderiv I₃ I₃ e (b z)
  let H : M → Args := fun z => (e (b z), C z (V z), fun j => C z (W z j))
  have hd := contMDiffAt_of_mem_maximalAtlas he hb
  have hbase : ContMDiffAt I I₃ k b p := (contMDiffAt_totalSpace_iff.mp hV).1
  have hc (Z : (z : M) → T (b z)) (hZ : ContMDiffAt I (I₃).tangent k
      (fun z => (⟨b z, Z z⟩ : TangentBundle I₃ N)) p) :
      ContMDiffAt I I₃ k (fun z => C z (Z z)) p := by
    have ht : ContMDiffAt (I₃).tangent (I₃).tangent k (tangentMap I₃ I₃ e) ⟨b p, Z p⟩ :=
      hd.contMDiffAt_tangentMap (by simp)
    exact (contMDiff_snd_tangentBundle_modelSpace (n := k) E3 I₃).contMDiffAt.comp p
      (ht.comp p hZ)
  have hH : ContMDiffAt I 𝓘(ℝ, Args) k H p :=
    ((hd.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp p hbase).prodMk_space
      ((hc V hV).prodMk_space (contMDiffAt_pi_module_iff.mpr fun j =>
        hc (fun z => W z j) (hW j)))
  have hdiff : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hmem : H p ∈ slotChartDomain e :=
    ⟨e.map_source hb, fun h => hne (hdiff.mfderiv_injective hb
      ((show C p (V p) = 0 from h).trans (map_zero _).symm)), mem_univ _⟩
  have h := hf.contDiffAt ((slotChartDomain_open e).mem_nhds hmem)
  apply (h.contMDiffAt.comp p hH).congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt.eventually (e.open_source.mem_nhds hb)] with z hz
  exact (slotChart_back (f := f) he hz (V z) (W z)).symm

variable [RiemannianBundle (fun x : N => T x)] {x : N}
local notation "A" => (T x × (Fin 3 → T x))

omit he [RiemannianBundle (fun x : N => T x)] in
private theorem extend_joint {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : B →L[ℝ] T x) (v : B) :
    ContMDiffAt ((I₃).prod 𝓘(ℝ, B)) (I₃).tangent k
      (fun q : N × B => (⟨q.1, extend E3 (L q.2) q.1⟩ : TangentBundle I₃ N)) (x, v) := by
  let τ := trivializationAt E3 (fun y : N => T y) x
  have hx : x ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ _
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_fst, ?_⟩
  have hs : ContMDiffAt ((I₃).prod 𝓘(ℝ, B)) 𝓘(ℝ, B) k Prod.snd (x, v) := contMDiffAt_snd
  apply ((τ.continuousLinearMapAt ℝ x).comp L).contDiff.contDiffAt.contMDiffAt.comp
    (x, v) hs |>.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (τ.open_baseSet.mem_nhds hx)] with q hq
  change (τ ⟨q.1, τ.symm q.1 (τ ⟨x, L q.2⟩).2⟩).2 = τ.continuousLinearMapAt ℝ x (L q.2)
  rw [τ.apply_mk_symm hq, τ.continuousLinearMapAt_apply_of_mem ℝ hx]

theorem slotChart_joint (hf : ContDiffOn ℝ k (slotChart e f) (slotChartDomain e))
    (hx : x ∈ e.source) {ν : T x} (hν : ν ≠ 0) (w : Fin 3 → T x) :
    ContMDiffAt ((I₃).prod 𝓘(ℝ, A)) I₁ k
      (fun p : N × A => f p.1 (extend E3 p.2.1 p.1) (fun j => extend E3 (p.2.2 j) p.1))
      (x, (ν, w)) := by
  refine slotChart_smooth_comp he hf (b := Prod.fst)
    (V := fun p : N × A => extend E3 p.2.1 p.1)
    (W := fun p : N × A => fun j => extend E3 (p.2.2 j) p.1) hx ?_ ?_ ?_
  · simpa only [extend_apply_self] using hν
  · exact extend_joint (ContinuousLinearMap.fst ℝ (T x) (Fin 3 → T x)) _
  · intro j
    exact extend_joint ((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ (T x) (Fin 3 → T x))) _

variable {G : (x : N) → T x → ℝ}

omit [RiemannianBundle (fun x : N => T x)] in
theorem slotChart_base
    (h : ∀ (x : N) (v : T x), v ≠ 0 → ContMDiffAt (I₃).tangent I₁ 3
      (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨x, v⟩) :
    ContDiffOn ℝ 3 (slotChart e (fun y v _ => G y v)) (slotChartDomain e) := by
  intro p hp
  have he' := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hn : chartLift e p.1 p.2.1 ≠ 0 := fun h =>
    hp.2.1 ((chartLift_bijective he' hs hp.1).1 (h.trans (map_zero _).symm))
  have hl := contMDiffAt_chartLift hs (p := p) (f := Prod.fst) (u := fun q : Args => q.2.1)
    contDiffAt_fst contDiffAt_snd.fst hp.1
  exact ((h _ _ hn).comp p (hl.of_le (by norm_num))).contDiffAt.contDiffWithinAt

end RemovableSingularityLean.LocalGeometry
