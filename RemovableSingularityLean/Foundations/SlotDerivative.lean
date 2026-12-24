/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.SlotChart
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Horizontal and vertical derivatives of the H2 terms

§1. In a chart, choose extensions whose covariant derivatives
vanish at the point. The horizontal derivative becomes the ordinary
derivative along the base direction with one connection correction for
each of the four fiber arguments.
-/

public section

open Bundle FiberBundle Filter Set CovariantDerivative
open scoped Bundle ContDiff Topology Manifold

namespace RemovableSingularityLean.LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃
local notation "Args" => (E3 × E3 × (Fin 3 → E3))

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    {e : OpenPartialHomeomorph N E3} {f : SlotFunction N} {k : ℕ}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)

include he

variable [RiemannianBundle (fun x : N => T x)]

theorem slotChart_vertical (i : Fin 3)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (slotChart e f) (slotChartDomain e))
    {p : Args} (hp : p ∈ slotChartDomain e) :
    slotChart e (vertical i f) p = fderiv ℝ (slotChart e f) p (0, p.2.2 i, 0) := by
  obtain ⟨y, n, w⟩ := p
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  let L : E3 ≃L[ℝ] T (e.symm y) := hd.symm.mfderiv hp.1
  let F : T (e.symm y) → ℝ := fun v => f (e.symm y) v (fun j => L (w j))
  have hL := DFunLike.congr_fun (L.comp_right_fderiv (f := F) (x := n)) (w i)
  have h := (hf.contDiffAt ((slotChartDomain_open e).mem_nhds hp)).differentiableAt
    (by simp)
  have ha := (hasFDerivAt_const (𝕜 := ℝ) y n).prodMk
    ((hasFDerivAt_id n).prodMk (hasFDerivAt_const w n))
  exact hL.symm.trans (DFunLike.congr_fun (h.hasFDerivAt.comp n ha).fderiv (w i))

theorem slotChart_contDiff_vertical (i : Fin 3)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (slotChart e f) (slotChartDomain e)) :
    ContDiffOn ℝ k (slotChart e (vertical i f)) (slotChartDomain e) := by
  intro p hp
  have ho := (slotChartDomain_open e).mem_nhds hp
  have hd := (hf.contDiffAt ho).fderiv_right (m := k) (by simp)
  have hw : ContDiffAt ℝ k (fun q : Args => q.2.2 i) p :=
    (contDiffAt_apply ℝ (fun _ : Fin 3 => E3) i _).comp p contDiffAt_snd.snd
  have hdir : ContDiffAt ℝ k (fun q : Args => ((0, q.2.2 i, 0) : Args)) p :=
    contDiffAt_const.prodMk (hw.prodMk contDiffAt_const)
  apply ContDiffAt.contDiffWithinAt
  apply (hd.clm_apply hdir).congr_of_eventuallyEq
  filter_upwards [ho] with q hq
  exact slotChart_vertical he i hf hq

omit [RiemannianBundle (fun x : N => T x)] in
private theorem slotChart_mvfderiv {y : E3} (hy : y ∈ e.target)
    {g : N → ℝ} {a : E3 → ℝ} (ha : DifferentiableAt ℝ a y)
    (hga : g ∘ e.symm =ᶠ[𝓝 y] a) (u : E3) :
    mvfderiv I₃ g (e.symm y) (chartLift e y u) = fderiv ℝ a y u := by
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have h := hd.mdifferentiableAt (e.map_target hy)
  have hg : g =ᶠ[𝓝 (e.symm y)] a ∘ e := by
    have ht : Tendsto e (𝓝 (e.symm y)) (𝓝 y) := by
      simpa only [e.right_inv hy] using (e.continuousAt (e.map_target hy)).tendsto
    filter_upwards [e.open_source.mem_nhds (e.map_target hy), ht.eventually hga] with z hz hz'
    exact (congrArg g (e.left_inv hz)).symm.trans hz'
  have hc := mvfderiv_comp_apply_of_eq (e.symm y) ha.mdifferentiableAt h
    (e.right_inv hy) (chartLift e y u)
  rw [mvfderiv_eq_fderiv] at hc
  refine (DFunLike.congr_fun (hg.mfderiv_eq (I := I₃) (I' := I₁)) _).trans (hc.trans ?_)
  exact congrArg (fderiv ℝ a y) (DFunLike.congr_fun (hd.comp_symm_deriv hy) u)

variable [IsManifold I₃ ∞ N]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]

@[expose] noncomputable def slotHorizontalDir (e : OpenPartialHomeomorph N E3)
    (i : Fin 3) (p : Args) : Args :=
  let Γ := chartConnection e p.1 (p.2.2 i)
  (p.2.2 i, -Γ p.2.1, fun j => -Γ (p.2.2 j))

theorem slotChart_horizontal (i : Fin 3)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (slotChart e f) (slotChartDomain e))
    {p : Args} (hp : p ∈ slotChartDomain e) :
    slotChart e (horizontal i f) p =
      fderiv ℝ (slotChart e f) p (slotHorizontalDir e i p) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  obtain ⟨y, n, w⟩ := p
  have he' := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hy : y ∈ e.target := hp.1
  let L := chartLift e y
  let Γ := chartConnection e y
  let B (v z : E3) := v - Γ (z - y) v
  let V (v : E3) := chartField e (B v)
  have hB (v : E3) : HasFDerivAt (B v) (-Γ.flip v) y :=
    ((Γ.flip v).hasFDerivAt.comp y (hasFDerivAt_sub_const y)).const_sub v
  have hB₀ (v : E3) : B v y = v := by simp [B]
  have hV (v : E3) : MDifferentiableAt I₃ (I₃).tangent (T% (V v)) (e.symm y) :=
    mdifferentiableAt_chartField he' hs hy (hB v).differentiableAt
  have hV₀ (v : E3) : V v (e.symm y) = L v :=
    (chartField_apply he' hs hy (B v)).trans (congrArg L (hB₀ v))
  have hzero (v : E3) :
      leviCivitaConnection I₃ N (V v) (e.symm y) (L (w i)) = 0 := by
    apply (leviCivita_chartField he' hs hy (hB v).differentiableAt (w i)).trans
    rw [(hB v).fderiv, hB₀, neg_apply, ContinuousLinearMap.flip_apply]
    exact (congrArg L (neg_add_cancel _)).trans (map_zero L)
  have hn : L n ≠ 0 := fun h =>
    hp.2.1 ((chartLift_bijective he' hs hy).1 (h.trans (map_zero L).symm))
  have hJ := slotChart_joint he hf (e.map_target hy) hn (fun j => L (w j))
  refine (horizontal_apply_of_extensions i (W := fun j => V (w j)) (hV n) (hV₀ n)
    (fun j => hV (w j)) (fun j => hV₀ (w j)) (hJ.mdifferentiableAt (by simp))).trans ?_
  simp only [hzero, show ((0 : T (e.symm y)), fun _ : Fin 3 => (0 : T (e.symm y))) = 0
    from rfl, map_zero, sub_zero]
  let R (z : E3) : Args := (z, B n z, fun j => B (w j) z)
  have hR₀ : R y = (y, n, w) := by simp only [R, hB₀]
  have hR := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk ((hB n).prodMk
    (hasFDerivAt_pi.mpr fun j => hB (w j)))
  have h : DifferentiableAt ℝ (slotChart e f) (R y) := by
    rw [hR₀]
    exact (hf.contDiffAt ((slotChartDomain_open e).mem_nhds hp)).differentiableAt (by simp)
  have hc := h.hasFDerivAt.comp y hR
  refine (slotChart_mvfderiv he hy hc.differentiableAt ?_ (w i)).trans ?_
  · filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact congrArg₂ (f _) (chartField_apply he' hs hz _) (funext fun j =>
      chartField_apply he' hs hz _)
  · rw [hc.fderiv, ContinuousLinearMap.comp_apply, hR₀]
    rfl

theorem slotChart_contDiff_horizontal (i : Fin 3) (hk : k ≤ 3)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (slotChart e f) (slotChartDomain e)) :
    ContDiffOn ℝ k (slotChart e (horizontal i f)) (slotChartDomain e) := by
  intro p hp
  have ho := (slotChartDomain_open e).mem_nhds hp
  have hd := (hf.contDiffAt ho).fderiv_right (m := k) (by simp)
  have hw (j : Fin 3) : ContDiffAt ℝ k (fun q : Args => q.2.2 j) p :=
    (contDiffAt_apply ℝ (fun _ : Fin 3 => E3) j _).comp p contDiffAt_snd.snd
  have hΓ := contDiffAt_chartConnection (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hp.1
  have hc : ContDiffAt ℝ k (fun q : Args => chartConnection e q.1 (q.2.2 i)) p :=
    ((hΓ.of_le (m := k) (by exact_mod_cast hk)).comp p contDiffAt_fst).clm_apply (hw i)
  have hdir : ContDiffAt ℝ k (slotHorizontalDir e i) p :=
    (hw i).prodMk ((hc.clm_apply contDiffAt_snd.fst).neg.prodMk
      (contDiffAt_pi.mpr fun j => (hc.clm_apply (hw j)).neg))
  apply ContDiffAt.contDiffWithinAt
  apply (hd.clm_apply hdir).congr_of_eventuallyEq
  filter_upwards [ho] with q hq
  exact slotChart_horizontal he i hf hq

end RemovableSingularityLean.LocalGeometry
