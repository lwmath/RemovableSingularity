/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherConnection
public import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import RemovableSingularityLean.LocalGeometry.JOProjection
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# Transport of graph entries to the stationary equation

§4. The graph projection pulls the chosen unit normal
back to a normal chart centered at any interior point. No orientation
is fixed outside the graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry FiniteGenus RemovalCriteria Set Metric
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane

variable {S : Set E3} {p : Plane} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
    {Q : E3 →L[ℝ] Plane} {x : E3}

/-- Recenter at p while keeping the graph normal and all shape entries. -/
theorem higher_recenter (hs : embedded_surface S) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hN : ContDiffAt ℝ 1 N p)
    (hu : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1) (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y,D X y v⟫ = 0)
    (hq : ∀ᶠ y in 𝓝 p, Q (X y - x) = y)
    (hinv : ∀ᶠ z in 𝓝[S] (X p), X (Q (z - x)) = z)
    (he : Orthonormal ℝ (fun i => E i p)) (hperp : ∀ i, ⟪N p,E i p⟫ = 0) :
    ∃ (φ ν : Plane → E3) (b : Frame), normal_chart S (X p) (N p) φ ∧
      D φ 0 ∘ b = (fun i => E i p) ∧ ν 0 = N p ∧ ContDiffAt ℝ 1 ν 0 ∧
      (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) ∧ (∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y,D φ y v⟫ = 0) ∧
      normalMatrix φ ν b = higherChartShape Q N E p := by
  have hd := hc.differentiableAt (by decide)
  have hl := Q.hasFDerivAt.comp p (hd.hasFDerivAt.sub_const x)
  have hinj : Function.Injective (D X p) := by
    have hh := hl.unique ((hasFDerivAt_id p).congr_of_eventuallyEq hq)
    exact Function.LeftInverse.injective (f := D X p) (g := Q)
      (fun v => DFunLike.congr_fun hh v)
  obtain ⟨φ,h⟩ := jo_patch_chart hs hx hc hinj hu.self_of_nhds ht.self_of_nhds
  obtain ⟨b,hb⟩ := higher_tangent_basis h he hperp
  let R := fun y => Q (φ y - x)
  have h₀ : R 0 = p := by simp only [R,h.2.1,hq.self_of_nhds]
  have hφ := h.2.2.1
  have hR : ContDiffAt ℝ 2 R 0 := Q.contDiff.contDiffAt.comp 0 (hφ.sub contDiffAt_const)
  have hN' : ContDiffAt ℝ 1 N (R 0) := h₀.symm ▸ hN
  have hR' : Tendsto R (𝓝 0) (𝓝 p) := h₀ ▸ hR.continuousAt
  have hφ' : Tendsto φ (𝓝 0) (𝓝[S] (X p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h.2.1] using hφ.continuousAt.tendsto,h.2.2.2.1⟩
  have hid : X ∘ R =ᶠ[𝓝 0] φ := hφ'.eventually hinv
  refine ⟨φ,N ∘ R,b,h,hb,congrArg N h₀,hN'.comp 0 (hR.of_le (by decide)),hR'.eventually hu,?_,?_⟩
  · filter_upwards [hid.fderiv (𝕜 := ℝ),hR'.eventually ht, hR'.eventually
      (hc.eventually (by simp)), hR.eventually (by simp)] with y hy ht' hc' hr' v
    rw [← hy, fderiv_comp _ (hc'.differentiableAt (by decide)) (hr'.differentiableAt (by decide))]
    exact ht' _
  · have hdR : D R 0 = Q.comp (D φ 0) :=
      (Q.hasFDerivAt.comp 0 ((hφ.differentiableAt (by decide)).hasFDerivAt.sub_const x)).fderiv
    have hb' (i) : D φ 0 (b i) = E i p := congrFun hb i
    ext i j
    rw [normalMatrix, Matrix.of_apply, fderiv_comp _ (hN'.differentiableAt one_ne_zero)
      (hR.differentiableAt (by decide)),hdR,h₀,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,hb',hb']
    rfl

end RemovableSingularityLean.OneSidedCurvature
