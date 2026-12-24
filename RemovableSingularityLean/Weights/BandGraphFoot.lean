/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFoot
public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# One fixed graph coordinate for both endpoint retractions
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

@[expose] noncomputable def bandGraphCoord (j : Plane →ₗᵢ[ℝ] E3) (c : E3)
    (b : ℝ) (x : E3) : Plane :=
  b⁻¹ • j.toContinuousLinearMap.adjoint (x - c)

theorem band_graph_coord (hb : 0 < b) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (u : Plane → ℝ) (c : E3) (z : Plane) :
    bandGraphCoord j c b (c + b • (j z + u z • e)) = z := by
  let P := j.toContinuousLinearMap.adjoint
  have hPj (y) : P (j y) = y := DFunLike.congr_fun j.adjoint_comp_self y
  have hPe : P e = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
    exact (hj _).mpr ⟨w,rfl⟩
  change b⁻¹ • P (_ - c) = z
  rw [add_sub_cancel_left,map_smul,map_add,hPj,map_smul,hPe,smul_zero,add_zero,inv_smul_smul₀ hb.ne']

theorem band_graph_foot (hb : 0 < b) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu : tubeWallUnit S c e b j u) (hz : z ∈ D)
    (hx : c + b • (j z + u z • e) = x)
    {p : E3 → E3} {Q : E3 →L[ℝ] E3} (hpx : p x = x)
    (hm : ∀ᶠ y in 𝓝 x, p y ∈ S) (hp : HasFDerivAt p Q x) :
    let q := bandGraphCoord j c b ∘ p
    q x = z ∧ HasFDerivAt q (b⁻¹ • j.toContinuousLinearMap.adjoint.comp Q) x ∧
    ∀ᶠ y in 𝓝 x, q y ∈ D ∧ p y = c + b • (j (q y) + u (q y) • e) := by
  intro q
  have hq : q x = z := by
    rw [show q x = bandGraphCoord j c b (p x) from rfl,hpx,← hx,band_graph_coord hb hj]
  have hd : HasFDerivAt q (b⁻¹ • j.toContinuousLinearMap.adjoint.comp Q) x :=
    (j.toContinuousLinearMap.adjoint.hasFDerivAt.comp x (hp.sub_const c)).const_smul b⁻¹
  refine ⟨hq,hd,?_⟩
  let g := fun y => c + b • (j y + u y • e)
  have hopen : g '' ball 0 1 ∈ 𝓝[S] x := by
    rw [← hx]
    exact (hu.2.2 z (ball_subset_ball (by norm_num) hz)).2
  have ht : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hp.continuousAt.tendsto,hm⟩
  have hD : q x ∈ D := hq.symm ▸ hz
  filter_upwards [ht hopen,hd.continuousAt (isOpen_ball.mem_nhds hD)] with y hy hy'
  obtain ⟨w,_,hw⟩ := hy
  have hq' : q y = w := by
    change bandGraphCoord j c b (p y) = w
    rw [← hw]
    exact band_graph_coord hb hj _ _ _
  exact ⟨hy',by rw [hq']; exact hw.symm⟩


end RemovableSingularityLean.Weights
