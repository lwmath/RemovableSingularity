/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCComposeBase
public import RemovableSingularityLean.RemovalCriteria.SlideDisksSecond
import RemovableSingularityLean.LocalGeometry.NCTaylor
import Mathlib.Tactic.NormNum

/-!
# Second-order Taylor expansion of a deformation density

§2. The original normal is held fixed in the two
differentials. Subtract the entire displacement in the linear
term, so an acceleration or second spatial derivative of the
generator is never needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace

open RemovalCriteria MeasureTheory
open scoped Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "P" => E3 × E3
local notation "J" => E3 × (E3 →L[ℝ] E3) × E3
local notation "μ" => surfaceMeasure E3
local notation "D" => fderiv ℝ
variable {S V W : Set E3} {G : E3 → E3 → ℝ} {ν X Y : E3 → E3}
  {δ l : ℝ} {Φ Ψ : ℝ → E3 → E3} {e : ℝ → ℝ}

/-- The Taylor remainder after removal of the first differential
of the energy evaluated on the actual displacement. -/
@[expose] noncomputable def ncRemainder (G : E3 → E3 → ℝ)
    (Φ : ℝ → E3 → E3) (t : ℝ) (p : P) : ℝ :=
  (cofactorDensity G Φ t p.1 p.2 - G p.1 p.2 -
    D (cofactorJetEnergy G) (p.1,ContinuousLinearMap.id ℝ E3,p.2)
      (fieldJet (Φ t - id) p.1)) / t ^ 2

private theorem nc_displacement (h : ContDiff ℝ 1 (Φ δ)) (ht : δ ≠ 0) (p : P) :
    let v := ncSecant Φ Y (δ,p.1)
    δ • (v.1,v.2,(0 : E3)) = fieldJet (Φ δ - id) p.1 := by
  intro v
  have he : δ • v = (Φ δ p.1,D (Φ δ) p.1) - (p.1,ContinuousLinearMap.id ℝ E3) := by
    simp only [v,ncSecant,ht,↓reduceIte,smul_inv_smul₀ ht]
  have hd := ((h.differentiable one_ne_zero p.1).hasFDerivAt.sub (hasFDerivAt_id p.1)).fderiv
  simp only [fieldJet,hd,Prod.smul_mk,smul_zero]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ (Prod.ext h₂ rfl)

/-- Joint limit at a regular point and a fixed nonzero normal. -/
theorem nc_pointwise {p : P}
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) p)
    (hc : ContinuousAt (ncSecant Φ Y) (0,p.1))
    (hφ : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiff ℝ 1 (Φ t)) :
    Tendsto (Function.uncurry (ncRemainder G Φ)) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 p)
      (𝓝 (secondVariationDensity G Y p.1 p.2 / 2)) := by
  let A := fun q : P => (q.1,ContinuousLinearMap.id ℝ E3,q.2)
  let V := fun u : ℝ × P =>
    ((ncSecant Φ Y (u.1,u.2.1)).1,(ncSecant Φ Y (u.1,u.2.1)).2,(0 : E3))
  have hA : Continuous A := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hc' := hc.comp (x := ((0 : ℝ),p)) (f := fun u : ℝ × P => (u.1,u.2.1))
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have hV : ContinuousAt V (0,p) := hc'.fst.prodMk (hc'.snd.prodMk continuousAt_const)
  have hV₀ : V (0,p) = fieldJet Y p.1 := by simp only [V,ncSecant,fieldJet,↓reduceIte]
  have hf : ContDiffAt ℝ 2 (cofactorJetEnergy G) (A p) :=
    contDiffAt_cofactorJetEnergy (by simpa only [A,cofactorNormal_id] using hg)
  let L := (𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 p
  have hL : L ≤ 𝓝 ((0 : ℝ),p) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have h : Tendsto (fun u : ℝ × P => (A u.2,V u)) L (𝓝 (A p,fieldJet Y p.1)) := by
    rw [← hV₀]
    exact ((hA.comp continuous_snd).continuousAt.prodMk_nhds hV).mono_left hL
  have ht := (nc_taylor (v := fieldJet Y p.1) hf).comp
    ((tendsto_fst : Tendsto Prod.fst L (𝓝[≠] (0 : ℝ))).prodMk h)
  apply ht.congr'
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_fst.eventually (eventually_nhdsWithin_of_eventually_nhds hφ)] with u hne hu
  have hv : u.1 • V u = fieldJet (Φ u.1 - id) u.2.1 :=
    nc_displacement (Y := Y) hu hne u.2
  have ha : A u.2 + u.1 • V u = (Φ u.1 u.2.1,D (Φ u.1) u.2.1,u.2.2) := by
    rw [hv]
    simp only [A,fieldJet,((hu.differentiable one_ne_zero u.2.1).hasFDerivAt.sub
      (hasFDerivAt_id u.2.1)).fderiv,Pi.sub_apply,id_eq,Prod.mk_add_mk,add_sub_cancel,add_zero]
  dsimp only [Function.comp_apply,Function.uncurry,ncRemainder]
  rw [ha, ← smul_eq_mul, ← map_smul, hv]
  simp only [A,cofactorJetEnergy,cofactorDensity,cofactorNormal_id]

end RemovableSingularityLean.LocalGeometry
