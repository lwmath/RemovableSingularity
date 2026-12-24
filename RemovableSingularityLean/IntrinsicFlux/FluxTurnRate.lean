/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelChart
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.NormNum

/-!
# A measurable representative of the continuous defect

§5. Restrict the sum of the absolute radial
error and the curvature to strict parts of the polar cells.
On each such cell the polar coordinates form a Borel embedding.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- The union of the strict parts of the exterior cells. -/
@[expose] def fluxTurnInterior (S P V : Set E3) (d k : ℝ)
    (A : E3 → Q → E3 × E3) : Set E3 :=
  ⋃ p : fluxContributing S P V d k,
    (fun q => (A p q).1) '' massBeforeCut (fluxParams S P d k p (A p))

/-- The continuous defect density on regular pieces of the levels. -/
@[expose] noncomputable def fluxTurnRate (S : Set E3) (s : E3 → ℝ) (x : E3) : ℝ≥0∞ :=
  E (|fluxError S s x| + gapBaseCurvature S x)

theorem flux_turn_rate_measurable {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G) :
    let s := fluxRadius S P d k
    Measurable ((fluxTurnInterior S P V d k A).indicator (fluxTurnRate S s)) := by
  intro s
  let Z := fluxContributing S P V d k
  let I := fun p : Z => massBeforeCut (fluxParams S P d k p (A p))
  let X := fun (p : Z) q => (A p q).1
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  have hm (p : Z) : Measurable ((X p '' I p).indicator (fluxTurnRate S s)) := by
    obtain ⟨hI,_,hc,_⟩ := flux_level_slice hs hd hk hsel p.property
    have hi := (flux_level_patch hs hproper ho hd hd' hk hK hsel hG hsmall hGauss p.property).1
    have he := hc.measurableEmbedding hI hi
    have hmeas : MeasurableSet (X p '' I p) :=
      hI.image_of_continuousOn_injOn hc hi
    let l := k * cappedRadius S d p / 20
    have hℓ : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd
      (hsel.2.1 p.property.1).1)) (by norm_num)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
    obtain ⟨⟨_,_,δ,hδ,_,_,_,hA,_⟩,_,_,_,hstop⟩ := hfan p p.property
    have hw : Measurable (massAngular (A p)) := measurable_fderiv_apply_const ℝ (A p) (0,1)
    have herr : Measurable (fluxPolarError (A p) l) :=
      ((hw.snd.inner hw.fst).div (hw.fst.norm.pow_const 2)).sub
        (measurable_const.div (measurable_const.add measurable_fst))
    have hX : MapsTo (X p) (I p) S := fun q hq =>
      (hA _ ⟨(neg_lt_zero.mpr hδ).trans (hℓ.trans hq.1.1.1.1),hq.1.1.1.2⟩ q.2).1.1
    have hcurv := (continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_gapBaseCurvature hs).comp hc hX)).measurable
    have hfunc := (((herr.comp measurable_subtype_coe).norm).add hcurv).ennreal_ofReal
    obtain ⟨v,hv,hv'⟩ := he.exists_measurable_extend hfunc (fun _ => ⟨0⟩)
    have heq : (X p '' I p).indicator (fluxTurnRate S s) = (X p '' I p).indicator v := by
      apply indicator_congr
      rintro _ ⟨q,hq,rfl⟩
      obtain ⟨hT,ht,_,_,hu⟩ := hstop q.2 hq.1.1.2
      have hq' : q.1 ∈ Ioo l (T p q.2) := by
        rw [← (flux_params_slice hq.1.1.2 hT.2 hℓ ht).2]
        exact hq
      unfold fluxTurnRate X
      rw [hu q.1 ⟨hℓ.trans hq'.1,hq'.2⟩]
      exact (congrFun hv' (⟨q,hq⟩ : I p)).symm
    rw [heq]
    exact hv.indicator hmeas
  have heq : (fluxTurnInterior S P V d k A).indicator (fluxTurnRate S s) =
      fun x => ⨆ p : Z, (X p '' I p).indicator (fluxTurnRate S s) x := by
    funext x
    exact indicator_iUnion_apply rfl _ _ _
  rw [heq]
  exact Measurable.iSup hm

end RemovableSingularityLean.IntrinsicFlux
