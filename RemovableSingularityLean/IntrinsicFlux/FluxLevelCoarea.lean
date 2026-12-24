/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelSlice
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelFubini
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Area on the exterior as an integral over the shifted levels

§5. Delete the terminal graph on each fan, then
shift the time by the offset of that fan. All centers now use the
same level variable. The angular speed occurs once in each slice.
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

local notation "μ" => surfaceMeasure E3

/-- Arclength integral on the open part of one fan, in angular coordinates. -/
@[expose] noncomputable def fluxLevelIntegral (A : Q → E3 × E3)
    (T : ℝ → ℝ) (l : ℝ) (w : E3 → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in fluxLevelAngles l r T, w (A (r-l,θ)).1 * E (fluxPolarDensity A (r-l,θ))

theorem flux_level_coarea {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {w : E3 → ℝ≥0∞} (hbuf : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let J := fun p => massBeforeCut (fluxParams S P d k p (A p))
    let g := fun p => fluxLevelIntegral (A p) (T p) (l p) w
    (∀ p : Z, AEMeasurable (fun q => w (A p q).1) (volume.restrict (J p))) →
    (∀ p : Z, AEMeasurable (g p) volume) ∧
    (∫⁻ x in fluxOmega S P d k, w x ∂μ) = E svAreaFactor * ∫⁻ r, ∑' p : Z, g p r := by
  intro Z l J g hw
  let I := fun p => fluxParams S P d k p (A p)
  let W := fun p q => w (A p q).1 * E (fluxPolarDensity (A p) q)
  have he (p : Z) : AEMeasurable (g p) volume ∧
      (∫⁻ q in I p, W p q) = ∫⁻ r, g p r := by
    obtain ⟨hm,hcut,_,hsec⟩ := flux_level_slice hs hd hk hsel p.property
    have hj : Measurable (fluxPolarDensity (A p)) :=
      (measurable_fderiv_apply_const ℝ (fun q => (A p q).1) (0,1)).norm
    have hm' : AEMeasurable (W p) (volume.restrict (J p)) :=
      (hw p).mul hj.ennreal_ofReal.aemeasurable
    have hh := flux_level_fubini hm hm' (l p)
    have hfun : (fun r => ∫⁻ θ in {θ | (r-l p,θ) ∈ J p}, W p (r-l p,θ)) = g p := by
      funext r
      rw [show {θ | (r-l p,θ) ∈ J p} = fluxLevelAngles (l p) r (T p) from (hsec r).1]
      rfl
    rw [← hfun,setLIntegral_congr hcut]
    exact hh
  have hz : Z.Finite := hsel.1.subset fun _ hp => hp.1
  let _ := hz.fintype
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,harea,_⟩ := hsel
  refine ⟨fun p => (he p).1,?_⟩
  rw [harea w hbuf,lintegral_tsum (fun p : Z => (he p).1)]
  exact congrArg (E svAreaFactor * ·) (tsum_congr fun p => (he p).2)

end RemovableSingularityLean.IntrinsicFlux
