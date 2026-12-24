/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWindow
public import RemovableSingularityLean.OneSidedCurvature.MassMinimizer

/-!
# Minimizing geodesics for shifted cells

§5. Each minimizing center gives a minimizing geodesic.
The shifted minimum increases with unit speed along its whole length,
including times where there is more than one minimizing center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S P U K : Set E3} {p x : E3} {d k r : ℝ}

theorem flux_length {t : ℝ} (hd : 0 < d) (hk : 0 < k) (hs : embedded_surface S)
    (hp : p ∈ S) (h : fluxEnvelope S P d k x = fluxCost S d k p x)
    (ht : 0 ≤ t) (he : D S p x = E t) :
    fluxRadius S P d k x = k * R S d p / 20 + t := by
  have hr := cappedRadius_pos hs hd hp
  rw [fluxRadius,h,fluxCost,he,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal ht]

theorem flux_geodesic (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hm : ∀ w ∈ S, D S p w < E r → w ∈ K)
    (hd : 0 < d) (hk : 0 < k) (hps : p ∈ S) (hp : p ∈ P)
    (h : fluxEnvelope S P d k x = fluxCost S d k p x) (hb : D S p x < E r) :
    ∃ (T : ℝ) (γ : ℝ → E3), 0 ≤ T ∧ T < r ∧ D S p x = E T ∧ γ 0 = p ∧ γ T = x ∧
      MapsTo γ (Icc 0 T) (S ∩ K) ∧ LipschitzOnWith 1 γ (Icc 0 T) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → D S (γ a) (γ b) = E (b - a)) ∧
      (0 < T → IsLocallyUnitGeodesic S γ T) ∧
      ∀ t ∈ Icc 0 T, fluxRadius S P d k (γ t) = k * R S d p / 20 + t ∧
        fluxEnvelope S P d k (γ t) = fluxCost S d k p (γ t) ∧
        ∀ q ∈ P, fluxEnvelope S P d k (γ t) = fluxCost S d k q (γ t) →
          fluxEnvelope S P d k x = fluxCost S d k q x ∧
          D S q x = D S q (γ t) + E (T - t) := by
  let T := (D S p x).toReal
  have ht : 0 ≤ T := ENNReal.toReal_nonneg
  have hf := hb.trans ENNReal.ofReal_lt_top
  have he : D S p x = E T := (ENNReal.ofReal_toReal hf.ne).symm
  have ht' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp (he.symm.trans_lt hb)
  obtain ⟨γ,h0,hT,hγ,hl,hi,hg⟩ := exists_minimizing_surface_geodesic
    (hprop.isCompact_inter hK hKU) inter_subset_left (fun w hw h => ⟨hw,hm w hw h⟩)
    (fun _ hw => mass_metric_chart hs hprop ho hw.1) ht ht' he
  refine ⟨T,γ,ht,ht',he,h0,hT,hγ,hl,hi,hg,?_⟩
  intro t htime
  have ha := hi 0 t le_rfl htime.1 htime.2
  have htail := hi t T htime.1 htime.2 le_rfl
  rw [sub_zero,h0] at ha
  rw [hT] at htail
  have hseg : D S p (γ t) + D S (γ t) x = D S p x := by
    rw [ha,htail,he,← ENNReal.ofReal_add htime.1 (sub_nonneg.mpr htime.2),add_sub_cancel]
  obtain ⟨hy,hq⟩ := flux_segment hp hf hseg h
  refine ⟨flux_length hd hk hs hps hy htime.1 ha,hy,?_⟩
  rw [htail] at hq
  exact hq

end RemovableSingularityLean.IntrinsicFlux
