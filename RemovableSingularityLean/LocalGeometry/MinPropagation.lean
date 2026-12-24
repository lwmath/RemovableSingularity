/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinSubsegment
public import RemovableSingularityLean.LocalGeometry.MinSeedInjective
public import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# A minimizing path follows one geodesic

§2. Propagate a fixed initial velocity by closedness and short
replacements with matching velocities. Near the initial point use
injectivity at zero velocity to identify the initial direction of every
replacement. This proves the spray equation along the original path.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OneSidedCurvature
open scoped ENNReal NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y : E} {R T : ℝ}

variable {c : ℝ → E} {r : ℝ}

/-- From one time onward the given direction continues to hit the
competitor at its prescribed arclength. -/
private theorem continue_ray_direction
    (ha : IsCompact (graphRayEnds u K x T)) (hc : ContinuousOn c (Icc 0 T))
    {a : ℝ} (ha₀ : 0 < a) (haT : a ≤ T) {z : ℝ → E × E}
    (hz : IsUnitGraphRay u K x (c a) a z)
    (hr : 0 < r)
    (step : ∀ {t s : ℝ} {w}, 0 < t → t < s → s ≤ T → s - t < r →
      IsUnitGraphRay u K x (c t) t w →
      ∃ Z, IsUnitGraphRay u K x (c s) s Z ∧ (Z 0).2 = (w 0).2)
    {b : ℝ} (hab : a ≤ b) (hb : b ≤ T) :
    ∃ w, IsUnitGraphRay u K x (c b) b w ∧ (w 0).2 = (z 0).2 := by
  let A := (fun s => (s, (z 0).2, c s)) ⁻¹' graphRayEnds u K x T
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      s ∈ A ↔ ∃ w, IsUnitGraphRay u K x (c s) s w ∧ (w 0).2 = (z 0).2 := by
    constructor
    · rintro ⟨_, w, h0, hv, hsol⟩
      exact ⟨w, ⟨h0, hsol⟩, hv⟩
    · rintro ⟨w, hw, hv⟩
      exact ⟨hs, w, hw.1, hv, hw.2⟩
  have hclosed : IsClosed (A ∩ Icc a b) := by
    rw [inter_comm]
    have hc' := hc.mono (Icc_subset_Icc ha₀.le hb)
    exact (continuousOn_id.prodMk (continuousOn_const.prodMk hc')).preimage_isClosed_of_isClosed
      isClosed_Icc ha.isClosed
  apply (he b ⟨ha₀.le.trans hab, hb⟩).mp
  refine hclosed.mem_of_ge_of_forall_exists_gt
    ((he a ⟨ha₀.le, haT⟩).mpr ⟨z, hz, rfl⟩) hab ?_
  rintro t ⟨ht, ht', htb⟩
  have ht₀ := ha₀.trans_le ht'
  obtain ⟨w, hw, hv⟩ := (he t ⟨ht₀.le, htb.le.trans hb⟩).mp ht
  obtain ⟨s, hts, hs⟩ := exists_between (lt_min htb (lt_add_of_pos_right t hr))
  obtain ⟨hsb, hsr⟩ := lt_min_iff.mp hs
  have hsT := hsb.le.trans hb
  obtain ⟨Z, hZ, hv'⟩ := step ht₀ hts hsT (by linarith) hw
  exact ⟨s, (he s ⟨ht₀.le.trans hts.le, hsT⟩).mpr ⟨Z, hZ, hv'.trans hv⟩, hts, hsb.le⟩

/-- All short pieces and continuations of a minimizing path determine
a single phase curve, even if the full segment has conjugate points. -/
theorem exists_ray_along_path (hd : Module.finrank ℝ E = 2)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hx : x ∈ U) (hKU : K ⊆ U)
    (ha : IsCompact (graphRayEnds u K x T)) (hc : ContinuousOn c (Icc 0 T))
    (hT : 0 < T) (hr : 0 < r) (h0 : c 0 = x)
    (short : ∀ t ∈ Ioc 0 T, t < r → ∃ z, IsUnitGraphRay u K x (c t) t z)
    (step : ∀ {t s : ℝ} {w}, 0 < t → t < s → s ≤ T → s - t < r →
      IsUnitGraphRay u K x (c t) t w →
      ∃ Z, IsUnitGraphRay u K x (c s) s Z ∧ (Z 0).2 = (w 0).2) :
    ∃ z, IsUnitGraphRay u K x (c T) T z ∧ ∀ t ∈ Icc 0 T, (z t).1 = c t := by
  obtain ⟨δ, hδ, hinj⟩ := exists_injective_unit_time hd ho hu hx
  obtain ⟨a, ha₀, ha'⟩ := exists_between (lt_min hT (lt_min hr hδ))
  obtain ⟨haT, har, had⟩ := (show a < T ∧ a < r ∧ a < δ by simpa only [lt_min_iff] using ha')
  obtain ⟨z, hz⟩ := short a ⟨ha₀, haT.le⟩ har
  obtain ⟨Z, hZ, hvel⟩ := continue_ray_direction ha hc ha₀ haT.le hz hr step haT.le le_rfl
  have hu' {t : ℝ} {W : ℝ → E × E} (hw : IsUnitGraphRay u K x (c t) t W) :
      IsUnitGraphRay u U x (c t) t W :=
    ⟨hw.1, hw.2.1, hw.2.2.1, fun s hs => hKU (hw.2.2.2.1 s hs), hw.2.2.2.2⟩
  refine ⟨Z, hZ, ?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with h | ht₀
  · subst t
    exact hZ.1.trans h0.symm
  have hex : ∃ w, IsUnitGraphRay u K x (c t) t w ∧ (w 0).2 = (z 0).2 := by
    rcases le_total a t with hat | hta
    · exact continue_ray_direction ha hc ha₀ haT.le hz hr step hat ht.2
    obtain ⟨w, hw⟩ := short t ⟨ht₀, ht.2⟩ (hta.trans_lt har)
    obtain ⟨W, hW, hv⟩ := continue_ray_direction ha hc ht₀ ht.2 hw hr step hta haT.le
    have e := hinj ha₀ had (hu' hW) (hu' hz) (left_mem_Icc.mpr ha₀.le)
    exact ⟨w, hw, hv.symm.trans (congrArg Prod.snd e)⟩
  obtain ⟨w, hw, hv⟩ := hex
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have heq := eqOn_graph_integralCurve hd ho hu (convex_Icc 0 t)
    (hZ.2.2.1.mono hsub) hw.2.2.1 (fun s hs => (hu' hZ).2.2.2.1 s (hsub hs))
    (hu' hw).2.2.2.1 (left_mem_Icc.mpr ht.1)
    (Prod.ext (hZ.1.trans hw.1.symm) (hvel.trans hv.symm))
  exact (congrArg Prod.fst (heq (right_mem_Icc.mpr ht.1))).trans hw.2.1

end RemovableSingularityLean.LocalGeometry
