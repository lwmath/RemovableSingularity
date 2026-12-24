/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import RemovableSingularityLean.OneSidedCurvature.TubeProductJet
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Tangential gradient of the cutoff product

§5. Apply the surface product rule in each locally oriented
window and identify its projected derivatives with the base gradients.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature

theorem flux_cut_product_ae {S : Set E3} {f χ : E3 → ℝ} (hs : embedded_surface S)
    (hf : LocallyLipschitzOn S f) (hc : LocallyLipschitzOn S χ) :
    ∀ᵐ x ∂(surfaceMeasure E3).restrict S,
      ‖gapBaseGradient S (fun z => f z * χ z) x‖ ≤
        |χ x| * ‖gapBaseGradient S f x‖ + |f x| * ‖gapBaseGradient S χ x‖ := by
  choose O N ho hx hN hn using fun x : S => higher_lip_cover hs x x.property
  apply ae_restrict_of_open_cover ho (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩)
  intro p
  have ha := tube_product_jets (sv_cover hs (ho p) (hN p) (hn p))
    (hf.mono inter_subset_left) (hc.mono inter_subset_left)
  filter_upwards [ha,ae_restrict_mem ((measurableSet_gap_surface hs).inter
    (ho p).measurableSet)] with x h hxp
  have hj (u) : (svJet (S ∩ O p) (N p) u x).2 = gapBaseGradient S u x :=
    congrArg Prod.snd (higher_lip_jet hs (ho p) hxp (hn p x hxp) u).symm
  have he := h.1
  rw [hj,hj,hj] at he
  change ‖gapBaseGradient S (f * χ) x‖ ≤ _
  rw [he,add_comm]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs])

end RemovableSingularityLean.IntrinsicFlux
