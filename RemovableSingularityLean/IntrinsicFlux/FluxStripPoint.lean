/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenPartition

/-!
# Arclength position on the entire strip

§5. Extend the position by zero at unused radial
times. This permits evaluating the same measurable map on the
endpoints of each interval, including ties and both seam angles.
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

/-- Position in a fan, defined on the whole coordinate plane. -/
@[expose] noncomputable def fluxStripPoint (A : Q → E3 × E3)
    (a : ℝ → ℝ ≃o ℝ) (ε l d : ℝ) (z : Q) : E3 :=
  if z.1-l ∈ Ioo 0 (2*d) then fluxLevelPoint A a ε l z.1 z.2 else 0

theorem flux_strip_point {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : fluxContributing S P V d k → ℝ}
    {a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ}
    (hc : FluxLevelCharts S V P d k ν A T ε a) (p : fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let g := fluxStripPoint (A p) (a p) (ε p) l d
    Measurable g ∧
    ∀ r, r-l ∈ Ioo 0 (2*d) →
      Continuous (fun u => g (r,u)) ∧ ∀ u, g (r,a p r u) = (A p (r-l,ε p*u)).1 := by
  intro l g
  let J := {z : Q | z.1-l ∈ Ioo 0 (2*d)}
  let c := fun z : Q => (z.1-l,ε p * (a p z.1).symm z.2)
  let X := fun q => (A p q).1
  let I := {q : Q | q.1 ∈ Ioo 0 (2*d)}
  have hA := (flux_turn_continuous hs hproper ho hd hk hsel p.property).1
  have hX : ContinuousOn X I :=
    fun q hq => (hA q.1 hq q.2).2.fst.continuousAt.continuousWithinAt
  have hc' : Measurable c := (measurable_fst.sub measurable_const).prodMk (measurable_const.mul
    (flux_level_clock (A p) l d (ε p) (a p) (hc.1 p).2.1).2)
  have he (z : Q) (hz : z ∈ J) : g z = X (c z) := ite_eq_left hz
  constructor
  · have hm : MeasurableSet J :=
      measurableSet_Ioo.preimage (measurable_fst.sub measurable_const)
    apply measurable_of_restrict_of_restrict_compl hm
    · have h : J.domRestrict g = J.domRestrict (X ∘ c) := funext fun z => he z z.property
      rw [h]
      exact (continuousOn_iff_continuous_domRestrict.mp hX).measurable.comp
        ((hc'.comp measurable_subtype_coe).subtype_mk (h := fun z : J =>
          show c z ∈ I from z.property))
    have hz : Jᶜ.domRestrict g = fun _ => 0 := funext fun z => ite_eq_right z.property
    rw [hz]
    exact measurable_const
  intro r hr
  have hf : (fun u => g (r,u)) = fun u => X (r-l,ε p * (a p r).symm u) :=
    funext fun u => he (r,u) hr
  rw [hf]
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro u
    exact (hA _ hr _).2.fst.continuousAt.comp (f := fun u => (r-l,ε p * (a p r).symm u))
      (continuousAt_const.prodMk (continuousAt_const.mul (a p r).symm.continuous.continuousAt))
  intro u
  exact (congrFun hf (a p r u)).trans (by simp only [OrderIso.symm_apply_apply,X])

end RemovableSingularityLean.IntrinsicFlux
