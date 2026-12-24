/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowLocal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-!
# Restarting a family of surface geodesics

§2 and §4. A restart can use a different graph at
each angle. Uniqueness identifies the new family locally with the
restart in a single fixed chart, giving joint C¹ regularity.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane

local notation "Args" => (ℝ × E3 × E3)
local notation "Q" => ℝ × ℝ
local notation "State" => E3 × E3

variable {S U K : Set E3} {γ β V W : ℝ → E3} {t s R : ℝ} {I : Set ℝ}

theorem mass_unit_unique (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hi : IsOpen I) (hc : IsPreconnected I)
    (h : ∀ t ∈ I, MassUnitAt S γ V t) (h' : ∀ t ∈ I, MassUnitAt S β W t)
    (ht : t ∈ I) (he : γ t = β t) (hv : V t = W t) :
    ∀ r ∈ I, γ r = β r ∧ V r = W r := by
  let A := interior {s | γ s = β s ∧ V s = W s}
  have local_eq (s : ℝ) (hs' : s ∈ I) (he : γ s = β s) (hv : V s = W s) : s ∈ A := by
    obtain ⟨c, hx, _⟩ := MassChart.exists_at hs hp ho (h s hs').1
    have hu := c.unique hx ((hi.eventually_mem hs').mono h) ((hi.eventually_mem hs').mono h')
      he hv
    exact mem_interior_iff_mem_nhds.mpr (hu.1.and hu.2)
  suffices hh : I ⊆ A from fun _ hr => interior_subset (hh hr)
  refine hc.subset_of_closure_inter_subset isOpen_interior ⟨t, ht, local_eq t ht he hv⟩ ?_
  rintro r ⟨hr, hr'⟩
  have hd := (h r hr').2.2.1.continuousAt
  have hd' := (h' r hr').2.2.1.continuousAt
  obtain ⟨_, ha, _⟩ := (h r hr').2.2.2
  obtain ⟨_, ha', _⟩ := (h' r hr').2.2.2
  have eq (f g : ℝ → E3) (hf : ContinuousAt f r) (hg : ContinuousAt g r)
      (heq : EqOn f g A) : f r = g r := by
    by_contra hn
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.mp hr _
      ((hf.sub hg).eventually_ne (sub_ne_zero.mpr hn))
    exact hu (sub_eq_zero.mpr (heq hu'))
  exact local_eq r hr' (eq γ β hd hd' fun _ h => (interior_subset h).1)
    (eq V W ha.continuousAt ha'.continuousAt fun _ h => (interior_subset h).2)

theorem MassUnitAt.shift (h : MassUnitAt S γ V (t - s)) :
    MassUnitAt S (fun r => γ (r - s)) (fun r => V (r - s)) t := by
  obtain ⟨hm, hn, hd, a, ha, ho⟩ := h
  have he := (hasDerivAt_id' t).sub_const s
  exact ⟨hm, hn, (hd.scomp t he).congr_deriv (one_smul _ _),
    a, (ha.scomp t he).congr_deriv (one_smul _ _), ho⟩

/-- Position and velocity depend C¹ on time and angle, on an open interval
that may extend a little beyond each endpoint of interest. -/
@[expose] def MassFlowOn (S : Set E3) (F : Q → State) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ θ : ℝ,
    MassUnitAt S (fun r => (F (r, θ)).1) (fun r => (F (r, θ)).2) t ∧
    ContDiffAt ℝ 1 F (t, θ)

theorem MassFlowOn.unique {F G : Q → State} (h : MassFlowOn S F I)
    (h' : MassFlowOn S G I) (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hi : IsOpen I) (hc : IsPreconnected I) (ht : t ∈ I)
    (he : ∀ θ, F (t, θ) = G (t, θ)) : ∀ r ∈ I, ∀ θ, F (r, θ) = G (r, θ) := by
  intro r hr θ
  obtain ⟨ha, hb⟩ := mass_unit_unique hs hp ho hi hc
    (fun s h' => (h s h' θ).1) (fun s hx => (h' s hx θ).1) ht
    (congrArg Prod.fst (he θ)) (congrArg Prod.snd (he θ)) r hr
  exact Prod.ext ha hb

theorem mass_local_family (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact K) (hks : K ⊆ S) :
    ∃ R : ℝ, 0 < R ∧ ∀ (s : ℝ) (f : ℝ → State), ContDiff ℝ 1 f →
      (∀ θ, (f θ).1 ∈ K ∧ ‖(f θ).2‖ = 1 ∧ MassTangent S (f θ).1 (f θ).2) →
      ∃ F : Q → State, (∀ θ, F (s, θ) = f θ) ∧ MassFlowOn S F (Ioo (s - R) (s + R)) := by
  obtain ⟨R, hr, hw⟩ := mass_flow_window hs hp ho hk hks
  refine ⟨R, hr, fun s f hf h => ?_⟩
  choose Φ hΦ using fun θ => hw _ (h θ).1
  let G (θ : ℝ) (p : Q) := Φ θ (p.1 - s, f p.2)
  let F (p : Q) := G p.2 p
  let I := Ioo (s - R) (s + R)
  have ht : s ∈ I := ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
  have H (θ : ℝ) : ∀ᶠ φ in 𝓝 θ, G θ (s, φ) = f φ ∧ ∀ t ∈ I,
      MassUnitAt S (fun r => (G θ (r, φ)).1) (fun r => (G θ (r, φ)).2) t ∧
      ContDiffAt ℝ 1 (G θ) (t, φ) := by
    have Hf : Tendsto (fun u => (f u).1) (𝓝 θ) (𝓝[S] (f θ).1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf.continuous.fst.continuousAt,
        Eventually.of_forall fun _ => hks (h _).1⟩
    filter_upwards [Hf.eventually (hΦ θ)] with φ hφ
    obtain ⟨h0, h1⟩ := hφ _ (h φ).2.1 (h φ).2.2
    refine ⟨by simpa only [G, sub_self] using h0, ?_⟩
    intro t hti
    obtain ⟨ha, hb⟩ := h1 (t - s) ⟨by linarith [hti.1], by linarith [hti.2]⟩
    have hd : ContDiff ℝ 1 (fun p : Q => (p.1 - s, f p.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk (hf.comp contDiff_snd)
    exact ⟨ha.shift, hb.comp (t, φ) hd.contDiffAt⟩
  refine ⟨F, fun θ => (H θ).self_of_nhds.1, ?_⟩
  intro t hti θ
  refine ⟨((H θ).self_of_nhds.2 t hti).1, ?_⟩
  apply ((H θ).self_of_nhds.2 t hti).2.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hti),
    continuousAt_snd.eventually (H θ)] with p hp' hθ
  have hφ := (H p.2).self_of_nhds
  have he := hφ.1.trans hθ.1.symm
  have hu := mass_unit_unique hs hp ho isOpen_Ioo isPreconnected_Ioo
    (fun u hu => (hφ.2 u hu).1) (fun u hu => (hθ.2 u hu).1) ht
    (congrArg Prod.fst he) (congrArg Prod.snd he) p.1 hp'
  exact Prod.ext hu.1 hu.2

variable {F G : Q → State}

private theorem MassFlowOn.local_congr (h : MassFlowOn S F I) (ht : t ∈ I)
    {θ : ℝ} (he : G =ᶠ[𝓝 (t, θ)] F) :
    MassUnitAt S (fun r => (G (r, θ)).1) (fun r => (G (r, θ)).2) t ∧
    ContDiffAt ℝ 1 G (t, θ) := by
  have he' : ∀ᶠ r in 𝓝 t, G (r, θ) = F (r, θ) :=
    (continuousAt_id.prodMk continuousAt_const).eventually he
  exact ⟨(h t ht θ).1.congr (he'.mono fun _ he => congrArg Prod.fst he)
    (he'.mono fun _ he => congrArg Prod.snd he),
    (h t ht θ).2.congr_of_eventuallyEq he⟩

theorem MassFlowOn.glue {a b d : ℝ}
    (h : MassFlowOn S F (Ioo a b)) (h' : MassFlowOn S G (Ioo (s - d) (s + d)))
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (ht : s ∈ Ioo a b) (hd : 0 < d) (he : ∀ θ, F (s, θ) = G (s, θ)) :
    MassFlowOn S (fun p => if p.1 ≤ s then F p else G p) (Ioo a (s + d)) := by
  let J := Ioo (s - d) (s + d)
  let A := Ioo a b ∩ J
  have hA : s ∈ A := ⟨ht, sub_lt_self _ hd, lt_add_of_pos_right _ hd⟩
  have H : MassFlowOn S F A := fun u hu => h u hu.1
  have H' : MassFlowOn S G A := fun u hu => h' u hu.2
  have hc : IsPreconnected A :=
    ((convex_Ioo a b).inter (convex_Ioo (s - d) (s + d))).isPreconnected
  have heq := H.unique H' hs hp ho (isOpen_Ioo.inter isOpen_Ioo) hc hA he
  intro t hti θ
  by_cases hts : t < s
  · apply h.local_congr (G := fun p => if p.1 ≤ s then F p else G p) (θ := θ)
      ⟨hti.1, hts.trans ht.2⟩
    filter_upwards [continuousAt_fst.eventually (isOpen_Iio.eventually_mem hts)] with p hp'
    exact ite_eq_left (le_of_lt hp')
  have hj : t ∈ J := ⟨(sub_lt_self _ hd).trans_le (le_of_not_gt hts), hti.2⟩
  apply h'.local_congr (G := fun p => if p.1 ≤ s then F p else G p) (θ := θ) hj
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hj),
    continuousAt_fst.eventually (isOpen_Ioi.eventually_mem hti.1)] with p hp' ha
  split
  next hps => exact heq p.1 ⟨⟨ha, hps.trans_lt ht.2⟩, hp'⟩ p.2
  · rfl

end RemovableSingularityLean.OneSidedCurvature
