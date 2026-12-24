/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import RemovableSingularityLean.LocalGeometry.MinSurfaceLocal
import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Matching the polar family to a minimizing segment

§2 and §4. At the initial point a minimizer has a one-sided
graph lift. Match the phase there by uniqueness on a closed interval,
then use ambient uniqueness on the full open interval.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane

local notation "Q" => ℝ × ℝ
local notation "State" => E3 × E3

variable {S U : Set E3} {γ β V : ℝ → E3} {x : E3} {t R T : ℝ}

theorem MassChart.project_velocity (c : MassChart S) {a : Plane} (ha : a ∈ c.D)
    (b : Plane) : c.P (fderiv ℝ c.X a b) = b := by
  have he : c.coord ∘ c.X =ᶠ[𝓝 a] id :=
    (c.graph.1.eventually_mem ha).mono fun _ h => c.left _ h
  have h := (c.P.hasFDerivAt.comp a (c.diff ha).hasFDerivAt).sub_const (c.P c.o)
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_id a).congr_of_eventuallyEq he)) b

private theorem mass_minimizer_interior (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (he : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T)
    (ht : t ∈ Ioo 0 T) : MassUnitAt S γ (deriv γ) t := by
  obtain ⟨c, hc, _⟩ := MassChart.exists_at hs hp ho (hm (Ioo_subset_Icc_self ht))
  obtain ⟨a, b, _, _, _, hab, _, _, z, hz, heq⟩ :=
    c.graph.local_geodesic_of_minimizer (ht.1.trans ht.2) hm hl he (Ioo_subset_Icc_self ht)
      (c.near hc)
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at hab
  let Z := fun r => z (r - a)
  have h : ∀ᶠ r in 𝓝 t, γ r = c.X (Z r).1 ∧ MassUnitAt S
      (fun s => c.X (Z s).1) (c.lift Z) r := by
    filter_upwards [eventually_eventually_nhds.mpr hab] with r hr
    have hr' : r ∈ Ioo a b := by
      rw [← interior_Icc]
      exact mem_interior_iff_mem_nhds.mpr hr
    have hri : r - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr hr'.1, sub_lt_sub_right hr'.2 _⟩
    have hrc := Ioo_subset_Icc_self hri
    have hd := (hz.2.2.1 _ hrc).hasDerivAt (Icc_mem_nhds hri.1 hri.2)
    refine ⟨?_, c.of_graph (hz.2.2.2.1 _ hrc) ?_ (hz.2.2.2.2 _ hrc)⟩
    · simpa only [MassChart.X, Z, add_sub_cancel] using (heq _ hrc).symm
    · exact (hd.scomp r ((hasDerivAt_id' r).sub_const a)).congr_deriv (one_smul _ _)
  refine h.self_of_nhds.2.congr (h.mono fun _ hr => hr.1) ?_
  filter_upwards [eventually_eventually_nhds.mpr h] with r hr
  exact (hr.self_of_nhds.2.2.2.1.congr_of_eventuallyEq
    (hr.mono fun _ h' => h'.1)).deriv

private theorem mass_match_initial (c : MassChart S) {z : ℝ → Phase} {a b : Plane}
    (ht : 0 < T) (hz : IsUnitGraphRay c.u c.D a b T z)
    (hX : ∀ s ∈ Icc 0 T, c.X (z s).1 = γ s)
    (h : ∀ᶠ s in 𝓝 0, MassUnitAt S β V s)
    (h0 : β 0 = γ 0) (hv : V 0 = c.lift z 0) :
    ∃ r ∈ Ioo 0 T, γ r = β r ∧ deriv γ r = V r := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr ht.le
  have ha := hz.2.2.2.1 _ h00
  have hx : c.X (z 0).1 = β 0 := (hX _ h00).trans h0.symm
  have hβ : β 0 ∈ c.X '' c.D := ⟨_, ha, hx⟩
  let w := fun r => (c.coord (β r), c.P (V r))
  have hw : w 0 = z 0 := by
    dsimp only [w]
    rw [← hx, hv]
    exact Prod.ext (c.left _ ha) (c.project_velocity ha _)
  have hβ' := tendsto_nhdsWithin_iff.mpr
    ⟨h.self_of_nhds.2.2.1.continuousAt, h.mono fun _ hs => hs.1⟩
  have H : ∀ᶠ r in 𝓝 0, HasDerivAt w (graphSpray c.u (w r)) r ∧
      (w r).1 ∈ c.D ∧ c.X (w r).1 = β r := by
    filter_upwards [hβ'.eventually (c.near hβ), eventually_eventually_nhds.mpr h] with r hr hh
    exact ⟨c.to_graph hr hh, c.coord_mem hr⟩
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhds_iff.mp (H.and h)
  obtain ⟨e, he, he'⟩ := exists_between (lt_min hd ht)
  obtain ⟨hed, het⟩ := lt_min_iff.mp he'
  have hsub : Icc (0 : ℝ) e ⊆ Icc 0 T := Icc_subset_Icc le_rfl het.le
  have hball : Icc (0 : ℝ) e ⊆ ball 0 d := by
    intro u hu
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt hed
  have hzw := eqOn_graph_integralCurve (by simp) c.graph.1 c.graph.2.1 (convex_Icc 0 e)
    (w := w) (hz.2.2.1.mono hsub) (fun _ hs => (hD (hball hs)).1.1.hasDerivWithinAt)
    (fun _ hs => hz.2.2.2.1 _ (hsub hs)) (fun _ hs => (hD (hball hs)).1.2.1)
    (left_mem_Icc.mpr he.le) hw.symm
  obtain ⟨r, hr, hre⟩ := exists_between he
  have heq : γ =ᶠ[𝓝 r] β := by
    filter_upwards [Icc_mem_nhds hr hre] with s hs
    rw [← hX _ (hsub hs), hzw hs]
    exact (hD (hball hs)).1.2.2
  exact ⟨r, ⟨hr, hre.trans het⟩, heq.self_of_nhds,
    ((hD (hball ⟨hr.le, hre.le⟩)).2.2.2.1.congr_of_eventuallyEq heq).deriv⟩

/-- Every positive-duration arclength minimizer runs along a single ray
of the family, including both endpoints. -/
theorem MassFlowOn.match_minimizer {d : ℝ} {F : Q → State} {A : Set ℝ}
    (hF : MassFlowOn S F (Ioo (-d) R)) (hd : 0 < d)
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (ht : T ∈ Ioo 0 R) (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (he : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T)
    (hstart : ∀ v, ‖v‖ = 1 → MassTangent S (γ 0) v → ∃ θ ∈ A, F (0, θ) = (γ 0, v)) :
    ∃ θ ∈ A, ∀ t ∈ Icc 0 T, γ t = (F (t, θ)).1 := by
  have ht0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr ht.1.le
  obtain ⟨c, hc, _⟩ := MassChart.exists_at hs hp ho (hm ht0)
  obtain ⟨a, b, ha, hab, hb, hi, x, y, z, hz, heq⟩ :=
    c.graph.local_geodesic_of_minimizer ht.1 hm hl he ht0 (c.near hc)
  have hzero := le_antisymm (mem_of_mem_nhdsWithin ht0 hi).1 ha
  subst a
  simp only [sub_zero, zero_add] at hz heq
  have hb0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hab.le
  have ha0 := hz.2.2.2.1 _ hb0
  have hv : ‖c.lift z 0‖ = 1 := by
    have hh := (c.graph.2.2.2.2.2 _ ha0 (z 0).2 (z 0).2).trans (hz.2.2.2.2 _ hb0)
    rw [real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow _).symm)
  obtain ⟨θ, hθ, hθ0⟩ := hstart _ hv ((heq _ hb0) ▸ c.tangent ha0 (z 0).2)
  have hsub : Icc (0 : ℝ) T ⊆ Ioo (-d) R :=
    Icc_subset_Ioo (neg_lt_zero.mpr hd) ht.2
  obtain ⟨r, hr, h0, h1⟩ := mass_match_initial c hab hz heq
    (β := fun s => (F (s, θ)).1) (V := fun s => (F (s, θ)).2)
    ((isOpen_Ioo.eventually_mem (hsub ht0)).mono fun _ hs => (hF _ hs θ).1)
    (congrArg Prod.fst hθ0) (congrArg Prod.snd hθ0)
  have hu := mass_unit_unique hs hp ho isOpen_Ioo isPreconnected_Ioo
    (fun _ h => mass_minimizer_interior hs hp ho hm hl he h)
    (fun _ h => (hF _ (hsub (Ioo_subset_Icc_self h)) θ).1)
    (show r ∈ Ioo 0 T from ⟨hr.1, hr.2.trans_le hb⟩) h0 h1
  have hmatch : EqOn γ (fun t => (F (t, θ)).1) (Ioo 0 T) := fun r hr => (hu r hr).1
  exact ⟨θ, hθ, fun _ h => hmatch.of_subset_closure hl.continuousOn
    (fun _ h => (hF _ (hsub h) θ).1.2.2.1.continuousAt.continuousWithinAt)
    Ioo_subset_Icc_self (closure_Ioo ht.1.ne).symm.subset h⟩

end RemovableSingularityLean.OneSidedCurvature
