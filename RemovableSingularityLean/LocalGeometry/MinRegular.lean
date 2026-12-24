/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinBranch
public import RemovableSingularityLean.LocalGeometry.GraphShape
import RemovableSingularityLean.LocalGeometry.MinSeedAngle
import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import RemovableSingularityLean.LocalGeometry.PolarEndpoint
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regular branches from a graph curvature bound

§2. Before the uniform conjugate radius, the polar inverse of
each unit ray supplies radial and initial velocity coordinates. Lifting
nearby initial velocities to angles and using uniqueness of the spray
identifies this branch on a neighborhood in the space of ray data.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A polar inverse near one angle recovers every nearby triple of
length, initial velocity and endpoint carried by a graph ray. -/
private theorem eventually_graphRayEnds_polar {U K : Set E} {u : E → ℝ}
    {x y a b v₀ : E} {T R : ℝ} {F : ℝ × ℝ → E} {G : E → ℝ × ℝ}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hKU : K ⊆ U) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (hv : v₀ = (rayInitial u x a b 0).2)
    (hpar : ∀ᶠ q in 𝓝 (T, (0 : ℝ)), G (F q) = q ∧ ∃ c : ℝ → E × E,
      IsUnitGraphRay u U x (F q) q.1 c ∧ (c 0).2 = (rayInitial u x a b q.2).2) :
    ∀ᶠ p in 𝓝 (T, v₀, y), p ∈ graphRayEnds u K x R →
      (G p.2.2).1 = p.1 ∧ (rayInitial u x a b (G p.2.2).2).2 = p.2.1 := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hpar
  have ha₀ : ∀ᶠ p in 𝓝 (T, v₀, y), p.1 ∈ A :=
    continuousAt_fst.eventually (eventually_mem_set.mpr hA)
  have hb₀ : ∀ᶠ p in 𝓝 (T, v₀, y), graphMetric (fderiv ℝ u x) p.2.1 p.2.1 = 1 →
      ∃ θ ∈ B, (x, p.2.1) = rayInitial u x a b θ := by
    have ht : Tendsto (fun p : ℝ × E × E => p.2.1) (𝓝 (T, v₀, y)) (𝓝 v₀) :=
      continuousAt_snd.fst
    rw [hv] at ht ⊢
    exact ht.eventually (eventually_rayInitial (u := u) (x := x) hd ha hb hab hB)
  filter_upwards [ha₀, hb₀] with p ht hθ
  rintro ⟨htR, w, hwx, hwv, hwy, hw, hwK, hw1⟩
  have ht0 := left_mem_Icc.mpr htR.1
  obtain ⟨θ, hθB, he⟩ := hθ (by simpa only [hwx, hwv] using hw1 0 ht0)
  obtain ⟨hleft, c, ⟨hcx, hcy, hc, hcU, _⟩, hcv⟩ := hAB
    (show (p.1, θ) ∈ A ×ˢ B from ⟨ht, hθB⟩)
  have h0 : w 0 = c 0 :=
    Prod.ext (hwx.trans hcx.symm) (hwv.trans ((congrArg Prod.snd he).trans hcv.symm))
  have heq := eqOn_graph_integralCurve hd ho hu (convex_Icc 0 p.1) hw hc
    (fun s hs => hKU (hwK s hs)) hcU ht0 h0
  have hy : p.2.2 = F (p.1, θ) :=
    hwy.symm.trans ((congrArg Prod.fst (heq (right_mem_Icc.mpr htR.1))).trans hcy)
  rw [hy, hleft]
  exact ⟨rfl, (congrArg Prod.snd he).symm⟩

/-- An upper bound for the Gauss curvature fixes a common radius for
regular inverse branches along all unit rays in the prescribed set. -/
theorem exists_regular_graph_rays (C : ℝ) :
    ∃ r > 0, ∀ {U K : Set E} {u : E → ℝ} {x : E} {R : ℝ},
      Module.finrank ℝ E = 2 → IsOpen U → ContDiffOn ℝ 2 u U → K ⊆ U → R ≤ r →
      (∀ y ∈ K, graphGauss (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) ≤ C) →
      HasRegularGraphRays u U K x R := by
  obtain ⟨r, hr, hreg⟩ := exists_polar_endpoint_radius (E := E) C
  refine ⟨r, hr, ?_⟩
  intro U K u x R hd ho hu hKU hR hK T y z hT hTR hz
  obtain ⟨hx, hy, hz, hzK, hz1⟩ := hz
  subst x y
  have ht0 := left_mem_Icc.mpr hT.le
  obtain ⟨a, b, F, W, V, G, ha, hb, hab, heq, hF, _, _, hV, hyV, _, hG, hGy,
    hleft, hrad, hgrad, hdata⟩ := hreg hd ho hu hT (hTR.le.trans hR) hz
      (fun s hs => hKU (hzK s hs)) (hz1 0 ht0) (fun s hs => hK _ (hzK s hs))
  let v := fun q => (rayInitial u (z 0).1 a b (G q).2).2
  have hbr : ∀ᶠ q in 𝓝 (z T).1, 0 < (G q).1 ∧ ∃ c : ℝ → E × E,
      IsUnitGraphRay u U (z 0).1 q (G q).1 c ∧ (c 0).2 = v q ∧
      ∀ w, fderiv ℝ (fun y => (G y).1) q w =
        graphMetric (fderiv ℝ u q) (c (G q).1).2 w := by
    filter_upwards [hV.eventually_mem hyV] with q hq
    obtain ⟨hend, hpos, hi, hc, hcU, hg⟩ := hdata q hq
    let c := fun s => (F (s, (G q).2), W (s, (G q).2))
    have hc0 : c 0 = rayInitial u (z 0).1 a b (G q).2 := hi
    have hstart := congrArg Prod.fst hc0
    refine ⟨hpos, c, ⟨hstart, hend, hc, hcU, ?_⟩, congrArg Prod.snd hc0, hg⟩
    intro s hs
    refine (graphMetric_eq_initial_of_graphSpray (z := c) ho hu hc hcU s hs).trans ?_
    simp only [hc0, rayInitial, graphMetric_graphBasis, real_inner_self_eq_norm_sq,
      (ray_orthonormal ha hb hab (G q).2).1, one_pow]
  have hv : ContDiffAt ℝ 1 v (z T).1 :=
    ((contDiff_rayInitial u (z 0).1 a b).contDiffAt.comp _
      (hG.contDiffAt (hV.mem_nhds hyV)).snd).snd
  refine ⟨_, v, congrArg Prod.fst hGy, hrad.contDiffAt (hV.mem_nhds hyV), hv, hgrad, hbr, ?_⟩
  have hv0 : (z 0).2 = (rayInitial u (z 0).1 a b 0).2 := by
    have h := (hdata _ hyV).2.2.1
    rw [hGy] at h
    exact congrArg Prod.snd ((heq _ ht0).symm.trans h)
  refine eventually_graphRayEnds_polar (F := F) hd ho hu hKU ha hb hab hv0 ?_
  have hlim : Tendsto F (𝓝 (T, 0)) (𝓝 (z T).1) := by
    rw [← show F (T, 0) = (z T).1 from congrArg Prod.fst (heq T (right_mem_Icc.mpr hT.le))]
    exact hF.continuousAt
  filter_upwards [hleft, hlim.eventually hbr] with q hq hbq
  obtain ⟨_, c, hc, hcv, _⟩ := hbq
  unfold v at hcv
  rw [hq] at hc hcv
  exact ⟨hq, c, hc, hcv⟩

end RemovableSingularityLean.LocalGeometry
