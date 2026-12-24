/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.ProjectedField
public import RemovableSingularityLean.FiniteGenus.RimSphere
public import RemovableSingularityLean.FiniteGenus.Collar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
# The boundary components of the projected field

§3. Normalize the projected field along the original outer
rim and use the actual unit tangent of any regular arc. The two
normalizations preserve the simple zeros of the boundary equation.
-/

public section

open Set Metric Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {u : E3 → ℝ} {γ : ℝ → E3} {t R ε : ℝ}

/-- The tangential component of the normalized field in a regular
boundary parameter, with no unit speed assumption. -/
@[expose] noncomputable def rimComponent (X : E3 → E3) (γ : ℝ → E3) (t : ℝ) : ℝ :=
  ⟪normalize (X (γ t)), normalize (deriv γ t)⟫

theorem cutField_contDiffAt_arc (hs : embedded_surface S)
    (hγ : ContDiffAt ℝ 1 γ t) (hm : ∀ᶠ s in 𝓝 t, γ s ∈ S)
    (hN : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) (γ t)) :
    ContDiffAt ℝ 1 (cutField hs u ε ∘ γ) t := by
  have hh := cutField_contDiffWithinAt (ε := ε) hs hm.self_of_nhds hN
  exact (hh.comp t (s := γ ⁻¹' S) hγ.contDiffWithinAt (mapsTo_preimage _ _)).contDiffAt hm

theorem cutField_inner_velocity (hs : embedded_surface S)
    (hγ : DifferentiableAt ℝ γ t) (hR : 0 < R)
    (hm : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R) :
    ⟪cutField hs u ε (γ t), deriv γ t⟫ =
      -ε * ⟪normalize (gradient u (γ t)), deriv γ t⟫ := by
  have hx := hm.self_of_nhds.1
  obtain ⟨f, hf⟩ := hs _ hx
  rw [cutField_inner hs hx hf (rim_arc_tangent hγ hR hm hf).1, NormedSpace.normalize,
    real_inner_smul_left, inner_gradient_left]

/-- At each boundary zero of Q the actual normalized tangential
component vanishes to first order for either choice of sign. -/
theorem rimComponent_simple (hs : embedded_surface S)
    (hγ : ContDiffAt ℝ 2 γ t) (hv : deriv γ t ≠ 0) (hR : 0 < R)
    (hm : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R)
    (hN : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) (γ t))
    (hε : ε ≠ 0) (hX : cutField hs u ε (γ t) ≠ 0)
    (hz : ⟪normalize (gradient u (γ t)), deriv γ t⟫ = 0)
    (hd : deriv (fun s => ⟪normalize (gradient u (γ s)), deriv γ s⟫) t ≠ 0) :
    let T := rimComponent (cutField hs u ε) γ
    T t = 0 ∧ DifferentiableAt ℝ T t ∧ deriv T t ≠ 0 := by
  intro T
  let X := cutField hs u ε ∘ γ
  let Q := fun s => ⟪normalize (gradient u (γ s)), deriv γ s⟫
  let k := fun s => -ε * ‖X s‖⁻¹ * ‖deriv γ s‖⁻¹
  have hX' : ContDiffAt ℝ 1 X t := cutField_contDiffAt_arc hs
    (hγ.of_le (by norm_num)) (hm.mono fun _ hy => hy.1) hN
  have hv' : ContDiffAt ℝ 1 (deriv γ) t := hγ.derivWithin (by norm_num)
  have hQ : DifferentiableAt ℝ Q t :=
    (((hN.comp t (hγ.of_le (by norm_num))).inner ℝ hv').differentiableAt one_ne_zero)
  have hk : DifferentiableAt ℝ k t :=
    ((differentiableAt_const (-ε)).mul
      (((hX'.differentiableAt one_ne_zero).norm ℝ hX).inv (norm_ne_zero_iff.mpr hX))).mul
        (((hv'.differentiableAt one_ne_zero).norm ℝ hv).inv (norm_ne_zero_iff.mpr hv))
  have hk' : k t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hε) (inv_ne_zero (norm_ne_zero_iff.mpr hX)))
      (inv_ne_zero (norm_ne_zero_iff.mpr hv))
  have he : T =ᶠ[𝓝 t] fun s => Q s * k s := by
    filter_upwards [hγ.eventually (by norm_num), hm.eventually_nhds] with s hc he'
    change ⟪‖X s‖⁻¹ • X s, ‖deriv γ s‖⁻¹ • deriv γ s⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right]
    have eq : ⟪X s, deriv γ s⟫ = -ε * Q s :=
      cutField_inner_velocity hs (hc.differentiableAt (by norm_num)) hR he'
    rw [eq]
    unfold k
    ring
  have hz' : Q t = 0 := hz
  refine ⟨he.self_of_nhds.trans (by simp only [hz', zero_mul]),
    (hQ.mul hk).congr_of_eventuallyEq he, ?_⟩
  rw [he.deriv_eq]
  exact simple_zero_after_normalization hQ hk hz' hk' hd

/-- Detect a critical point of the boundary restriction from the
actual normalized tangential component of the projected field. -/
theorem rimComponent_zero_iff (hs : embedded_surface S)
    (hγ : DifferentiableAt ℝ γ t) (hv : deriv γ t ≠ 0) (hR : 0 < R)
    (hr : regular_radius S 0 R)
    (hm : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R)
    (hε : ε ≠ 0) (hX : cutField hs u ε (γ t) ≠ 0)
    (hu : DifferentiableAt ℝ u (γ t)) (hg : gradient u (γ t) ≠ 0)
    {z : (insert (0 : E3) (S ∩ closedBall 0 R) : Set E3)} (hz : z.val = γ t) :
    rimComponent (cutField hs u ε) γ t = 0 ↔ z ∈ rim_critical S 0 R u := by
  rw [rim_critical_iff_conormal hs hR hr hγ hv hm hz hu hg]
  change ⟪‖cutField hs u ε (γ t)‖⁻¹ • cutField hs u ε (γ t),
    ‖deriv γ t‖⁻¹ • deriv γ t⟫ = 0 ↔ _
  rw [real_inner_smul_left, real_inner_smul_right, cutField_inner_velocity hs hγ hR hm]
  simp only [mul_eq_zero, inv_eq_zero, norm_eq_zero, neg_eq_zero, hX, hv, hε, false_or]

/-- Simple zeros at the rim for the same generic direction as the
interior saddles. The surface field does not vanish on the rim. -/
theorem simple_spherical_rim_zero.projected {U : E3 × E3 → ℝ} {e x : E3}
    (h : simple_spherical_rim_zero S R U e x)
    (hs : embedded_surface S) (hR : 0 < R) (hε : ε ≠ 0)
    (hN : ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ y ∈ surface_critical S 0 R (fun z => U (z, e)), dist y 0 < R) :
    let X := cutField hs (fun y => U (y, e)) ε
    X x ≠ 0 ∧ ∃ (γ : ℝ → E3) (t : ℝ), γ t = x ∧ ContDiffAt ℝ 2 γ t ∧
      deriv γ t ≠ 0 ∧ (∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R) ∧
      rimComponent X γ t = 0 ∧ DifferentiableAt ℝ (rimComponent X γ) t ∧
        deriv (rimComponent X γ) t ≠ 0 := by
  intro X
  obtain ⟨γ, t, rfl, hc, hv, he, hz, hd⟩ := h
  obtain ⟨hx, hr⟩ := he.self_of_nhds
  have hx' : γ t ∈ S ∩ closedBall (0 : E3) R := ⟨hx, mem_closedBall.mpr hr.le⟩
  have hn : X (γ t) ≠ 0 := fun hzero =>
    (hoff (γ t) ((cutField_zero_iff (u := fun y => U (y, e)) hs hx' hε).mp hzero)).ne hr
  have hN' : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient (fun y => U (y, e))) (γ t) :=
    hN.comp _ (f := fun y => (y, e)) (contDiffAt_id.prodMk contDiffAt_const)
  exact ⟨hn, γ, t, rfl, hc, hv, he, rimComponent_simple hs hc hv hR he hN' hε hn hz hd⟩

end RemovableSingularityLean.FiniteGenus
