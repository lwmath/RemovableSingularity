/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CriticalCut
public import RemovableSingularityLean.FiniteGenus.Tangencies
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parametrizing the actual outer boundary

§3. Complete the transverse differentials of the
surface equation and the radius to obtain regular arcs near the rim.
The boundary equation is unchanged by a nonzero speed factor.
-/

public section

open Set Metric Filter Topology NormedSpace
open scoped RealInnerProductSpace ContDiff Manifold

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {p x : E3} {R : ℝ} {γ : ℝ → E3}

local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "Γ" => outer_rim S p R

/-- A regular arc through any point of the transverse intersection,
with an affine left inverse along the arc and local coverage of the rim. -/
theorem exists_rim_arc (hs : embedded_surface S) (hR : 0 < R)
    (hr : regular_radius S p R) (hx : x ∈ S) (hd : dist x p = R) :
    ∃ (γ : ℝ → E3) (Q : E3 →L[ℝ] ℝ), γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧
      (∀ᶠ s in 𝓝 0, γ s ∈ S ∧ dist (γ s) p = R ∧ Q (γ s - x) = s) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → dist y p = R → γ (Q (y - x)) = y := by
  obtain ⟨f, hf⟩ := hs x hx
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  obtain ⟨hfd, hL⟩ := strict_surface_equation hf
  have hxp : x ≠ p := dist_pos.mp (hd.symm ▸ hR)
  have hc' : ContDiffAt ℝ 2 (fun y => dist y p) x := contDiffAt_id.dist ℝ contDiffAt_const hxp
  let L := (fderiv ℝ f x).prod (fderiv ℝ (fun y => dist y p) x)
  obtain ⟨v, hv, hv'⟩ := hr x hx hd f hf
  have ht : Function.Surjective L := transverse_coordinates hL hv hv'
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ) ht (by simp [E3, Module.finrank_prod])
  let F : E3 → (ℝ × ℝ) × ℝ := fun y => ((f y, dist y p), Q (y - x))
  let A := (LinearEquiv.ofBijective (L.prod Q).toLinearMap hQ).toContinuousLinearEquiv
  have hF : ContDiffAt ℝ 2 F x :=
    (hc.prodMk hc').prodMk (Q.contDiff.contDiffAt.comp x (f := fun y => y - x)
      (contDiffAt_id.sub contDiffAt_const))
  have hA : HasFDerivAt F (A : E3 →L[ℝ] (ℝ × ℝ) × ℝ) x :=
    (hfd.hasFDerivAt.prodMk (hc'.differentiableAt (by norm_num)).hasFDerivAt).prodMk
      (Q.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hstrict := hF.hasStrictFDerivAt hA h2
  let G := hF.localInverse hA h2
  let γ : ℝ → E3 := fun a => G ((0, R), a)
  have he : F x = ((0, R), (0 : ℝ)) :=
    Prod.ext (Prod.ext (hf.2.2.self_of_nhds.mp hx) hd) (by change Q (x - x) = 0; simp)
  have hg : ContDiffAt ℝ 2 G ((0, R), 0) := he ▸ hF.to_localInverse hA h2
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    hg.comp 0 (f := Prod.mk (0, R)) (contDiffAt_const.prodMk contDiffAt_id)
  have hγx : γ 0 = x := by
    unfold γ
    rw [← he]
    exact hF.localInverse_apply_image hA h2
  refine ⟨γ, Q, hγx, hγ, ?_, ?_⟩
  · have hright : ∀ᶠ z in 𝓝 ((0, R), (0 : ℝ)), F (G z) = z := he ▸ hstrict.eventually_right_inverse
    have hu := hγ.continuousAt.tendsto
    rw [hγx] at hu
    filter_upwards [hu.eventually hf.2.2,
      (continuous_const.prodMk continuous_id |>.tendsto (0 : ℝ)).eventually hright] with a ha ha'
    exact ⟨ha.mpr (congrArg Prod.fst (congrArg Prod.fst ha')),
      congrArg Prod.snd (congrArg Prod.fst ha'), congrArg Prod.snd ha'⟩
  · filter_upwards [hf.2.2, hstrict.eventually_left_inverse] with y hy hy' hs' hd'
    change G ((f y, dist y p), Q (y - x)) = y at hy'
    rw [hy.mp hs', hd'] at hy'
    exact hy'

private theorem tangent_line {L M : E3 →L[ℝ] ℝ}
    (ht : Function.Surjective (L.prod M)) {v : E3} (hv : v ≠ 0)
    (hl : L v = 0) (hm : M v = 0) {w : E3} (hw : L w = 0) (hw' : M w = 0) :
    ∃ t : ℝ, t • v = w := by
  let A := (L.prod M).toLinearMap
  have hr := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht, finrank_top] at hr
  have hr' : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    have he : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    rw [he, show Module.finrank ℝ E3 = 3 from finrank_euclideanSpace_fin] at hr
    omega
  have he : ℝ ∙ v = LinearMap.ker A := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (show A v = 0 from Prod.ext hl hm)
    · rw [finrank_span_singleton hv, hr']
  have hu : w ∈ LinearMap.ker A := show A w = 0 from Prod.ext hw hw'
  rw [← he] at hu
  exact Submodule.mem_span_singleton.mp hu

/-- An affine chart inverse guarantees a nonzero tangent vector. -/
theorem rim_arc_regular {Q : E3 →L[ℝ] ℝ} {a : ℝ} (hc : DifferentiableAt ℝ γ a)
    (he : ∀ᶠ s in 𝓝 a, Q (γ s - x) = s) : deriv γ a ≠ 0 := by
  have hd := Q.hasFDerivAt.comp_hasDerivAt a (hc.hasDerivAt.sub_const x)
  have he' : (Q ∘ (fun s => γ s - x)) =ᶠ[𝓝 a] id := he
  have hq : Q (deriv γ a) = 1 := hd.unique ((hasDerivAt_id a).congr_of_eventuallyEq he')
  intro hz
  rw [hz, map_zero] at hq
  exact zero_ne_one hq

/-- The velocity of a regular boundary arc is annihilated by both
defining differentials. -/
theorem rim_arc_tangent {a : ℝ} (hc : DifferentiableAt ℝ γ a)
    (hR : 0 < R) (he : ∀ᶠ s in 𝓝 a, γ s ∈ S ∧ dist (γ s) p = R)
    {f : E3 → ℝ} (hf : defines_surface_at 2 f S (γ a)) :
    fderiv ℝ f (γ a) (deriv γ a) = 0 ∧
      fderiv ℝ (fun y => dist y p) (γ a) (deriv γ a) = 0 := by
  have hp : γ a ≠ p := dist_pos.mp (he.self_of_nhds.2.symm ▸ hR)
  have hg : DifferentiableAt ℝ (fun y => dist y p) (γ a) :=
    (show ContDiffAt ℝ 1 (fun y => dist y p) (γ a) from
      contDiffAt_id.dist ℝ contDiffAt_const hp).differentiableAt one_ne_zero
  have hzero : f ∘ γ =ᶠ[𝓝 a] fun _ => 0 :=
    (he.and (hc.continuousAt.eventually hf.2.2)).mono fun _ h => h.2.mp h.1.1
  have hdist : (fun y => dist y p) ∘ γ =ᶠ[𝓝 a] fun _ => R := he.mono fun _ h => h.2
  exact ⟨((strict_surface_equation hf).1.hasFDerivAt.comp_hasDerivAt a hc.hasDerivAt).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hzero),
    (hg.hasFDerivAt.comp_hasDerivAt a hc.hasDerivAt).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq hdist)⟩

/-- The actual critical set on Γ in a regular arc. There is no need to
impose unit speed in the scalar boundary equation. -/
theorem rim_critical_iff_arc {u : E3 → ℝ} {a : ℝ} {z : K}
    (hs : embedded_surface S) (hR : 0 < R) (hr : regular_radius S p R)
    (hc : DifferentiableAt ℝ γ a) (hv : deriv γ a ≠ 0)
    (he : ∀ᶠ s in 𝓝 a, γ s ∈ S ∧ dist (γ s) p = R)
    (hz : z.val = γ a) (hu : DifferentiableAt ℝ u (γ a)) :
    z ∈ rim_critical S p R u ↔ deriv (u ∘ γ) a = 0 := by
  obtain ⟨hy, hd⟩ := he.self_of_nhds
  have hb : z ∈ Γ := by change dist z.val p = R; rw [hz, hd]
  rw [(hu.hasFDerivAt.comp_hasDerivAt a hc.hasDerivAt).deriv]
  constructor
  · rintro ⟨_, f, hf, hh⟩
    rw [hz] at hf hh
    obtain ⟨h₁, h₂⟩ := rim_arc_tangent hc hR he hf
    exact hh _ h₁ h₂
  · intro h
    obtain ⟨f, hf⟩ := hs (γ a) hy
    refine ⟨hb, f, hz.symm ▸ hf, ?_⟩
    rw [hz]
    intro w hw hw'
    obtain ⟨v, h₁, h₂⟩ := hr _ hy hd _ hf
    have ht := transverse_coordinates (strict_surface_equation hf).2 h₁ h₂
    obtain ⟨h₃, h₄⟩ := rim_arc_tangent hc hR he hf
    obtain ⟨t, rfl⟩ := tangent_line ht hv h₃ h₄ hw hw'
    rw [map_smul, h, smul_zero]

/-- The normalized boundary equation detects precisely the critical
points of the restricted height. -/
theorem rim_critical_iff_conormal {u : E3 → ℝ} {a : ℝ} {z : K}
    (hs : embedded_surface S) (hR : 0 < R) (hr : regular_radius S p R)
    (hc : DifferentiableAt ℝ γ a) (hv : deriv γ a ≠ 0)
    (he : ∀ᶠ s in 𝓝 a, γ s ∈ S ∧ dist (γ s) p = R)
    (hz : z.val = γ a) (hu : DifferentiableAt ℝ u (γ a)) (hg : gradient u (γ a) ≠ 0) :
    z ∈ rim_critical S p R u ↔ ⟪normalize (gradient u (γ a)), deriv γ a⟫ = 0 :=
  (rim_critical_iff_arc hs hR hr hc hv he hz hu).trans
    (critical_boundary_iff (T := deriv γ) hu hc.hasDerivAt hg)

end RemovableSingularityLean.FiniteGenus
