/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVSurfaceFlow
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.LocalGeometry.SVApprox
import RemovableSingularityLean.LocalGeometry.SVContinuity
import RemovableSingularityLean.LocalGeometry.JOCoercive

/-!
# Lipschitz stability on the surface

§2. Approximate a compact Lipschitz speed by a single
sequence of normal velocities. The sign is obtained from stability
of the sum of the extensions, preserving all cross terms. The two
sides of the curvature estimate are integrable before comparison.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M S W : Set E3} {N : E3 → E3} {X : Plane → E3} {F : E3 → E3 → ℝ}
variable {A : E3 → E3 →L[ℝ] E3} {f : E3 → Fin 2 → E3}
variable {x : Plane} {y : E3} {u : E3 → ℝ}
variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "M₀" => (S ⊓ W)
local notation "a" => svShape M₀ N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)
local notation "Q₀" => (fun y => svQuadratic F M₀ N f (y,svJet M₀ N u y))
open scoped Manifold
local notation "g" => (fun y => gapTangentialGradient M₀ (N y) u y)
local notation "B₁" => (fun y => σ y * u y ^ 2)
local notation "B₂" => (fun y => ‖g y‖ ^ 2 + u y ^ 2)

theorem sv_surface_lipschitz
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0})
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hdata : ∀ y ∈ M₀, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hstable : stable F S (Ω \ {0}))
    (hu : HasCompactSupport ((S ∩ W).domRestrict u)) (hLip : ∃ C, LipschitzOnWith C u M₀) :
    IntegrableOn Q₀ M₀ μ ∧ 0 ≤ (∫ y in M₀, Q₀ y ∂μ) ∧
    IntegrableOn B₁ M₀ μ ∧ IntegrableOn B₂ M₀ μ := by
  obtain ⟨hm,hμ⟩ := sv_window_measure hl hb hstat ho hkW hw
  have hcov := sv_cover hs ho hN hn
  have hreg (y) (hy : y ∈ M₀) := hg y (hw (subset_closure hy.2)).1 _
    (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero))
  obtain ⟨v,Y,k,C,hk,hkm,hv,ht⟩ := sv_approx hm ho inter_subset_right hcov hu hLip
  have hvc n := sv_smooth_continuous hcov hN (hv n).1
  have hb' n := (hv n).2.2.2.2.2
  have hs' n := (hv n).2.2.2.2.1
  have hlim := sv_limit hm hμ (sv_quadratic_continuous hcov hreg hdata)
    (by intro y _; simp [svQuadratic]) hk hkm hvc hb' hs' ht
  refine ⟨hlim.1, ?_, ?_⟩
  · apply ge_of_tendsto hlim.2
    exact Eventually.of_forall fun n => sv_surface_nonneg hl hb hh hg hs hstat ho hkW hw hN hn
      hdata hstable (hv n).1 (hv n).2.1 (hv n).2.2.1 (hv n).2.2.2.1 hk hkm (hs' n)
  · have hσ := (sv_continuity hcov hreg hdata).2.2
    let T := M₀ ×ˢ (univ : Set (ℝ × E3))
    have hp : MapsTo Prod.fst T M₀ := fun _ hz => hz.1
    have hc : ContinuousOn (fun z : E3 × (ℝ × E3) => z.2.1) T :=
      continuous_snd.fst.continuousOn
    have hd : ContinuousOn (fun z : E3 × (ℝ × E3) => z.2.2) T :=
      continuous_snd.snd.continuousOn
    exact ⟨(sv_limit hm hμ ((hσ.comp continuousOn_fst hp).mul (hc.pow 2))
      (by intro y _; simp) hk hkm hvc hb' hs' ht).1,
      (sv_limit hm hμ ((hd.norm.pow 2).add (hc.pow 2))
        (by intro y _; simp) hk hkm hvc hb' hs' ht).1⟩

/-- Curvature control for every compactly supported Lipschitz test
in the oriented window. The same constant works across the atlas. -/
theorem sv_surface_stability
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0})
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hstable : stable F S (Ω \ {0}))
    (hL : 0 ≤ L)
    (h₂ : ∀ y ∈ M₀, ‖D (D (Function.uncurry F)) (y,N y)‖ ≤ L)
    (h₃ : ∀ y ∈ M₀, ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,N y)‖ ≤ L)
    (hell : ∀ y ∈ M₀, ∀ v, ⟪N y,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (y,N y) v v) :
    ∃ e : E3 → Fin 2 → E3,
      (∀ y ∈ M₀, ‖N y‖ = 1 ∧
        (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
        Orthonormal ℝ (e y) ∧ (∀ i, ⟪N y,e y i⟫ = 0) ∧
        joCurvature F (y,N y) (e y) (fun i => a y (e y i)) = 0) ∧
      ∀ φ : E3 → ℝ, HasCompactSupport ((S ∩ W).domRestrict φ) →
        (∃ C, LipschitzOnWith C φ M₀) →
        let Q := fun y => svQuadratic F M₀ N e (y,svJet M₀ N φ y)
        let B := fun y => (∑ i, ‖a y (e y i)‖ ^ 2) * φ y ^ 2
        let E := fun y => ‖gapTangentialGradient M₀ (N y) φ y‖ ^ 2 + φ y ^ 2
        IntegrableOn Q M₀ μ ∧ 0 ≤ (∫ y in M₀, Q y ∂μ) ∧
        IntegrableOn B M₀ μ ∧ IntegrableOn E M₀ μ ∧
        (∫ y in M₀, B y ∂μ) ≤ ((L ^ 2 / l + 3 * L) / (l / 2)) * ∫ y in M₀, E y ∂μ := by
  obtain ⟨hm,_⟩ := sv_window_measure hl hb hstat ho hkW hw
  have hcov := sv_cover hs ho hN hn
  have hreg (y) (hy : y ∈ M₀) := hg y (hw (subset_closure hy.2)).1 _
    (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero))
  obtain ⟨f, hdata⟩ := sv_surface_fields (M := M₀) hl hb hh hg hs hstat
    (fun _ hy => ⟨hy.1,(hw (subset_closure hy.2)).1⟩) hcov
  refine ⟨f,hdata,?_⟩
  intro φ hu hLip Q B E
  obtain ⟨hQ,hpos,hW,hE⟩ := sv_surface_lipschitz hl hb hh hg hs hstat ho hkW hw hN hn
    hdata hstable hu hLip
  refine ⟨hQ,hpos,hW,hE,?_⟩
  have ha := ae_restrict_mem («μ» := μ) hm
  refine jo_coercive_of_form (X := id) (N := N) (F := F)
    (e := f) (A := fun y i => a y (f y i)) hl hL
    (ha.mono fun y hy => hreg y hy) (ha.mono fun y hy => h₂ y hy)
    (ha.mono fun y hy => h₃ y hy) (ha.mono fun y hy => hell y hy)
    (ha.mono fun y hy => (hdata y hy).1) (ha.mono fun y hy => (hdata y hy).2.2.2.1)
    ?_ φ (fun y => gapTangentialGradient M₀ (N y) φ y) hQ hW hE hpos
  filter_upwards [ha] with y hy
  intro i
  obtain ⟨_,hsym,hz,_⟩ := hdata y hy
  rw [← hsym, hz, inner_zero_left]

end RemovableSingularityLean.LocalGeometry
