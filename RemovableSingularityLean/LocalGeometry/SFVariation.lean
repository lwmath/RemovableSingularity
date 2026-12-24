/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFIdentity
public import RemovableSingularityLean.LocalGeometry.SFPatchFlow
public import RemovableSingularityLean.LocalGeometry.AVFirstVariation

/-!
# First variation of multiplicity-one surfaces

§2. Apply the plane measure formula to the Gauss map.
The transported measure computes the actual energy of the moved
surface. The formula therefore applies to every measured energy
witness used by the definition of stationarity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}
  {S V W : Set N} {φ ψ : N → N}
  {F : (x : N) → PlaneAt x → ℝ}
open MeasureTheory
open scoped ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
variable [MeasurableSpace N] [BorelSpace N]
variable [IsRiemannianManifold I₃ N]

theorem sf_variation
    (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (hs : embedded_surface S) (hp : proper_in S V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hx : closure {x | X x ≠ 0} ⊆ W)
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) :
    let a := fun t => ∫ P in {P : AVPlane N | P.base ∈ W},
      F P.base P.plane ∂avPush (Φ t) (sfSurface hs)
    (∀ᶠ t in 𝓝 0, has_energy G (Φ t '' S) W (a t)) ∧
    Integrable (avPlaneRate G X) (sfSurface hs) ∧
    HasDerivAt a (∫ P, avPlaneRate G X P ∂sfSurface hs) 0 := by
  intro a
  have hk := hc.of_isClosed_subset isClosed_closure (hx.trans subset_closure)
  have hm : sfSurface hs {P : AVPlane N | P.base ∈ W} < ⊤ := by
    rw [sf_mass hs ho.measurableSet]
    exact sf_finite hs hp hc hw
  have ha := av_window hG he hX hk hε h₀ hf ho.measurableSet hc hx hm
  refine ⟨?_,ha.2⟩
  have hu := av_uniform hX hk hε h₀ hf
    (fun p => (av_pointwise hG hX hε h₀ hf p).2.mono fun _ h => h.2)
  filter_upwards [hu,sf_flow_regular hX hk hε h₀ hf,
    Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht ht' hi
  obtain ⟨hφ,hψ,hl,hr⟩ := ht'
  exact sf_image_energy hG he hs hp hc hw ho.measurableSet hφ hψ hl hr
    ht.1 ht.2.1 ht.2.2 (av_preserves_window hX h₀ hf hi hx)

/-- Any genuine flow energy in a window differentiates to the integral
over the full multiplicity-one varifold. -/
theorem sf_derivative
    (hG : elliptic_integrand G)
    (hs : embedded_surface S) (hp : proper_in S V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hx : closure {x | X x ≠ 0} ⊆ W)
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    {a : ℝ → ℝ} (ha : ∀ᶠ t in 𝓝 0, has_energy G (Φ t '' S) W (a t)) :
    HasDerivAt a (∫ P, avPlaneRate G X P ∂sfSurface hs) 0 := by
  obtain ⟨F,he,_⟩ := existsUnique_plane_integrand hG.1
  obtain ⟨hb,_,hd⟩ := sf_variation hG he hs hp hX ho hc hw hx hε h₀ hf
  exact hd.congr_of_eventuallyEq ((ha.and hb).mono fun _ ht => ht.1.unique ht.2 hG)

end RemovableSingularityLean.LocalGeometry
