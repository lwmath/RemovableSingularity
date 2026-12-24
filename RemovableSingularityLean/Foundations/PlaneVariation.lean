/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.PlaneEnergy
public import Mathlib.Geometry.Manifold.Diffeomorph
import RemovableSingularityLean.Foundations.Flow
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tangent planes and energy on C¹ deformations

§1 and §2. An ambient C¹ deformation with a C¹
inverse transports local defining functions. The resulting C¹ surface
has a pointwise plane density with the same Hausdorff normalization as
the normal formulation of the variation test.
-/

public section

open Bundle Set Filter MeasureTheory
open scoped Bundle ContDiff Manifold Topology

namespace RemovableSingularityLean

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    {S W : Set N} {x : N} {f : N → ℝ} {φ ψ : N → N}

/-- The derivative sends tangent vectors to tangent vectors and reflects
tangency. Injectivity rules out a second branch of the image near φ x. -/
theorem defines_surface_at.image_of_local_inverse (hf : defines_surface_at 1 f S x)
    (hi : Function.Injective φ) (hφ : ContMDiffAt I₃ I₃ 1 φ x)
    (hψ : ContMDiffAt I₃ I₃ 1 ψ (φ x)) (hr : ∀ᶠ z in 𝓝 (φ x), φ (ψ z) = z) :
    defines_surface_at 1 (f ∘ ψ) (φ '' S) (φ x) ∧
      ∀ v, mfderiv I₃ I₃ φ x v ∈ (mfderiv I₃ I₁ (f ∘ ψ) (φ x)).ker ↔
        v ∈ (mfderiv I₃ I₁ f x).ker := by
  have hl : ψ (φ x) = x := hi hr.self_of_nhds
  have hc := hf.1.comp_of_eq hψ hl
  have he : (f ∘ ψ) ∘ φ =ᶠ[𝓝 x] f :=
    (hφ.continuousAt.eventually hr).mono fun _ hy => congrArg f (hi hy)
  have hd (v : TangentSpace I₃ x) :
      mfderiv I₃ I₁ (f ∘ ψ) (φ x) (mfderiv I₃ I₃ φ x v) = mfderiv I₃ I₁ f x v := by
    rw [← mfderiv_comp_apply x (hc.mdifferentiableAt (by norm_num))
      (hφ.mdifferentiableAt one_ne_zero)]
    exact DFunLike.congr_fun (he.mfderiv_eq (I := I₃) (I' := I₁)) v
  refine ⟨⟨hc, ?_, ?_⟩, ?_⟩
  · intro hz
    apply hf.2.1
    ext v
    rw [← hd v, hz]
    rfl
  · have ht := hψ.continuousAt.tendsto
    rw [hl] at ht
    filter_upwards [ht.eventually hf.2.2, hr] with z hz hz'
    rw [Function.comp_apply, ← hz]
    constructor
    · rintro ⟨y, hy, hyz⟩
      rwa [hi (hz'.trans hyz.symm)]
    · exact fun hy => ⟨ψ z, hy, hz'⟩
  · intro v
    exact iff_of_eq (congrArg (· = 0) (hd v))

/-- Each inverse need only be defined as a C¹ inverse near its own image point. -/
theorem embedded_surface.c1_image_of_local_inverse (hs : embedded_surface S)
    (hi : Function.Injective φ) (hφ : ∀ x ∈ S, ContMDiffAt I₃ I₃ 1 φ x)
    (hinv : ∀ x ∈ S, ∃ ψ : N → N, ContMDiffAt I₃ I₃ 1 ψ (φ x) ∧
      ∀ᶠ z in 𝓝 (φ x), φ (ψ z) = z) :
    ∀ y ∈ φ '' S, ∃ g : N → ℝ, defines_surface_at 1 g (φ '' S) y := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, hf⟩ := hs x hx
  obtain ⟨ψ, hψ, hr⟩ := hinv x hx
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
  exact ⟨f ∘ ψ, (hf'.image_of_local_inverse hi (hφ x hx) hψ hr).1⟩

theorem embedded_surface.c1_image (hs : embedded_surface S) (e : Diffeomorph I₃ I₃ N N 1) :
    ∀ y ∈ e '' S, ∃ g : N → ℝ, defines_surface_at 1 g (e '' S) y :=
  hs.c1_image_of_local_inverse e.toEquiv.injective (fun _ _ => e.contMDiffAt)
    fun _ _ => ⟨e.symm, e.symm.contMDiffAt, Eventually.of_forall e.apply_symm_apply⟩

section Flow

variable [IsManifold I₃ ∞ N] {X : (x : N) → TangentSpace I₃ x}
    {ε t : ℝ} {Φ : ℝ → N → N}

/-- Every time slice of a given variation flow has inverse at the negative
time. Uniqueness is applied on the overlap of the two time intervals. -/
theorem variation_flow_leftInverse
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (ht : t ∈ Ioo (-ε) ε) : Function.LeftInverse (Φ (-t)) (Φ t) := by
  intro x
  have hp : 0 < ε := by linarith only [ht.1, ht.2]
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hp, hp⟩
  let J := Ioo (max (-ε) (-ε - t)) (min ε (ε - t))
  have hj (s : ℝ) : s ∈ J ↔ s ∈ Ioo (-ε) ε ∧ s + t ∈ Ioo (-ε) ε := by
    simp only [J, mem_Ioo, max_lt_iff, lt_min_iff, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    exact and_and_and_comm
  have hzero := (hj 0).mpr ⟨hz, by rwa [zero_add]⟩
  have hneg := (hj (-t)).mpr ⟨⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩, by rwa [neg_add_cancel]⟩
  have he := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hzero hx
    ((hf (Φ t x)).mono fun s hs => ((hj s).mp hs).1)
    (((hf x).comp_add t).mono fun s hs => ((hj s).mp hs).2)
    (by simp only [Function.comp_apply, h₀, id_eq, zero_add]) hneg
  simpa only [Function.comp_apply, neg_add_cancel, h₀, id_eq] using he

/-- Spatial regularity of the time slices suffices. Existence of the
trajectories and their dependence on the initial point are separate inputs. -/
theorem embedded_surface.c1_flow_image (hs : embedded_surface S)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hc : ∀ s ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ s)) (ht : t ∈ Ioo (-ε) ε) :
    ∀ y ∈ Φ t '' S, ∃ g : N → ℝ, defines_surface_at 1 g (Φ t '' S) y := by
  have ht' : -t ∈ Ioo (-ε) ε := ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩
  have hr : Function.RightInverse (Φ (-t)) (Φ t) := by
    simpa only [neg_neg] using (variation_flow_leftInverse hx h₀ hf ht').rightInverse
  exact hs.c1_image_of_local_inverse (variation_flow_injective hx h₀ hf ht)
    (fun _ _ => (hc t ht).contMDiffAt)
    fun _ _ => ⟨Φ (-t), (hc _ ht').contMDiffAt, Eventually.of_forall hr⟩

end Flow

variable [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ} {a : ℝ}

/-- Evaluate F on a C¹ surface and extend the integrand by zero off the surface. -/
@[expose] noncomputable def planeDensityC1
    (hs : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x)
    (F : (x : N) → PlaneAt x → ℝ) (x : N) : ℝ := by
  classical
  exact if hx : x ∈ S then F x (hs x hx).choose_spec.plane else 0

/-- The value at x can be computed with any regular C¹ equation at x. -/
theorem planeDensityC1_eq (hs : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x)
    (hx : x ∈ S) (hf : defines_surface_at 1 f S x) :
    planeDensityC1 hs F x = F x hf.plane := by
  rw [planeDensityC1, dite_eq_left hx]
  exact congrArg (F x) (Subtype.ext ((hs x hx).choose_spec.ker_eq hf hx))

/-- On a C² surface both plane densities agree everywhere, including
their zero extensions away from the surface. -/
theorem embedded_surface.planeDensity_eq_of_c1 (hs : embedded_surface S)
    (hc : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x) :
    hs.planeDensity F = planeDensityC1 hc F := by
  funext y
  by_cases hy : y ∈ S
  · obtain ⟨f, hf⟩ := hc y hy
    rw [planeDensityC1_eq hc hy hf, embedded_surface.planeDensity, dite_eq_left hy,
      hs.tangentPlane_eq hy hf]
  · simp only [embedded_surface.planeDensity, planeDensityC1, dite_eq_right hy]

theorem extends_plane_integrand.surface_density_iff_of_c1 (h : extends_plane_integrand G F)
    (hs : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x) (hx : x ∈ S) :
    surface_density G S x a ↔ a = planeDensityC1 hs F x := by
  obtain ⟨f, hf⟩ := hs x hx
  rw [planeDensityC1_eq hs hx hf]
  exact h.surface_density_iff hx hf

variable [MeasurableSpace N] [BorelSpace N]

/-- The same measurable window, integrability and area integral characterize
the energy for regular C¹ local equations, with no global choice of normal. -/
theorem extends_plane_integrand.has_energy_iff_of_c1 (h : extends_plane_integrand G F)
    (hs : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x) :
    has_energy G S W a ↔ MeasurableSet (S ∩ W) ∧
      IntegrableOn (planeDensityC1 hs F) (S ∩ W) (surfaceMeasure N) ∧
      a = ∫ y in S ∩ W, planeDensityC1 hs F y ∂(surfaceMeasure N) := by
  constructor
  · rintro ⟨hm, d, hi, he, rfl⟩
    have hd : EqOn d (planeDensityC1 hs F) (S ∩ W) :=
      fun y hy => (h.surface_density_iff_of_c1 hs hy.1).mp (he y hy)
    exact ⟨hm, hi.congr_fun hd hm, setIntegral_congr_fun hm hd⟩
  · rintro ⟨hm, hi, ha⟩
    exact ⟨hm, _, hi, fun _ hy => (h.surface_density_iff_of_c1 hs hy.1).mpr rfl, ha⟩

/-- The geometric energy on the image of the original C² surface. -/
theorem extends_plane_integrand.has_energy_iff_image (h : extends_plane_integrand G F)
    (hs : embedded_surface S) (e : Diffeomorph I₃ I₃ N N 1) :
    let d := planeDensityC1 (hs.c1_image e) F
    has_energy G (e '' S) W a ↔ MeasurableSet (e '' S ∩ W) ∧
      IntegrableOn d (e '' S ∩ W) (surfaceMeasure N) ∧
      a = ∫ y in e '' S ∩ W, d y ∂(surfaceMeasure N) :=
  h.has_energy_iff_of_c1 (hs.c1_image e)

/-- At every time of a spatially C¹ variation flow the geometric plane
integral gives exactly the energy used in the test. -/
theorem extends_plane_integrand.has_energy_iff_flow [IsManifold I₃ ∞ N]
    {X : (x : N) → TangentSpace I₃ x} {ε t : ℝ} {Φ : ℝ → N → N}
    (h : extends_plane_integrand G F) (hs : embedded_surface S)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hc : ∀ s ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ s)) (ht : t ∈ Ioo (-ε) ε) :
    let d := planeDensityC1 (hs.c1_flow_image hx h₀ hf hc ht) F
    has_energy G (Φ t '' S) W a ↔ MeasurableSet (Φ t '' S ∩ W) ∧
      IntegrableOn d (Φ t '' S ∩ W) (surfaceMeasure N) ∧
      a = ∫ y in Φ t '' S ∩ W, d y ∂(surfaceMeasure N) :=
  h.has_energy_iff_of_c1 (hs.c1_flow_image hx h₀ hf hc ht)

end RemovableSingularityLean
