/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVPointwise
public import RemovableSingularityLean.LocalGeometry.AVUniform
public import RemovableSingularityLean.LocalGeometry.AVAreaIntegral
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Compactly supported energy increments

§2. Subtract the initial energy inside the integrand.
This makes sense even for varifolds of infinite total mass.
The time derivative on a plane is independent of the chosen unit normal.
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
open MeasureTheory
open scoped ENNReal
variable {μ : Measure (AVPlane N)} {F : (x : N) → PlaneAt x → ℝ}

/-- Change in energy per original unit of mass. -/
@[expose] noncomputable def avChange (G : (x : N) → TangentSpace I₃ x → ℝ)
    (Φ : ℝ → N → N) (t : ℝ) (P : AVPlane N) : ℝ :=
  avValue G Φ t (avRep P) - avValue G Φ 0 (avRep P)

/-- Horizontal term and anisotropic contraction on a two-plane. -/
@[expose] noncomputable def avPlaneRate (G : (x : N) → TangentSpace I₃ x → ℝ)
    (X : (x : N) → TangentSpace I₃ x) (P : AVPlane N) : ℝ :=
  avRate G X P.base (avRep P).val.2

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
theorem av_change_fixed
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) (P : AVPlane N) (hx : P.base ∉ closure {x | X x ≠ 0}) :
    avChange G Φ t P = 0 :=
  sub_eq_zero.mpr (av_flow_fixed hX h₀ hf ht G (avRep P) hx)

theorem av_value_even (hG : elliptic_integrand G) (Φ : ℝ → N → N)
    (t : ℝ) (p : AVUnit N) : avValue G Φ t (avRep (avForget p)) = avValue G Φ t p := by
  apply av_even (f := fun x n => G (Φ t x) (avArea (mfderiv I₃ I₃ (Φ t) x) n)) _ p
  intro x n
  rw [avArea_neg,hG.map_neg]

theorem av_rate_forget
    (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (p : AVUnit N) : avPlaneRate G X (avForget p) = avRate G X p.val.1 p.val.2 := by
  have ha := (av_pointwise hG hX hε h₀ hf (avRep (avForget p))).1
  simp_rw [av_value_even hG Φ _ p] at ha
  exact ha.unique (av_pointwise hG hX hε h₀ hf p).1

private theorem av_change_regular {P : Type*} [TopologicalSpace P] {a : ℝ → P → ℝ}
    (p : P) (ha : ∀ᶠ u in 𝓝 ((0:ℝ),p), avRegular a u) :
    ∀ᶠ u in 𝓝 ((0:ℝ),p), avRegular (fun t q => a t q - a 0 q) u := by
  have hc : Continuous (fun v : ℝ × P => ((0:ℝ),v.2)) := continuous_const.prodMk continuous_snd
  filter_upwards [ha,(hc.continuousAt (x := ((0:ℝ),p))).eventually ha] with u hu hu'
  refine ⟨hu.1.sub (hu'.1.comp (f := fun v : ℝ × P => ((0:ℝ),v.2)) hc.continuousAt),
    ?_,hu.2.2.sub_const _⟩
  simp only [deriv_sub_const]
  exact hu.2.1

theorem av_variation
    (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0}))
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hm : μ {P : AVPlane N | P.base ∈ closure {x | X x ≠ 0}} < ⊤) :
    (∀ᶠ t in 𝓝 0, Integrable (avChange G Φ t) μ) ∧ Integrable (avPlaneRate G X) μ ∧
    HasDerivAt (fun t => ∫ P, avChange G Φ t P ∂μ) (∫ P, avPlaneRate G X P ∂μ) 0 := by
  have hr (p : AVUnit N) : ∀ᶠ u in 𝓝 ((0:ℝ),p),
      avRegular (fun t q => avChange G Φ t (avForget q)) u := by
    simp only [avChange,av_value_even hG]
    exact av_change_regular p ((av_pointwise hG hX hε h₀ hf p).2.mono fun _ h => h.1)
  have hz : ∀ᶠ t in 𝓝 (0:ℝ), ∀ P : AVPlane N, P.base ∉ closure {x | X x ≠ 0} →
      avChange G Φ t P = 0 :=
    (isOpen_Ioo.eventually_mem (show (0:ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩)).mono
      fun _ ht => av_change_fixed hX h₀ hf ht
  have hd : (fun P => deriv (fun s => avChange G Φ s P) 0) = avPlaneRate G X := by
    funext P
    exact ((av_pointwise hG hX hε h₀ hf (avRep P)).1.sub_const (avValue G Φ 0 (avRep P))).deriv
  have hi := av_integral hk hm hr hz
  rw [hd] at hi
  exact ⟨av_eventually_integrable hk hm hr hz,hi⟩

end RemovableSingularityLean.LocalGeometry
