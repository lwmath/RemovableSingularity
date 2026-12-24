/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVWindow
public import RemovableSingularityLean.LocalGeometry.AVCompact

/-!
# Total energy under an ambient flow

§2. When the initial energy is finite, the unrestricted
energy is finite near zero as well. For a finite varifold the initial
integrability follows from the uniform integrand bound.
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

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
theorem av_push_integrable (he : extends_plane_integrand G F) (φ : N → N)
    (hi : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hI : Continuous (avImage φ)) (hJ : Continuous (avJac φ))
    (hF : Continuous (fun P : AVPlane N => F P.base P.plane))
    (h : Integrable (fun P => G (φ P.base)
      (avArea (mfderiv I₃ I₃ φ P.base) (avRep P).val.2)) μ) :
    Integrable (fun P : AVPlane N => F P.base P.plane) (avPush φ μ) := by
  rw [avPush,integrable_map_measure hF.aestronglyMeasurable hI.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hJ.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine h.congr (Eventually.of_forall fun P => ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (avJac_nonneg φ P),smul_eq_mul]
  exact (av_image_energy he φ P (hi _)).symm

theorem av_compact_mass (μ : Measure (AVPlane N)) [IsLocallyFiniteMeasure μ]
    {K : Set N} (hk : IsCompact K) : μ {P : AVPlane N | P.base ∈ K} < ⊤ := by
  apply lt_of_le_of_lt (measure_mono ?_) ((av_compact hk).image av_forget_continuous).measure_lt_top
  exact fun P hP => ⟨avRep P,hP,av_forget_rep P⟩

theorem av_finite_energy (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (μ : Measure (AVPlane N)) [IsFiniteMeasure μ] :
    Integrable (fun P : AVPlane N => F P.base P.plane) μ := by
  obtain ⟨l,hl,_,h⟩ := hG.comparable
  apply Integrable.mono' (integrable_const l⁻¹) (av_plane_continuous hG he).aestronglyMeasurable
  refine Eventually.of_forall fun P => ?_
  obtain ⟨x,Q⟩ := P
  obtain ⟨n,hn,rfl⟩ := exists_normal_of_plane Q
  have hb := h x n
  rw [hn,mul_one,mul_one] at hb
  change ‖F x (normalPlane x n hn)‖ ≤ l⁻¹
  rw [← he.unit x n hn,Real.norm_eq_abs,abs_of_pos (hl.trans_le hb.1)]
  exact hb.2

theorem av_total
    (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0}))
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    [IsLocallyFiniteMeasure μ]
    (hfin : Integrable (fun P : AVPlane N => F P.base P.plane) μ) :
    (∀ᶠ t in 𝓝 0, Integrable (fun P : AVPlane N => F P.base P.plane) (avPush (Φ t) μ)) ∧
    Integrable (avPlaneRate G X) μ ∧ HasDerivAt
      (fun t => ∫ P, F P.base P.plane ∂avPush (Φ t) μ) (∫ P, avPlaneRate G X P ∂μ) 0 := by
  let f := fun P : AVPlane N => F P.base P.plane
  obtain ⟨hi,hr,hd⟩ := av_variation hG hX hk hε h₀ hf (av_compact_mass μ hk)
  have hu := av_uniform hX hk hε h₀ hf
    (fun p => (av_pointwise hG hX hε h₀ hf p).2.mono fun _ h => h.2)
  have heq : ∀ᶠ t in 𝓝 0, Integrable f (avPush (Φ t) μ) ∧
      (∫ P, f P ∂avPush (Φ t) μ) = (∫ P, avChange G Φ t P ∂μ) + ∫ P, f P ∂μ := by
    filter_upwards [hu,hi] with t ht ht'
    obtain ⟨hL,hI,hJ⟩ := ht
    have hc := av_plane_continuous hG he
    have ha (P : AVPlane N) : avValue G Φ t (avRep P) = avChange G Φ t P + f P := by
      rw [avChange,av_value_initial he h₀,sub_add_cancel]
    refine ⟨av_push_integrable he _ hL hI hJ hc
      ((ht'.add hfin).congr (Eventually.of_forall fun P => (ha P).symm)),?_⟩
    rw [← integral_add ht' hfin]
    exact (av_push_energy he _ μ hL hI.measurable hJ.measurable hc.measurable).trans
      (integral_congr_ae (Eventually.of_forall ha))
  exact ⟨heq.mono fun _ h => h.1,hr,
    (hd.add_const (∫ P, f P ∂μ)).congr_of_eventuallyEq (heq.mono fun _ h => h.2)⟩

end RemovableSingularityLean.LocalGeometry
