/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCNormal
import Mathlib.Tactic.Linarith

/-!
# Intrinsic second variation at a stationary surface

§2. The two measured energies can have different windows,
time intervals and initial values. Compare on the union of the windows
and transport the derivatives back via equality of finite increments.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle RemovalCriteria
open scoped Bundle Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W U : Set N}
  {X Y : (x : N) → TangentSpace I₃ x} {a b : ℝ → ℝ}
variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N]
open scoped InnerProductSpace

omit [IsRiemannianManifold I₃ N] in
private theorem nc_shift (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hu : IsOpen U)
    (hx : closure {x | X x ≠ 0} ⊆ W) (hx' : closure {x | X x ≠ 0} ⊆ U)
    (ha : whiteFlowEnergy G S W X a) (hb : whiteFlowEnergy G S U X b)
    {q : ℝ} (hq : ncSecond b q) (hb₀ : HasDerivAt b 0 0) :
    ncSecond a q ∧ HasDerivAt a 0 0 := by
  obtain ⟨ε,Φ,hε,hΦ,hf,he⟩ := ha
  obtain ⟨δ,Ψ,hδ,hΨ,hg,he'⟩ := hb
  have hEq := variation_flow_eq hX hε hδ hΦ hΨ hf hg
  have h₀ := he 0 ⟨neg_lt_zero.mpr hε,hε⟩
  have h₀' := he' 0 ⟨neg_lt_zero.mpr hδ,hδ⟩
  rw [hΦ,image_id] at h₀
  rw [hΨ,image_id] at h₀'
  let c := a 0 - b 0
  have heq : a =ᶠ[𝓝 0] b + (fun _ => c) := by
    have hr := lt_min hε hδ
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
    have ht₁ := Ioo_subset_Ioo (neg_le_neg (min_le_left ε δ)) (min_le_left ε δ) ht
    have ht₂ := Ioo_subset_Ioo (neg_le_neg (min_le_right ε δ)) (min_le_right ε δ) ht
    have ht' := he' t ht₂
    rw [← hEq ht] at ht'
    have hi := variation_energy_increment hG hX hΦ hf ht₁ ho.measurableSet hu.measurableSet
      hx hx' h₀ h₀' (he t ht₁) ht'
    change a t = b t + (a 0 - b 0)
    linarith only [hi]
  have hconst : ncSecond (fun _ => c) 0 :=
    ⟨fun _ => 0,Eventually.of_forall fun _ => hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have h := hq.add hconst
  rw [add_zero] at h
  exact ⟨h.congr heq,(hb₀.add_const c).congr_of_eventuallyEq heq⟩

private theorem nc_derivatives {q : ℝ} (ha : ncSecond a q) (ha₀ : HasDerivAt a 0 0) :
    (∀ᶠ t in 𝓝 0, HasDerivAt a (deriv a t) t) ∧ HasDerivAt (deriv a) q 0 ∧
    Tendsto (fun t => deriv a t / t) (𝓝[≠] 0) (𝓝 q) := by
  obtain ⟨d,h,h'⟩ := ha
  have hd : HasDerivAt (deriv a) q 0 := h'.congr_of_eventuallyEq (h.mono fun _ ht => ht.deriv)
  refine ⟨h.mono fun _ ht => ht.differentiableAt.hasDerivAt,hd,?_⟩
  simpa only [zero_add,ha₀.deriv,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    hasDerivAt_iff_tendsto_slope_zero.mp hd

/-- At a stationary surface the second variation depends only on the normal
component. Both first variations exist near zero and both difference quotients
converge to the common second derivative, for any two admissible windows. -/
theorem nc_second_variation
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S V)
    (hstat : stationary G S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hu : IsOpen U) (hc : IsCompact (closure U)) (hv : closure U ⊆ V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)))
    (hx : closure {x | X x ≠ 0} ⊆ W) (hy : closure {x | Y x ≠ 0} ⊆ U)
    (hN : ∀ (x : N) (hx : x ∈ S ∩ (W ∪ U)),
      (hs.tangentPlane x hx.1).valᗮ.starProjection (X x) =
        (hs.tangentPlane x hx.1).valᗮ.starProjection (Y x))
    (ha : whiteFlowEnergy G S W X a) (hb : whiteFlowEnergy G S U Y b) :
    (∀ᶠ t in 𝓝 0, HasDerivAt a (deriv a t) t ∧ HasDerivAt b (deriv b t) t) ∧
    (∃ q, HasDerivAt (deriv a) q 0 ∧ HasDerivAt (deriv b) q 0 ∧
      Tendsto (fun t => deriv a t / t) (𝓝[≠] 0) (𝓝 q) ∧
      Tendsto (fun t => deriv b t / t) (𝓝[≠] 0) (𝓝 q)) ∧
    deriv (deriv a) 0 = deriv (deriv b) 0 := by
  have hopen := ho.union hu
  have hcompact : IsCompact (closure (W ∪ U)) := by rw [closure_union]; exact hk.union hc
  have hsub : closure (W ∪ U) ⊆ V := by rw [closure_union]; exact union_subset hw hv
  have hx' : closure {x | X x ≠ 0} ⊆ W ∪ U := hx.trans subset_union_left
  have hy' : closure {x | Y x ≠ 0} ⊆ W ∪ U := hy.trans subset_union_right
  obtain ⟨ε,Φ,f,hε,hΦ,hf,he,hf₀⟩ := hstat X hX _ hopen hcompact hsub hx'
  obtain ⟨δ,Ψ,g,hδ,hΨ,hg,he',hg₀⟩ := hstat Y hY _ hopen hcompact hsub hy'
  have hF : whiteFlowEnergy G S (W ∪ U) X f := ⟨ε,Φ,hε,hΦ,hf,he⟩
  have hH : whiteFlowEnergy G S (W ∪ U) Y g := ⟨δ,Ψ,hδ,hΨ,hg,he'⟩
  obtain ⟨q,hq,hq'⟩ := nc_normal_component hG hs hp hstat hopen hcompact hsub
    hX hY hx' hy' hN hF hH
  obtain ⟨h₁,h₂⟩ := nc_shift hG hX ho hopen hx hx' ha hF hq hf₀
  obtain ⟨h₃,h₄⟩ := nc_shift hG hY hu hopen hy hy' hb hH hq' hg₀
  obtain ⟨hda,haa,hta⟩ := nc_derivatives h₁ h₂
  obtain ⟨hdb,hbb,htb⟩ := nc_derivatives h₃ h₄
  exact ⟨hda.and hdb,⟨q,haa,hbb,hta,htb⟩,haa.deriv.trans hbb.deriv.symm⟩

end RemovableSingularityLean.LocalGeometry
