/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightSurface
public import RemovableSingularityLean.Weights.BandDomain
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.OneSidedCurvature.HigherTestGlue
import RemovableSingularityLean.Weights.InitialRadius
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A single negative divergence on the counting domain

§7. Glue the negative divergences before
choosing the test. The overlap identity follows from the projected
field alone. In particular it uses no continuity or pointwise choice
of the weak Hessian columns.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

variable {S : Set E3} {F : E3 → E3 → ℝ} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {V : E3 → E3}

theorem band_moment_open (hs : embedded_surface S) (hp : proper_in S P₀)
    {x : E3} (hx : x ∈ countDomain S M δ (i+1)) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧ S ∩ U ⊆ countDomain S M δ (i+1) := by
  have hc : ContinuousAt logRadius x :=
    (continuous_norm.continuousAt.log hx.1.2.1.ne').neg
  have h : ∀ᶠ z in 𝓝[S] x, z ∈ countDomain S M δ (i+1) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (lt_mem_nhds hx.1.2.1)),
      nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds hx.1.2.2.1)),
      nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds hx.1.2.2.2)),
      (initial_radius_continuous hs hp x hx.1.1).eventually
        (lt_mem_nhds (hx.2.resolve_left (Nat.succ_ne_zero i)))] with z hz hz' hu hv hw
    exact ⟨⟨hz,hz',hu,hv⟩,Or.inr hw⟩
  obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨O,ho,ho',hxo⟩ := _root_.mem_nhds_iff.mp hu
  exact ⟨O,ho',hxo,fun _ hz => hU ⟨ho hz.2,hz.1⟩⟩

private theorem band_moment_select {ι : Type*} (hs : embedded_surface S)
    (O : ι → Set E3) (D : ι → E3 → ℝ) (ho : ∀ j, IsOpen (O j))
    (hi : ∀ j, IntegrableOn (D j) (S ∩ O j) μ)
    (ht : ∀ j, higherLocalTest S (O j) 1 (D j) 0 (bandHeightFlux F S V) 0) :
    ∃ f : E3 → ℝ, ∀ j, ∀ᵐ z ∂(μ).restrict (S ∩ O j), f z = D j z := by
  classical
  have he (j k) : ∀ᵐ z ∂(μ).restrict ((S ∩ O j) ∩ (S ∩ O k)), D j z = D k z := by
    have h : (S ∩ O j) ∩ (S ∩ O k) ⊆ S ∩ (O j ∩ O k) :=
      fun _ hz => ⟨hz.1.1,hz.1.2,hz.2.2⟩
    exact ae_restrict_of_ae_restrict_of_subset h (higher_div_unique ((ho j).inter (ho k))
      ((hi j).mono_set (inter_subset_inter (Subset.refl _) inter_subset_left))
      ((hi k).mono_set (inter_subset_inter (Subset.refl _) inter_subset_right))
      ((ht j).mono inter_subset_left) ((ht k).mono inter_subset_right) (ae_of_all _ fun _ => rfl))
  obtain ⟨T,ht',he'⟩ := TopologicalSpace.isOpen_iUnion_countable O ho
  have : Countable T := ht'.to_subtype
  let W := ⋃ j, O j
  have hcov (z : W) : ∃ j : T, z.val ∈ O j.val := by
    obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp (show z.val ∈ ⋃ j ∈ T, O j by rw [he']; exact z.property)
    exact ⟨⟨j,hj⟩,hz⟩
  choose j hj using hcov
  let f := fun z => if h : z ∈ W then D (j ⟨z,h⟩).val z else 0
  refine ⟨f,?_⟩
  intro k
  have hm (k) : MeasurableSet (S ∩ O k) := (measurableSet_gap_surface hs).inter (ho k).measurableSet
  rw [ae_restrict_iff' (hm k)]
  filter_upwards [ae_all_iff.mpr (fun l : T =>
    (ae_restrict_iff' ((hm l.val).inter (hm k))).mp (he l.val k))] with z hz hzk
  have hw : z ∈ W := mem_iUnion.mpr ⟨k,hzk.2⟩
  simp only [f,dite_eq_left hw]
  exact hz (j ⟨z,hw⟩) ⟨⟨hzk.1,hj ⟨z,hw⟩⟩,hzk⟩

/-- The field is in physical units. The predicate R records the pointwise
edge estimate with the local density. Integrating a smooth test incurs
no boundary error when its surface support stays in the counting domain. -/
theorem band_moment_field_glue (hs : embedded_surface S) (hp : proper_in S P₀)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (R : E3 → ℝ → Prop) :
    let U := countDomain S M δ (i+1)
    (∀ c ∈ U, ∃ (O : Set E3) (D : E3 → ℝ) (Y : E3 → E3), IsOpen O ∧ c ∈ O ∧
      IntegrableOn D (S ∩ O) μ ∧ higherLocalTest S O 1 D 0 (bandHeightFlux F S Y) 0 ∧
      ∀ᵐ x ∂(μ).restrict (U ∩ O), Y x = V x ∧ R x (D x)) →
    ∃ D : E3 → ℝ, (∀ᵐ x ∂(μ).restrict U, R x (D x)) ∧
      (∀ c ∈ U, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ U ∧
        higherLocalTest S O 1 D 0 (bandHeightFlux F S V) 0) ∧
      (∀ K ⊆ U, IsCompact K → IntegrableOn D K μ) ∧
      ∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → IsCompact (S ∩ tsupport ψ) → S ∩ tsupport ψ ⊆ U →
      let f := fun x => ψ x * D x
      let g := fun x => ⟪fluxIntrinsicTensor F S x (V x),gapBaseGradient S ψ x⟫
      IntegrableOn f S μ ∧ IntegrableOn g S μ ∧ (∫ x in S, f x ∂μ) = ∫ x in S, g x ∂μ := by
  intro U h
  have hloc (c : U) : ∃ (O : Set E3) (D : E3 → ℝ), IsOpen O ∧ c.val ∈ O ∧
      S ∩ O ⊆ U ∧ IntegrableOn D (S ∩ O) μ ∧
      higherLocalTest S O 1 D 0 (bandHeightFlux F S V) 0 ∧
      ∀ᵐ x ∂(μ).restrict (S ∩ O), R x (D x) := by
    obtain ⟨O,D,Y,ho,hc,hi,ht,hr⟩ := h c c.property
    obtain ⟨A,ha,hca,hA⟩ := band_moment_open hs hp c.property
    have hsub : S ∩ (O ∩ A) ⊆ U := fun _ hz => hA ⟨hz.1,hz.2.2⟩
    have hsub' : S ∩ (O ∩ A) ⊆ U ∩ O := fun _ hz => ⟨hsub hz,hz.2.1⟩
    have he := ae_restrict_of_ae_restrict_of_subset hsub' hr
    refine ⟨O ∩ A,D,ho.inter ha,⟨hc,hca⟩,hsub,
      hi.mono_set (inter_subset_inter (Subset.refl _) inter_subset_left),
      (ht.mono inter_subset_left).congr (ho.inter ha) ?_,he.mono fun _ hz => hz.2⟩
    filter_upwards [he] with z hz
    exact ⟨rfl,by rw [bandHeightFlux,bandHeightFlux,hz.1],rfl⟩
  choose O d ho hc hsub hi ht hr using hloc
  obtain ⟨D,he⟩ := band_moment_select hs O d ho hi ht
  have ht' (c) : higherLocalTest S (O c) 1 D 0 (bandHeightFlux F S V) 0 :=
    (ht c).congr (ho c) ((he c).mono fun _ hz => ⟨rfl,rfl,hz.symm⟩)
  have hc' : U ⊆ ⋃ c, O c := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hc ⟨x,hx⟩⟩
  have hK (K : Set E3) (hk : K ⊆ U) (hcomp : IsCompact K) : IntegrableOn D K μ := by
    obtain ⟨N,hN⟩ := hcomp.elim_finite_subcover O ho (hk.trans hc')
    have hD : IntegrableOn D (⋃ c ∈ N, S ∩ O c) μ :=
      integrableOn_finset_iUnion.mpr fun c _ => (hi c).congr_fun_ae ((he c).mono fun _ hz => hz.symm)
    refine hD.mono_set ?_
    intro z hz
    obtain ⟨c,hn,hz'⟩ := mem_iUnion₂.mp (hN hz)
    exact mem_iUnion₂.mpr ⟨c,hn,(hk hz).1.1,hz'⟩
  refine ⟨D,ae_restrict_of_open_cover ho hc' ?_,fun x hx =>
    ⟨O ⟨x,hx⟩,ho _,hc _,hsub _,ht' _⟩,hK,?_⟩
  · intro c
    refine ae_restrict_of_ae_restrict_of_subset
      (show U ∩ O c ⊆ S ∩ O c from fun _ hz => ⟨hz.1.1.1,hz.2⟩) ?_
    filter_upwards [he c,hr c] with z hz hz'
    rwa [hz]
  intro ψ hψ hcomp hk f g
  have hf : IntegrableOn f S μ := by
    refine (integrableOn_iff_integrable_of_support_subset
      (s := tsupport ψ) (f := f) («μ» := (μ).restrict S) ?_).mp ?_
    · intro z hz
      exact subset_tsupport ψ (left_ne_zero_of_mul (show ψ z * D z ≠ 0 from hz))
    rw [IntegrableOn,Measure.restrict_restrict (isClosed_tsupport ψ).measurableSet,inter_comm]
    exact IntegrableOn.continuousOn_mul hψ.continuous.continuousOn (hK _ hk hcomp) hcomp
  obtain ⟨hint,hzero⟩ := higher_glue_test (V := 1) (f := D) (L := 0)
    (Y := bandHeightFlux F S V) (η := 0) hs hψ hcomp
    (fun x hx => ⟨O ⟨x,hk hx⟩,ho _,hc _,ht' _⟩)
  have heq : higherTestDensity S 1 D 0 (bandHeightFlux F S V) 0 ψ =ᵐ[(μ).restrict S] f - g := by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
    let P := joP F (x,gapBaseNormal S x x)
    have hflip : P.flip (V x) = P (V x) := by
      ext w
      exact joP_symmetric (hF x hx) _ _
    simp only [higherTestDensity,Pi.sub_apply,Real.rpow_zero,one_mul,zero_mul,zero_smul,zero_add,
      bandHeightFlux,show (joP F (x,gapBaseNormal S x x)).flip (V x) = _ from hflip,
      inner_neg_left,sub_eq_add_neg,f,g,fluxIntrinsicTensor,fluxTensor,P]
  have hg : IntegrableOn g S μ := by
    have hi' := hf.sub (hint.congr_fun_ae heq)
    rwa [sub_sub_cancel] at hi'
  have hz : (∫ x in S, f x - g x ∂μ) = 0 := (integral_congr_ae heq.symm).trans hzero
  rw [integral_sub hf hg] at hz
  exact ⟨hf,hg,sub_eq_zero.mp hz⟩

end RemovableSingularityLean.Weights