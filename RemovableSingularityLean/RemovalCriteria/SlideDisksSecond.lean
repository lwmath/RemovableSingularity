/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.FlowRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Second derivative of the cofactor energy for a C¹ field

§2 and §3. At time t, stationarity for the ambient field
obtained by composing the generator with the time-t map cancels the
first differential at the identity evaluated on the current velocity.
Only the difference of the two first differentials needs differentiation.
The spatial derivative of the velocity is merely continuous in time.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "End₃" => E →L[ℝ] E
local notation "J₃" => E × (E →L[ℝ] E) × E
local notation "I₃" => 𝓘(ℝ, E)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S K : Set E} {G : E → E → ℝ} {ν Y : E → E} {Φ : ℝ → E → E}
variable {r δ : ℝ}

section Integral

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {μ : Measure E} {C : Set (E × E)}
variable {A A' : ℝ → E × E → J →L[ℝ] ℝ} {D : ℝ → E × E → J}
variable {F : ℝ → E × E → ℝ}

private theorem measurable_normal_integral
    (hs : MeasurableSet S) (hν : Measurable ν) (hn : ∀ x ∈ S, (x, ν x) ∈ C)
    (hc : IsCompact C) {f : E × E → ℝ} (hf : ContinuousOn f C) :
    AEStronglyMeasurable (fun x => f (x, ν x)) (μ.restrict S) := by
  classical
  have hm := (hf.measurable_piecewise (g := fun _ => 0) continuousOn_const
    hc.measurableSet).comp (measurable_id.prodMk hν)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact piecewise_eq_of_mem _ _ _ (hn _ hx)

private theorem bounded_normal_integral
    (hs : MeasurableSet S) (hμ : μ S < ∞) (hν : Measurable ν) (hn : ∀ x ∈ S, (x, ν x) ∈ C)
    (hc : IsCompact C) {f : E × E → ℝ} (hf : ContinuousOn f C) :
    IntegrableOn (fun x => f (x, ν x)) S μ := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf
  refine IntegrableOn.of_bound hμ (measurable_normal_integral hs hν hn hc hf) M ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hM _ (hn _ hx)

private theorem normal_slice {X : Type*} [TopologicalSpace X] {H : ℝ → E × E → X}
    (hH : ContinuousOn (Function.uncurry H) (Icc (-r) r ×ˢ C)) {t : ℝ}
    (ht : t ∈ Icc (-r) r) : ContinuousOn (H t) C :=
  hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx⟩)

private theorem normal_integral_derivative
    (hs : MeasurableSet S) (hμ : μ S < ∞) (hν : Measurable ν) (hn : ∀ x ∈ S, (x, ν x) ∈ C)
    (hc : IsCompact C) (hF : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ C))
    {L : ℝ → E × E → ℝ} (hL : ContinuousOn (Function.uncurry L) (Icc (-r) r ×ˢ C))
    (hf : ∀ t ∈ Icc (-r) r, ∀ p ∈ C, HasDerivAt (fun s => F s p) (L t p) t)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    HasDerivAt (fun s => ∫ x in S, F s (x, ν x) ∂μ) (∫ x in S, L t (x, ν x) ∂μ) t := by
  have hi := Icc_mem_nhds ht.1 ht.2
  have hti := Ioo_subset_Icc_self ht
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hL
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => F s (x, ν x)) (F' := fun s x => L s (x, ν x)) (bound := fun _ => M)
    hi (eventually_of_mem hi fun _ ht' =>
      measurable_normal_integral hs hν hn hc (normal_slice hF ht'))
    (bounded_normal_integral hs hμ hν hn hc (normal_slice hF hti))
    (measurable_normal_integral hs hν hn hc (normal_slice hL hti)) ?_
    (integrableOn_const hμ.ne) ?_).2
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact fun s hs' => hM (s, x, ν x) ⟨hs', hn _ hx⟩
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact fun s hs' => hf s hs' _ (hn _ hx)

private theorem normal_integral_cancellation
    (hs : MeasurableSet S) (hμ : μ S < ∞) (hν : Measurable ν) (hn : ∀ x ∈ S, (x, ν x) ∈ C)
    (hc : IsCompact C) (hr : 0 < r)
    (ha : ContinuousOn (Function.uncurry A) (Icc (-r) r ×ˢ C))
    (ha' : ContinuousOn (Function.uncurry A') (Icc (-r) r ×ˢ C))
    (hd : ContinuousOn (Function.uncurry D) (Icc (-r) r ×ˢ C))
    (hder : ∀ t ∈ Icc (-r) r, ∀ p ∈ C, HasDerivAt (fun s => A s p) (A' t p) t) :
    HasDerivAt (fun t => ∫ x in S, (A t (x, ν x) - A 0 (x, ν x)) (D t (x, ν x)) ∂μ)
      (∫ x in S, A' 0 (x, ν x) (D 0 (x, ν x)) ∂μ) 0 := by
  let I := Icc (-r) r
  let L := fun t p => (t⁻¹ : ℝ) • (A t p - A 0 p)
  let H := fun t p => L t p (D t p)
  have hi : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_neg_of_pos hr) hr
  have h₀ := mem_of_mem_nhds hi
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn ha'
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hd
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ I :=
    eventually_mem_set.mpr (nhdsWithin_le_nhds hi)
  have hlim : Tendsto (fun t => ∫ x in S, H t (x, ν x) ∂μ) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in S, A' 0 (x, ν x) (D 0 (x, ν x)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * N) ?_ ?_
      (integrableOn_const hμ.ne) ?_
    · filter_upwards [ht] with t ht'
      exact measurable_normal_integral hs hν hn hc
        (((continuousOn_const (c := t⁻¹)).smul ((normal_slice ha ht').sub
          (normal_slice ha h₀))).clm_apply (normal_slice hd ht'))
    · filter_upwards [ht, self_mem_nhdsWithin] with t ht' hne
      filter_upwards [ae_restrict_mem hs] with x hx
      let p := (x, ν x)
      have hp := hn x hx
      have hB := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => A t p) (f' := fun t => A' t p)
        (fun s hs' => (hder s hs' p hp).hasDerivWithinAt)
        (fun s hs' => hM (s, p) ⟨hs', hp⟩) h₀ ht'
      have hl : ‖L t p‖ ≤ M := by
        dsimp only [L]
        rw [norm_smul, norm_inv, inv_mul_le_iff₀
          (norm_pos_iff.mpr (show t ≠ 0 from hne)), mul_comm]
        simpa only [sub_zero] using hB
      exact ((L t p).le_opNorm _).trans (mul_le_mul hl (hN (t,p) ⟨ht', hp⟩)
        (norm_nonneg _) ((norm_nonneg _).trans hl))
    · filter_upwards [ae_restrict_mem hs] with x hx
      have hp := hn x hx
      have hl : Tendsto (fun t => L t (x, ν x)) (𝓝[≠] 0) (𝓝 (A' 0 (x, ν x))) := by
        simpa only [L, zero_add] using (hder 0 h₀ _ hp).tendsto_slope_zero
      have hdc : ContinuousOn (fun t => D t (x, ν x)) I :=
        hd.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs' => ⟨hs', hp⟩)
      have he : Continuous (fun z : (J →L[ℝ] ℝ) × J => z.1 z.2) :=
        continuous_fst.clm_apply continuous_snd
      exact (he.tendsto _).comp (hl.prodMk_nhds
        ((hdc.continuousAt hi).tendsto.mono_left nhdsWithin_le_nhds))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [H, L, smul_apply, integral_smul, zero_add, sub_self,
    zero_apply, integral_zero, sub_zero] using hlim

private theorem integral_second_derivative
    (hs : MeasurableSet S) (hμ : μ S < ∞) (hν : Measurable ν) (hn : ∀ x ∈ S, (x, ν x) ∈ C)
    (hc : IsCompact C) (hr : 0 < r)
    (hF : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ C))
    (ha : ContinuousOn (Function.uncurry A) (Icc (-r) r ×ˢ C))
    (ha' : ContinuousOn (Function.uncurry A') (Icc (-r) r ×ˢ C))
    (hd : ContinuousOn (Function.uncurry D) (Icc (-r) r ×ˢ C))
    (hf : ∀ t ∈ Icc (-r) r, ∀ p ∈ C, HasDerivAt (fun s => F s p) (A t p (D t p)) t)
    (hder : ∀ t ∈ Icc (-r) r, ∀ p ∈ C, HasDerivAt (fun s => A s p) (A' t p) t)
    (hcancel : ∀ t ∈ Icc (-r) r, (∫ x in S, A 0 (x, ν x) (D t (x, ν x)) ∂μ) = 0) :
    IntegrableOn (fun x => A' 0 (x, ν x) (D 0 (x, ν x))) S μ ∧
    ∃ d : ℝ → ℝ,
      (∀ᶠ t in 𝓝 0, HasDerivAt (fun s => ∫ x in S, F s (x, ν x) ∂μ) (d t) t) ∧
      HasDerivAt d (∫ x in S, A' 0 (x, ν x) (D 0 (x, ν x)) ∂μ) 0 := by
  have h₀ : (0 : ℝ) ∈ Icc (-r) r := ⟨(neg_neg_of_pos hr).le, hr.le⟩
  refine ⟨bounded_normal_integral hs hμ hν hn hc
    ((normal_slice ha' h₀).clm_apply (normal_slice hd h₀)), _, ?_,
    normal_integral_cancellation hs hμ hν hn hc hr ha ha' hd hder⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hr) hr] with t ht
  have hi := Ioo_subset_Icc_self ht
  have hdt := normal_slice hd hi
  have h₁ := bounded_normal_integral hs hμ hν hn hc ((normal_slice ha hi).clm_apply hdt)
  have h₂ := bounded_normal_integral hs hμ hν hn hc ((normal_slice ha h₀).clm_apply hdt)
  simp only [sub_apply, integral_sub h₁ h₂, hcancel t hi, sub_zero]
  exact normal_integral_derivative hs hμ hν hn hc hF
    (L := fun t p => A t p (D t p)) (ha.clm_apply hd) hf ht

end Integral

/-- Energy per unit original area in terms of position, deformation
gradient and original (fixed) unit normal. -/
@[expose] noncomputable def cofactorJetEnergy (G : E → E → ℝ) (u : J₃) : ℝ :=
  G u.1 (cofactorNormal u.2.1 u.2.2)

/-- The velocity of the identity deformation. The original normal is fixed. -/
@[expose] noncomputable def fieldJet (Y : E → E) (x : E) : J₃ :=
  (Y x, fderiv ℝ Y x, 0)

/-- Second differential at the identity, in the two copies of the
velocity of the ambient deformation. -/
@[expose] noncomputable def secondVariationDensity (G : E → E → ℝ)
    (Y : E → E) (x n : E) : ℝ :=
  fderiv ℝ (fderiv ℝ (cofactorJetEnergy G)) (x, ContinuousLinearMap.id ℝ E, n)
    (fieldJet Y x) (fieldJet Y x)

private theorem contDiff_cofactorNormal_two :
    ContDiff ℝ 2 (fun p : End₃ × E => cofactorNormal p.1 p.2) := by
  have hm (i j : Fin 3) : ContDiff ℝ 2 (fun p : End₃ × E => spatialMatrix p.1 i j) :=
    contDiff_const.inner ℝ (contDiff_fst.clm_apply contDiff_const)
  have hc (i j : Fin 3) :
      ContDiff ℝ 2 (fun p : End₃ × E => (spatialMatrix p.1).adjugate i j) := by
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two,
      Matrix.submatrix_apply]
    exact contDiff_const.mul (((hm _ _).mul (hm _ _)).sub ((hm _ _).mul (hm _ _)))
  exact ContDiff.sum fun i _ =>
    (ContDiff.sum fun j _ => (hc j i).mul (contDiff_const.inner ℝ contDiff_snd)).smul_const (b₃ i)

theorem contDiffAt_cofactorJetEnergy {u : J₃}
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (u.1, cofactorNormal u.2.1 u.2.2)) :
    ContDiffAt ℝ 2 (cofactorJetEnergy G) u :=
  hg.comp (f := fun z : J₃ => (z.1, cofactorNormal z.2.1 z.2.2)) u
    (contDiff_fst.prodMk (contDiff_cofactorNormal_two.comp contDiff_snd)).contDiffAt

private theorem cofactor_first_derivative {x n : E}
    (hh : ∀ (v : E) (t : ℝ), G x (t • v) = |t| * G x v)
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, n)) (hY : ContDiff ℝ 1 Y) :
    fderiv ℝ (cofactorJetEnergy G) (x, ContinuousLinearMap.id ℝ E, n) (fieldJet Y x) =
      firstVariationDensity G Y x n := by
  let Ψ := fun (t : ℝ) (y : E) => y + t • Y y
  let q := fun t => (Ψ t x, fderiv ℝ (Ψ t) x, n)
  have h₀ : Ψ 0 = id := by ext y; simp [Ψ]
  have hq : q 0 = (x, ContinuousLinearMap.id ℝ E, n) := by
    simp only [q, h₀, id_eq, fderiv_id]
  have hd : HasDerivAt (fun t => Ψ t x) (Y x) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (Y x)).const_add x)
  have hD : HasDerivAt (fun t => fderiv ℝ (Ψ t) x) (fderiv ℝ Y x) 0 := by
    have he (t : ℝ) : fderiv ℝ (Ψ t) x = ContinuousLinearMap.id ℝ E + t • fderiv ℝ Y x :=
      ((hasFDerivAt_id x).add (((hY.differentiable one_ne_zero x).hasFDerivAt).const_smul t)).fderiv
    simp only [he]
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const
      (fderiv ℝ Y x)).const_add (ContinuousLinearMap.id ℝ E))
  have hH : ContDiffAt ℝ 2 (cofactorJetEnergy G) (q 0) := by
    rw [hq]
    exact contDiffAt_cofactorJetEnergy (by simpa only [cofactorNormal_id] using hg)
  have hdq : HasDerivAt q (fieldJet Y x) 0 :=
    hd.prodMk (hD.prodMk (hasDerivAt_const _ n))
  have h := (hH.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hdq
  rw [hq] at h
  exact h.unique (hasDerivAt_cofactorDensity hh (hg.differentiableAt (by norm_num)) h₀ hd hD)

private noncomputable def cofactorVelocity (Y : E → E) (u : J₃) : J₃ :=
  (Y u.1, (fderiv ℝ Y u.1).comp u.2.1, 0)

private theorem continuous_cofactorVelocity (hY : ContDiff ℝ 1 Y) :
    Continuous (cofactorVelocity Y) :=
  (hY.continuous.comp continuous_fst).prodMk
    ((((hY.continuous_fderiv one_ne_zero).comp continuous_fst).clm_comp
      (continuous_fst.comp continuous_snd)).prodMk continuous_const)

private theorem flow_jet_derivative
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hv : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ,
      HasDerivAt (fun t => fderiv ℝ (Φ t) x)
        ((fderiv ℝ Y (Φ t x)).comp (fderiv ℝ (Φ t) x)) t)
    {t : ℝ} (ht : t ∈ Ioo (-δ) δ) {p : E × E} (hp : p.1 ∈ K) :
    HasDerivAt (fun s => (Φ s p.1, fderiv ℝ (Φ s) p.1, p.2))
      (cofactorVelocity Y (Φ t p.1, fderiv ℝ (Φ t) p.1, p.2)) t := by
  have hd : HasDerivAt (fun s => Φ s p.1) (Y (Φ t p.1)) t :=
    hasDerivAt_iff_hasFDerivAt.mpr
      (((hf p.1 t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)).hasFDerivAt)
  exact hd.prodMk ((hv _ hp _ ht).prodMk (hasDerivAt_const _ p.2))

private theorem cancel_cofactor_velocity {μ : Measure E}
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : MeasurableSet S) (hn : ∀ x ∈ S, ‖ν x‖ = 1) (hb : S ⊆ B)
    (hY : ContDiff ℝ 1 Y) (h₀ : Φ 0 = id) {t : ℝ} (hφ : ContDiff ℝ 1 (Φ t))
    (hvar : (∫ x in S, firstVariationDensity G (Y ∘ Φ t) x (ν x) ∂μ) = 0) :
    (∫ x in S, fderiv ℝ (cofactorJetEnergy G) (Φ 0 x, fderiv ℝ (Φ 0) x, ν x)
      (cofactorVelocity Y (Φ t x, fderiv ℝ (Φ t) x, ν x)) ∂μ) = 0 := by
  refine Eq.trans (setIntegral_congr_fun hs ?_) hvar
  intro x hx
  have hn' := norm_ne_zero_iff.mp ((hn _ hx) ▸ one_ne_zero : ‖ν x‖ ≠ 0)
  simp only [h₀, id_eq, fderiv_id]
  rw [← cofactor_first_derivative (hh _ (hb hx))
    (hg _ (hb hx) _ hn') (hY.comp hφ), fieldJet, fderiv_comp _ (hY.differentiable one_ne_zero _)
    (hφ.differentiable one_ne_zero _)]
  rfl

/-- The measured second variation of the cofactor integral at zero.
It suffices that the composed generators have zero first variation,
as follows from stationarity on the window containing the support. -/
theorem cofactor_second_derivative {μ : Measure E}
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : MeasurableSet S) (hμ : μ S < ∞) (hν : Measurable ν) (hn : ∀ x ∈ S, ‖ν x‖ = 1)
    (hk : IsCompact K) (hb : K ⊆ B) (hsk : S ⊆ K) (hY : ContDiff ℝ 1 Y)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hφ : ∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (Φ t))
    (hj : ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ))
    (hvar : ∀ t ∈ Ioo (-δ) δ,
      (∫ x in S, firstVariationDensity G (Y ∘ Φ t) x (ν x) ∂μ) = 0) :
    IntegrableOn (fun x => secondVariationDensity G Y x (ν x)) S μ ∧
    ∃ d : ℝ → ℝ,
      (∀ᶠ t in 𝓝 0, HasDerivAt (fun s => ∫ x in S, cofactorDensity G Φ s x (ν x) ∂μ)
        (d t) t) ∧ HasDerivAt d (∫ x in S, secondVariationDensity G Y x (ν x) ∂μ) 0 := by
  have hc := hj.mono (prod_mono (Subset.refl _) (subset_univ K))
  have hv := hasDerivAt_spatial_flow hY hδ h₀ hf hφ hj
  obtain ⟨r, hr, hri, hreg⟩ := exists_regular_flow_interval h₀ hδ hk hb hc
  let I := Icc (-r) r
  let C := K ×ˢ sphere (0 : E) 1
  let Z := fun (t : ℝ) (p : E × E) => (Φ t p.1, fderiv ℝ (Φ t) p.1, p.2)
  let H := cofactorJetEnergy G
  let F := fun t p => H (Z t p)
  let D := fun t p => cofactorVelocity Y (Z t p)
  let A := fun t p => fderiv ℝ H (Z t p)
  let A' := fun t p => fderiv ℝ (fderiv ℝ H) (Z t p) (D t p)
  have hz : ContinuousOn (Function.uncurry Z) (I ×ˢ C) := by
    have hu := hc.comp (s := I ×ˢ C)
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hri hp.1, hp.2.1⟩)
    exact hu.fst.prodMk (hu.snd.prodMk (continuous_snd.comp continuous_snd).continuousOn)
  have hD : ContinuousOn (Function.uncurry D) (I ×ˢ C) :=
    (continuous_cofactorVelocity hY).comp_continuousOn hz
  have hH (t) (ht : t ∈ I) (p) (hp : p ∈ C) : ContDiffAt ℝ 2 H (Z t p) := by
    obtain ⟨h₁, h₂⟩ := hreg t ht p.1 hp.1
    have hn' : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    exact contDiffAt_cofactorJetEnergy (hg _ h₁ _ (cofactorNormal_ne_zero h₂ hn'))
  have ha (t) (ht : t ∈ I) (p) (hp : p ∈ C) : ContDiffAt ℝ 1 (fderiv ℝ H) (Z t p) :=
    (hH t ht p hp).fderiv_right (by norm_num)
  have hF : ContinuousOn (Function.uncurry F) (I ×ˢ C) :=
    fun p hp => (hH _ hp.1 _ hp.2).continuousAt.comp_continuousWithinAt
      (f := Function.uncurry Z) (hz p hp)
  have hA : ContinuousOn (Function.uncurry A) (I ×ˢ C) :=
    fun p hp => (ha _ hp.1 _ hp.2).continuousAt.comp_continuousWithinAt
      (f := Function.uncurry Z) (hz p hp)
  have hA' : ContinuousOn (Function.uncurry A') (I ×ˢ C) := by
    intro p hp
    have hc' := (ha _ hp.1 _ hp.2).continuousAt_fderiv one_ne_zero
    exact (hc'.clm_apply (continuous_cofactorVelocity hY).continuousAt).comp_continuousWithinAt
      (f := Function.uncurry Z) (hz p hp)
  have he (t) (ht : t ∈ I) (p) (hp : p ∈ C) :
      HasDerivAt (fun s => Z s p) (D t p) t :=
    flow_jet_derivative hf (K := K) (fun x _ => hv x) (hri ht) hp.1
  have hnC (x) (hx : x ∈ S) : (x, ν x) ∈ C :=
    ⟨hsk hx, by simpa only [Metric.mem_sphere, dist_zero_right] using hn x hx⟩
  have heq : (fun x => secondVariationDensity G Y x (ν x)) =
      (fun x => A' 0 (x, ν x) (D 0 (x, ν x))) := by
    simp only [A', D, H, cofactorVelocity, Z, h₀, id_eq, fderiv_id,
      ContinuousLinearMap.comp_id, secondVariationDensity, fieldJet]
  rw [heq]
  refine integral_second_derivative hs hμ hν hnC (hk.prod (isCompact_sphere _ _))
    hr hF hA hA' hD ?_ ?_ ?_
  · intro t ht p hp
    exact ((hH t ht p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => Z s p) t (he t ht p hp)
  · intro t ht p hp
    exact ((ha t ht p hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun s => Z s p) t (he t ht p hp)
  · intro t ht
    exact cancel_cofactor_velocity hh hg hs hn (hsk.trans hb) hY h₀
      (hφ _ (hri ht)) (hvar _ (hri ht))

end RemovableSingularityLean.RemovalCriteria
