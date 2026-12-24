/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
public import RemovableSingularityLean.LocalGeometry.LogGapArea
import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cofactor area formula on an embedded Euclidean surface

§2. In every regular local chart the vector
product of the two tangent vectors transforms by the ambient cofactor.
Apply the normalized area formula to both parametrizations on a compact
patch and glue the restrictions on a countable cover of the surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology MeasureTheory Metric Set LocalGeometry FiniteGenus
open scoped ENNReal RealInnerProductSpace Matrix Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "End₃" => E →L[ℝ] E
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {S W : Set E} {x n : E} {A : End₃} {ν φ : E → E}
variable {f : Plane → E} {a : Plane} {k : Set Plane}

private noncomputable def areaVector (u v : E) : E :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

private theorem inner_eq_dot (u v : E) :
    ⟪u, v⟫ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem areaVector_eq_smul (hn : ‖n‖ = 1) {u v : E}
    (hu : ⟪n, u⟫ = 0) (hv : ⟪n, v⟫ = 0) :
    ∃ t : ℝ, areaVector u v = t • n := by
  have hn' : WithLp.ofLp n ⬝ᵥ WithLp.ofLp n = 1 := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq, hn, one_pow]
  have h : WithLp.ofLp (areaVector u v) ⨯₃ WithLp.ofLp n = 0 := by
    rw [areaVector, WithLp.ofLp_toLp, cross_cross_eq_smul_sub_smul,
      ← inner_eq_dot, ← inner_eq_dot, real_inner_comm n u, real_inner_comm n v, hu, hv,
      zero_smul, zero_smul, sub_self]
  have h' := cross_cross_eq_smul_sub_smul
    (WithLp.ofLp (areaVector u v)) (WithLp.ofLp n) (WithLp.ofLp n)
  rw [h, map_zero, LinearMap.zero_apply, hn', one_smul] at h'
  exact ⟨_, congrArg (WithLp.toLp 2) (sub_eq_zero.mp h'.symm).symm⟩

private theorem norm_areaVector (D : Plane →L[ℝ] E) :
    ‖areaVector (D (b₂ 0)) (D (b₂ 1))‖ = D.toLinearMap.normDet := by
  have hs : D.toLinearMap.normDet ^ 2 = (Matrix.gram ℝ (fun i => D (b₂ i))).det :=
    D.toLinearMap.normDet_sq_eq_det_gram b₂
  rw [← sq_eq_sq₀ (norm_nonneg _) D.toLinearMap.normDet_nonneg,
    hs, ← real_inner_self_eq_norm_sq, inner_eq_dot,
    areaVector, WithLp.ofLp_toLp, cross_dot_cross, Matrix.det_fin_two]
  simp only [← inner_eq_dot, Matrix.gram_apply]

private theorem spatialMatrix_coordinate (A : End₃) (u : E) (i : Fin 3) :
    A u i = ∑ j, u j * spatialMatrix A i j := by
  conv => lhs; rw [← EuclideanSpace.inner_basisFun_real, real_inner_comm (b₃ i),
    ← (b₃).sum_repr' u, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, real_inner_comm u (b₃ j),
    EuclideanSpace.inner_basisFun_real]
  rfl

private theorem det_areaVector (A : End₃) (u v w : E) :
    ⟪A w, areaVector (A u) (A v)⟫ = (spatialMatrix A).det * ⟪w, areaVector u v⟫ := by
  rw [inner_eq_dot, inner_eq_dot, areaVector, areaVector,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, triple_product_eq_det, triple_product_eq_det]
  have he : Matrix.of ![WithLp.ofLp (A w), WithLp.ofLp (A u), WithLp.ofLp (A v)] =
      Matrix.of ![WithLp.ofLp w, WithLp.ofLp u, WithLp.ofLp v] * (spatialMatrix A)ᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> exact spatialMatrix_coordinate _ _ j
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, mul_comm] at h
  exact h

private theorem injective_of_spatialDet (ha : (spatialMatrix A).det ≠ 0) :
    Function.Injective A := by
  intro w z h
  have he := cofactorNormal_pair A (w - z) (w - z)
  rw [map_sub, h, sub_self, inner_zero_right, real_inner_self_eq_norm_sq] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp he.symm).resolve_left ha)))

private theorem areaVector_map (ha : (spatialMatrix A).det ≠ 0) (u v : E) :
    areaVector (A u) (A v) = cofactorNormal A (areaVector u v) := by
  have hi := injective_of_spatialDet ha
  apply ext_inner_left ℝ
  intro z
  obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi z
  change ⟪A w, areaVector (A u) (A v)⟫ = ⟪A w, cofactorNormal A (areaVector u v)⟫
  rw [det_areaVector, real_inner_comm (cofactorNormal A _) (A w), cofactorNormal_pair,
    real_inner_comm w]

private theorem cofactorNormal_smul (A : End₃) (t : ℝ) (n : E) :
    cofactorNormal A (t • n) = t • cofactorNormal A n := by
  simp only [cofactorNormal, real_inner_smul_right, Finset.smul_sum, smul_smul,
    Finset.mul_sum, mul_left_comm]

private theorem tangent_in_chart
    (hs : ∀ᶠ u in 𝓝 a, f u ∈ S) (hf : DifferentiableAt ℝ f a)
    (hn : euclideanUnitNormal S (f a) n) (v : Plane) :
    ⟪n, fderiv ℝ f a v⟫ = 0 := by
  obtain ⟨_, g, hg, ho⟩ := hn
  apply ho
  have hc : ContDiffAt ℝ 1 g (f a) := contMDiffAt_iff_contDiffAt.mp hg.1
  have he : g ∘ f =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [hs, hf.continuousAt.eventually hg.2.2] with u hu he'
    exact he'.mp hu
  have h := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp a hf.hasFDerivAt
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq he)) v

/-- Composition of an embedded local parametrization with the ambient map
multiplies its area density by the norm of the transported unit normal. -/
theorem cofactor_gapJac_comp (hs : ∀ᶠ u in 𝓝 a, f u ∈ S)
    (hf : DifferentiableAt ℝ f a) (hn : euclideanUnitNormal S (f a) n)
    (hφ : DifferentiableAt ℝ φ (f a)) (ha : (spatialMatrix (fderiv ℝ φ (f a))).det ≠ 0) :
    gapJac (φ ∘ f) a =
      gapJac f a * ‖cofactorNormal (fderiv ℝ φ (f a)) n‖ := by
  obtain ⟨t, ht⟩ := areaVector_eq_smul hn.1 (tangent_in_chart hs hf hn (b₂ 0))
    (tangent_in_chart hs hf hn (b₂ 1))
  rw [gapJac, gapJac, fderiv_comp _ hφ hf, ← norm_areaVector, ← norm_areaVector,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, areaVector_map ha,
    ht, cofactorNormal_smul, norm_smul, norm_smul, hn.1, mul_one]

private theorem weighted_paramArea_eq
    (hk : MeasurableSet k) (hf : ∀ a ∈ k, ContDiffAt ℝ 1 f a)
    (hs : ∀ a ∈ k, ∀ᶠ u in 𝓝 a, f u ∈ S)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hφ : ContDiff ℝ 1 φ) (ha : ∀ x ∈ f '' k, (spatialMatrix (fderiv ℝ φ x)).det ≠ 0) :
    ((gapParamArea f).restrict k).withDensity (cofactorJacobian φ ν ∘ f) =
      (gapParamArea (φ ∘ f)).restrict k := by
  have hc : ContinuousOn f k := fun a hx => (hf a hx).continuousAt.continuousWithinAt
  have hj : ContinuousOn (gapJac f) k := fun a hx =>
    (continuousAt_gap_normDet (hf a hx)).continuousWithinAt
  have hJ : AEMeasurable (fun a => ENNReal.ofReal (gapJac f a))
      ((surfaceMeasure Plane).restrict k) := (hj.aemeasurable hk).ennreal_ofReal
  have hq : AEMeasurable (cofactorJacobian φ ν ∘ f) ((surfaceMeasure Plane).restrict k) :=
    (measurable_cofactorJacobian hφ hν).comp_aemeasurable (hc.aemeasurable hk)
  rw [gapParamArea, gapParamArea, restrict_withDensity hk, restrict_withDensity hk,
    ← withDensity_mul₀ hJ hq]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hk] with a hx
  rw [Pi.mul_apply, cofactor_gapJac_comp (hs a hx) ((hf _ hx).differentiableAt one_ne_zero)
    (hn _ (hs _ hx).self_of_nhds) (hφ.differentiable one_ne_zero _) (ha _ (mem_image_of_mem f hx)),
    ENNReal.ofReal_mul (gapJac_nonneg _ _)]
  rfl

/-- Static deformation of one compact patch, with no global measurability
or regularity condition on its parametrization outside the patch. -/
theorem cofactor_area_patch
    (hk : IsCompact k) (hi : InjOn f k) (hf : ∀ a ∈ k, ContDiffAt ℝ 1 f a)
    (hd : ∀ a ∈ k, Function.Injective (fderiv ℝ f a))
    (hs : ∀ a ∈ k, ∀ᶠ u in 𝓝 a, f u ∈ S)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hφ : ContDiff ℝ 1 φ) (hiφ : Function.Injective φ)
    (ha : ∀ x ∈ f '' k, (spatialMatrix (fderiv ℝ φ x)).det ≠ 0) :
    Measure.map φ (((surfaceMeasure E).restrict (f '' k)).withDensity (cofactorJacobian φ ν)) =
      (surfaceMeasure E).restrict (φ '' (f '' k)) := by
  have hc : ContinuousOn f k := fun a hx => (hf a hx).continuousAt.continuousWithinAt
  have hcf (a) (hx : a ∈ k) : ContDiffAt ℝ 1 (φ ∘ f) a := hφ.contDiffAt.comp a (hf _ hx)
  have hif : InjOn (φ ∘ f) k := fun _ hx _ hy he => hi hx hy (hiφ he)
  have hdf (a) (hx : a ∈ k) : Function.Injective (fderiv ℝ (φ ∘ f) a) := by
    rw [fderiv_comp _ (hφ.differentiable one_ne_zero _) ((hf _ hx).differentiableAt one_ne_zero)]
    exact (injective_of_spatialDet (ha _ (mem_image_of_mem f hx))).comp (hd _ hx)
  have hm := hk.measurableSet
  have hmφ := hφ.continuous.measurable
  have hmJ := measurable_cofactorJacobian hφ hν
  have hmf : AEMeasurable f ((gapParamArea f).restrict k) := hc.aemeasurable hm
  have hmf' : AEMeasurable (φ ∘ f) ((gapParamArea (φ ∘ f)).restrict k) :=
    hmφ.comp_aemeasurable (hc.aemeasurable hm)
  ext s hs'
  rw [Measure.map_apply hmφ hs', withDensity_apply _ (hmφ hs'), ← gap_map_paramArea hk hi hf hd,
    Measure.restrict_map_of_aemeasurable hmf (hmφ hs'),
    lintegral_map' hmJ.aemeasurable hmf.restrict, ← image_comp,
    ← gap_map_paramArea hk hif hcf hdf, Measure.map_apply_of_aemeasurable hmf' hs',
    ← weighted_paramArea_eq hm hf hs hν hn hφ ha]
  exact (withDensity_apply₀ (cofactorJacobian φ ν ∘ f) (hmf.nullMeasurable (hmφ hs'))).symm

private theorem derivative_injective_of_local_inverse {Q : E →L[ℝ] Plane}
    (hf : ContDiffAt ℝ 1 f a) (hq : ∀ᶠ b in 𝓝 a, Q (f b - x) = b) :
    Function.Injective (fderiv ℝ f a) := by
  have he : (fun b => Q (f b - x)) =ᶠ[𝓝 a] id := hq
  have h := Q.hasFDerivAt.comp a ((hf.differentiableAt one_ne_zero).hasFDerivAt.sub_const x)
  have heq : Q.comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ Plane :=
    h.unique ((hasFDerivAt_id a).congr_of_eventuallyEq he)
  have hleft (v : Plane) : Q (fderiv ℝ f a v) = v := DFunLike.congr_fun heq v
  intro v w h
  exact (hleft v).symm.trans ((congrArg Q h).trans (hleft w))

/-- Shrink the inverse graph chart in its parameter plane. The inverse
on a neighborhood in the surface guarantees relative interior coverage,
including after taking the compact closure inside the parameter domain. -/
private theorem exists_compact_patch (hs : embedded_surface S) (ho : IsOpen W) (hx : x ∈ S ∩ W) :
    ∃ (U : Set E) (f : Plane → E) (k : Set Plane), IsOpen U ∧ x ∈ U ∧
      S ∩ U ⊆ f '' k ∧ f '' k ⊆ S ∩ W ∧ IsCompact k ∧ InjOn f k ∧
      (∀ a ∈ k, ContDiffAt ℝ 1 f a) ∧ (∀ a ∈ k, Function.Injective (fderiv ℝ f a)) ∧
      ∀ a ∈ k, ∀ᶠ u in 𝓝 a, f u ∈ S := by
  obtain ⟨_, f, _, h₀, hc, hm, ⟨Q, hq, hq'⟩, _⟩ := exists_normal_chart hs hx.1
  have hw : ∀ᶠ a in 𝓝 0, f a ∈ W :=
    hc.continuousAt.eventually (ho.mem_nhds (h₀.symm ▸ hx.2))
  have hc' : ContDiffAt ℝ 1 f 0 := hc.of_le (by norm_num)
  have ht := ((hc'.eventually (by norm_num)).and hq.eventually_nhds).and
    (hm.eventually_nhds.and hw)
  obtain ⟨r, hr, hkr⟩ := nhds_basis_closedBall.mem_iff.mp ht
  let k := closedBall (0 : Plane) r
  have hT : ContinuousAt (fun y => Q (y - x)) x :=
    Q.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  have hh : ∀ᶠ y in 𝓝 x, Q (y - x) ∈ k :=
    hT.eventually (by
      change k ∈ 𝓝 (Q (x - x))
      rw [sub_self, map_zero]
      exact closedBall_mem_nhds _ hr)
  obtain ⟨U, hu, hou, hx'⟩ := _root_.mem_nhds_iff.mp (hq'.and hh)
  refine ⟨U, f, k, hou, hx', ?_, ?_, isCompact_closedBall _ _, ?_,
    fun _ ha => (hkr ha).1.1, ?_, fun _ ha => (hkr ha).2.1⟩
  · intro y hy
    exact ⟨Q (y - x), (hu hy.2).2, (hu hy.2).1 hy.1⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(hkr ha).2.1.self_of_nhds, (hkr ha).2.2⟩
  · intro a ha b hb he
    exact (hkr ha).1.2.self_of_nhds.symm.trans
      ((congrArg (fun y => Q (y - x)) he).trans (hkr hb).1.2.self_of_nhds)
  · intro a ha
    exact derivative_injective_of_local_inverse (hkr ha).1.1 (hkr ha).1.2

private theorem restrict_cofactor_image {T : Set E} (hT : MeasurableSet T)
    (hφ : ContDiff ℝ 1 φ) (hiφ : Function.Injective φ) (hm : MeasurableSet (φ '' T)) :
    (Measure.map φ ((surfaceMeasure E).withDensity (cofactorJacobian φ ν))).restrict (φ '' T) =
      Measure.map φ (((surfaceMeasure E).restrict T).withDensity (cofactorJacobian φ ν)) := by
  rw [Measure.restrict_map hφ.continuous.measurable hm, hiφ.preimage_image,
    restrict_withDensity hT]

/-- Static pushforward for any open portion of the embedded surface.
Both ambient and deformed measures carry the same π/4 normalization.
Equality on overlapping compact charts is equality of restrictions of
one ambient measure, which allows gluing without multiplicities. -/
theorem cofactor_area_of_embedded (hs : embedded_surface S) (ho : IsOpen W)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hφ : ContDiff ℝ 1 φ) (hiφ : Function.Injective φ)
    (ha : ∀ x ∈ S ∩ W, (spatialMatrix (fderiv ℝ φ x)).det ≠ 0) :
    Measure.map φ (((surfaceMeasure E).restrict (S ∩ W)).withDensity (cofactorJacobian φ ν)) =
      (surfaceMeasure E).restrict (φ '' (S ∩ W)) := by
  choose U f k hu hx hu' hsub hk hi hf hd hs' using
    fun x : ↥(S ∩ W) => exists_compact_patch hs ho x.2
  obtain ⟨c, hc, hcov⟩ := (IsLindelof.of_coe (s := S ∩ W)).elim_countable_subcover U hu
    (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
  let T := fun i => f i '' k i
  have he : S ∩ W = ⋃ i ∈ c, T i := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun i _ => hsub i)
    intro x h
    obtain ⟨i, hi', hx'⟩ := mem_iUnion₂.mp (hcov h)
    exact mem_iUnion₂.mpr ⟨i, hi', hu' i ⟨h.1, hx'⟩⟩
  have ht (i) : IsCompact (T i) := (hk i).image_of_continuousOn
    (fun a ha' => (hf i a ha').continuousAt.continuousWithinAt)
  have ht' (i) : IsCompact (φ '' T i) := (ht i).image hφ.continuous
  have hms : MeasurableSet (S ∩ W) := by
    rw [he]
    exact MeasurableSet.biUnion hc (fun i _ => (ht i).measurableSet)
  have he' : φ '' (S ∩ W) = ⋃ i ∈ c, φ '' T i := by
    simpa only [image_iUnion] using congrArg (fun t => φ '' t) he
  have hms' : MeasurableSet (φ '' (S ∩ W)) := by
    rw [he']
    exact MeasurableSet.biUnion hc (fun i _ => (ht' i).measurableSet)
  rw [← restrict_cofactor_image hms hφ hiφ hms', he', Measure.restrict_biUnion_congr hc]
  intro i _
  rw [restrict_cofactor_image (ht i).measurableSet hφ hiφ (ht' i).measurableSet]
  exact cofactor_area_patch (hk i) (hi i) (hf i) (hd i) (hs' i) hν hn hφ hiφ
    (fun _ hx' => ha _ (hsub i hx'))

/-- The area hypothesis of the cofactor first variation follows from the
embedded surface condition, for every measurable unit normal selection. -/
theorem euclideanAreaFormula_of_embedded (hs : embedded_surface S)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x)) :
    euclideanAreaFormula S ν :=
  fun _ ho _ _ _ hφ hiφ ha =>
    cofactor_area_of_embedded hs ho hν hn hφ hiφ (fun _ hx => ha _ hx.2)

local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {l : ℝ} {G : E → E → ℝ}

/-- The punctured Wulff test on the embedded surface, with only joint
C¹ regularity of the ambient flow left as an input from ODE theory. -/
theorem punctured_firstVariation_of_embedded_stationary
    (hl : 0 < l) (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hstat : stationary (N := E) G S P₀)
    (hs : embedded_surface S)
    (hflow : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ P₀ →
      euclideanFlowRegularity X)
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) (hsub : tsupport Y ⊆ P₀) :
    Integrable (fun x => firstVariationDensity G Y x (ν x)) ((surfaceMeasure E).restrict S) ∧
      (∫ x, firstVariationDensity G Y x (ν x) ∂((surfaceMeasure E).restrict S)) = 0 :=
  punctured_firstVariation_of_stationary hl hb hh hg hν hn hstat
    (euclideanAreaFormula_of_embedded hs hν hn) hflow Y hY hk hsub

/-- Apply the Wulff test with the static area formula proved above.
The constants are independent of the embedded surface and its normal
selection. -/
theorem wulff_power_of_embedded_stationary {U : ℝ} (hl : 0 < l) (hlu : l ≤ U) :
    ∃ σ t₀ : ℝ, 1 < σ ∧ σ < 2 ∧ 0 < t₀ ∧ 3 * t₀ * U < 1 ∧
    ∀ {G : E → E → ℝ},
      (∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z)) →
      (∀ y ∈ B, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U) →
      (∀ y ∈ B, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
        l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v) →
      (∀ y ∈ B, ∀ z, ‖z‖ = 1 →
        ‖fderiv ℝ (fun p => G p z) y‖ ≤ U ∧ ‖fderiv ℝ (G y) z‖ ≤ U ∧
        ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ U ∧
        ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ U) →
    ∀ {S : Set E}, S ⊆ P₀ → embedded_surface S → stationary (N := E) G S P₀ →
      (∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ P₀ →
        euclideanFlowRegularity X) →
      ∃ ν : E → E, Measurable ν ∧ (∀ x, ‖ν x‖ = 1) ∧
      (∀ x ∈ S, euclideanUnitNormal S x (ν x)) ∧
      let V := (surfaceMeasure E).restrict S
      let ρ := wulffGauge (G 0)
      let g := fun x => G x (ν x)
      let K := wulffCutoffSlope 0 * U * V.real (ρ ⁻¹' Icc t₀ (2 * t₀))
      V (ρ ⁻¹' Icc t₀ (2 * t₀)) < ∞ ∧
      IntegrableOn g (ρ ⁻¹' Ioo 0 t₀) V ∧ V (ρ ⁻¹' Ioo 0 t₀) < ∞ ∧
      MonotoneOn (fun s => s ^ (-σ) * ∫ x in ρ ⁻¹' Ioo 0 s, g x ∂V) (Ioo 0 t₀) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), V (ball 0 r \ {0}) < ∞ ∧
        V.real (ball 0 r \ {0}) ≤ ((t₀ / 2) ^ (-σ) * (K / σ) / l / l ^ σ) * r ^ σ) ∧
      ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ B →
        Integrable (fun x => firstVariationDensity G Y x (ν x)) V ∧
          (∫ x, firstVariationDensity G Y x (ν x) ∂V) = 0 := by
  obtain ⟨σ, t₀, hσ, hσ₂, ht₀, hu, hw⟩ := wulff_power_of_euclidean_stationary hl hlu
  refine ⟨σ, t₀, hσ, hσ₂, ht₀, hu, ?_⟩
  intro G hh hg hb ht hr S hs he hstat hflow
  exact hw hh hg hb ht hr hs he hstat (fun _ hν hn => euclideanAreaFormula_of_embedded he hν hn)
    hflow

end RemovableSingularityLean.RemovalCriteria
