/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisks
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-!
# Filling the punctured interior of the comparison disk

§3. Use a vertical translation of a normal chart to prove
that a piece contained in the disk is open in the disk. Its relative
frontier lies on the outer circle, and the punctured base disk is connected.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace FiniteGenus Submodule
open scoped RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {S V : Set E} {x y w n : E} {G : E → E → ℝ} {D : E → ℝ}
variable {φ : Plane → E} {v : ℝ → E → ℝ} {l m h d : ℝ}

/-- Translating the chart along the graph axis covers a neighborhood.
The defining function records exactly the translation parameter. -/
theorem graph_open_of_normal_chart (hφ : normal_chart S x n φ)
    (hV : ∀ᶠ a in 𝓝 0, φ a ∈ V) (hv : ∀ y ∈ V, D y = 0)
    (hd : DifferentiableAt ℝ D x)
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • w) = D y + t) :
    ∀ᶠ y in 𝓝 x, D y = 0 → y ∈ V := by
  obtain ⟨_, hx, hc, _, _, ⟨i, hi, _⟩, _⟩ := hφ
  let L := fderiv ℝ φ 0
  let M := fderiv ℝ D x
  have he : D ∘ φ =ᶠ[𝓝 0] fun _ => 0 :=
    hV.mono fun _ hy => hv _ hy
  have hM : M.comp L = 0 := by
    have hd' : DifferentiableAt ℝ D (φ 0) := hx.symm ▸ hd
    have hz := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hd' (hc.differentiableAt (by norm_num)), hx, fderiv_const_apply] at hz
    exact hz
  let F : Plane × ℝ → E := fun q => φ q.1 + q.2 • w
  let A := L.comp (ContinuousLinearMap.fst ℝ Plane ℝ) +
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight w
  have hA : HasStrictFDerivAt F A (0, 0) :=
    ((hc.hasStrictFDerivAt_fderiv (by norm_num)).comp (0, 0) hasStrictFDerivAt_fst).fun_add
      (hasStrictFDerivAt_snd.smul_const w)
  have hinj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, t⟩ h
    change L a + t • w = 0 at h
    have hz : M (L a) = 0 := DFunLike.congr_fun hM a
    have hw : M w = 1 := leaf_axial_derivative ht hd
    have heq := congrArg M h
    rw [map_add, hz, map_smul, hw, smul_eq_mul, mul_one, zero_add, map_zero] at heq
    rw [heq, zero_smul, add_zero] at h
    exact Prod.ext (i.injective (((hi _).symm.trans h).trans (map_zero i).symm)) heq
  have hdim : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  have hmap := hA.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  have h₀ : F (0, 0) = x := by simp only [F, hx, zero_smul, add_zero]
  rw [h₀] at hmap
  rw [← hmap, eventually_map]
  have hfst : Tendsto Prod.fst (𝓝 ((0 : Plane), (0 : ℝ))) (𝓝 0) := continuousAt_fst
  filter_upwards [hfst.eventually hV] with q hq hz
  change D (φ q.1 + q.2 • w) = 0 at hz
  rw [ht, hv _ hq, zero_add] at hz
  simpa only [F, hz, zero_smul, add_zero] using hq

private theorem punctured_base_preconnected (hw : ‖w‖ = 1) :
    IsPreconnected {y : E | ⟪w, y⟫ = 0 ∧ ‖y‖ < 1 ∧ y ≠ 0} := by
  let K := (ℝ ∙ w)ᗮ
  let : Fact (Module.finrank ℝ E = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hk : Module.finrank ℝ K = 2 := finrank_orthogonal_span_singleton hw'
  have hr := Module.one_lt_rank_of_one_lt_finrank (show 1 < Module.finrank ℝ K by
    rw [hk]
    norm_num)
  let e : K ≃ₜ ball (0 : K) 1 := Homeomorph.unitBall
  let F : K → E := fun y => ((e y).val : E)
  have hF : Continuous F :=
    continuous_subtype_val.comp (continuous_subtype_val.comp e.continuous)
  have he : (e 0).val = (0 : K) := Homeomorph.coe_unitBall_apply_zero
  have hzero : F 0 = 0 := congrArg Subtype.val he
  have hi : F '' ({(0 : K)} : Set K)ᶜ = {y : E | ⟪w, y⟫ = 0 ∧ ‖y‖ < 1 ∧ y ≠ 0} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_orthogonal_singleton_iff_inner_right.mp (e z).val.property,
        mem_ball_zero_iff.mp (e z).property, ?_⟩
      intro h
      exact hz (e.injective (Subtype.ext (Subtype.ext (h.trans hzero.symm))))
    · rintro ⟨hy, hy', hy''⟩
      let z : K := ⟨y, mem_orthogonal_singleton_iff_inner_right.mpr hy⟩
      let b : ball (0 : K) 1 := ⟨z, mem_ball_zero_iff.mpr hy'⟩
      have hb : F (e.symm b) = y := by unfold F; rw [e.apply_symm_apply]
      refine ⟨_, ?_, hb⟩
      intro hz
      exact hy'' (hb.symm.trans ((congrArg F (show e.symm b = 0 from hz)).trans hzero))
  rw [← hi]
  exact (isConnected_compl_singleton_of_one_lt_rank hr 0).isPreconnected.image _
    hF.continuousOn

/-- The nonzero interior of a graph through the origin over the unit
base disk. -/
@[expose] def puncturedDisk (w : E) (f : E → ℝ) : Set E :=
  {x | graphHeight w f x = 0 ∧ ‖diskBase w x‖ < 1 ∧ x ≠ 0}

/-- A punctured graph over the planar disk is connected. -/
theorem puncturedDisk_preconnected {f : E → ℝ} (hw : ‖w‖ = 1) (hz : f 0 = 0)
    (hc : ∀ y : E, ⟪w, y⟫ = 0 → ‖y‖ < 1 → ContinuousAt f y) :
    IsPreconnected (puncturedDisk w f) := by
  let A := {y : E | ⟪w, y⟫ = 0 ∧ ‖y‖ < 1 ∧ y ≠ 0}
  let F := fun y => y + f y • w
  have hf : ContinuousOn f A :=
    fun y hy => (hc y hy.1 hy.2.1).continuousWithinAt
  have hF : ContinuousOn F A := continuousOn_id.add (hf.smul continuousOn_const)
  have hi : F '' A = puncturedDisk w f := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : diskBase w (F y) = y := diskBase_graph hw hy.1 _
      refine ⟨?_, hy'.symm ▸ hy.2.1, ?_⟩
      · change ⟪w, y + f y • w⟫ - f (diskBase w (F y)) = 0
        rw [hy', inner_add_right, hy.1, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hw, one_pow, mul_one, zero_add, sub_self]
      · intro h
        rw [h] at hy'
        exact hy.2.2 (by simpa only [diskBase, inner_zero_right, zero_smul, sub_zero]
          using hy'.symm)
    · rintro ⟨hx, hx', hx''⟩
      have hF' : F (diskBase w x) = x := by
        change diskBase w x + f (diskBase w x) • w = x
        rw [← leafPoint_graphHeight, leafPoint, hx, neg_zero, zero_smul, add_zero]
      refine ⟨_, ⟨diskBase_orthogonal hw x, hx', ?_⟩, hF'⟩
      intro he
      rw [he] at hF'
      exact hx'' (by simpa only [F, hz, zero_smul, add_zero] using hF'.symm)
  rw [← hi]
  exact (punctured_base_preconnected hw).image _ hF

/-- A nonempty piece which is relatively open in the dilated surface,
contained in a graph, and has no relative boundary in the punctured interior
must fill the whole punctured graph. -/
theorem fill_puncturedDisk {f : E → ℝ}
    (hw : ‖w‖ = 1) (hz : f 0 = 0)
    (hc : ∀ y : E, ⟪w, y⟫ = 0 → ‖y‖ < 1 → ContDiffAt ℝ 2 f y)
    (hs : embedded_surface S) (hh : 0 < h) (hne : V.Nonempty)
    (hv : V ⊆ puncturedDisk w f)
    (hmem : ∀ x ∈ V, h • x ∈ S)
    (ho : ∀ x ∈ V, V ∈ 𝓝[(fun y : E => h • y) ⁻¹' S] x)
    (hb : ∀ x ∈ closure V \ V, x ≠ 0 → 1 ≤ ‖diskBase w x‖) :
    V = puncturedDisk w f := by
  let A := puncturedDisk w f
  let D := graphHeight w f
  have ha := puncturedDisk_preconnected hw hz (fun y hy hy' => (hc y hy hy').continuousAt)
  have hopen (x) (hx : x ∈ V) : ∀ᶠ y in 𝓝[A] x, y ∈ V := by
    obtain ⟨n, ψ, hψ⟩ := exists_normal_chart hs (hmem x hx)
    obtain ⟨hφ, _, _⟩ := normal_chart_dilate hh hψ
    let φ := fun y : Plane => h⁻¹ • ψ (h • y)
    have hT : Tendsto φ (𝓝 0) (𝓝 x) := by
      simpa only [hφ.2.1] using hφ.2.2.1.continuousAt.tendsto
    have hu := tendsto_nhdsWithin_iff.mpr ⟨hT, hφ.2.2.2.1⟩
    have hV : ∀ᶠ a in 𝓝 0, φ a ∈ V := hu.eventually (eventually_mem_set.mpr (ho x hx))
    have hd : DifferentiableAt ℝ D x := by
      have h := hc _ (diskBase_orthogonal hw x) (hv hx).2.1
      have hb : DifferentiableAt ℝ (diskBase w) x :=
        differentiableAt_id.sub ((innerSL ℝ w).differentiableAt.smul_const w)
      exact (innerSL ℝ w).differentiableAt.sub ((h.differentiableAt (by norm_num)).comp x hb)
    have h := graph_open_of_normal_chart hφ hV (fun y hy => (hv hy).1) hd
      (graphHeight_translate hw f)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    exact hy hy'.1
  obtain ⟨z, hz⟩ := hne
  refine hv.antisymm fun x hx => ?_
  have hloc (p) (hp : p ∈ A) :
      ∀ᶠ q in 𝓝[A] p, (p ∈ V → q ∈ V) ∧ (q ∈ V → p ∈ V) := by
    by_cases h : p ∈ V
    · exact (hopen p h).mono fun _ hq => ⟨fun _ => hq, fun _ => h⟩
    · have hnot : p ∉ closure V := fun hc => (hb p ⟨hc, h⟩ hp.2.2).not_gt hp.2.1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hnot)]
        with q hq
      exact ⟨fun hp' => (h hp').elim, fun hq' => (hq (subset_closure hq')).elim⟩
  exact ha.induction₂' (fun a b => a ∈ V → b ∈ V) hloc
    (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) (hv hz) hx hz

private theorem diskDefiningFunction_smooth {f : E → ℝ}
    (hw : ‖w‖ = 1) (hc : ∀ y : E, ⟪w, y⟫ = 0 → ‖y‖ < 1 → ContDiffAt ℝ 2 f y)
    (hx : ‖diskBase w x‖ < 1) : ContDiffAt ℝ 2 (graphHeight w f) x := by
  have hb : ContDiffAt ℝ 2 (diskBase w) x :=
    contDiffAt_id.sub ((innerSL ℝ w).contDiff.contDiffAt.smul contDiffAt_const)
  exact (innerSL ℝ w).contDiff.contDiffAt.sub ((hc _ (diskBase_orthogonal hw x) hx).comp x hb)

/-- In original coordinates, adjoining the center gives an embedded C²
surface on the open comparison disk. -/
theorem embedded_filled_disk {f : E → ℝ}
    (hh : 0 < h) (hw : ‖w‖ = 1) (hz : f 0 = 0)
    (hc : ∀ y : E, ⟪w, y⟫ = 0 → ‖y‖ < 1 → ContDiffAt ℝ 2 f y) :
    embedded_surface (insert 0 ((fun x : E => h • x) '' puncturedDisk w f)) := by
  let D := fun x => graphHeight w f (h⁻¹ • x)
  have he (x : E) :
      x ∈ insert 0 ((fun x : E => h • x) '' puncturedDisk w f) ↔
      D x = 0 ∧ ‖diskBase w (h⁻¹ • x)‖ < 1 := by
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · simp [D, graphHeight, diskBase, hz]
      · unfold D
        rw [inv_smul_smul₀ hh.ne']
        exact ⟨hy.1, hy.2.1⟩
    · intro hx
      by_cases h₀ : x = 0
      · exact Or.inl h₀
      · exact Or.inr ⟨_, ⟨hx.1, hx.2, smul_ne_zero (inv_ne_zero hh.ne') h₀⟩,
          smul_inv_smul₀ hh.ne' x⟩
  intro x hx
  have hx' := ((he x).mp hx).2
  have hd : ContDiffAt ℝ 2 D x :=
    (diskDefiningFunction_smooth hw hc hx').comp x (contDiffAt_id.const_smul h⁻¹)
  have ht (y : E) (t : ℝ) : D (y + t • (h • w)) = D y + t := by
    unfold D
    rw [smul_add, smul_comm h⁻¹ t, inv_smul_smul₀ hh.ne', graphHeight_translate hw]
  have hD := leaf_axial_derivative ht (hd.differentiableAt (by norm_num))
  refine ⟨D, contMDiffAt_iff_contDiffAt.mpr hd, ?_, ?_⟩
  · intro hzero
    rw [mfderiv_eq_fderiv] at hzero
    have hz : fderiv ℝ D x (h • w) = 0 := DFunLike.congr_fun hzero (h • w)
    exact one_ne_zero (hD.symm.trans hz)
  · have hb : Continuous (fun y : E => ‖diskBase w (h⁻¹ • y)‖) :=
      ((diskBase_continuous w).comp (continuous_id.const_smul h⁻¹)).norm
    filter_upwards [hb.continuousAt.eventually_lt_const hx'] with y hy
    exact (he _).trans (and_iff_left hy)

/-- White's inner-piece step under the disk estimates of compdisc. The
boundary data prescribe the zero disk on the outer circle. Sliding puts the
entire piece on that disk, and relative openness and closedness give equality
with its punctured interior. -/
theorem slide_fills_zero_disk
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G y n)
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hm : 0 < m)
    (hell : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) n v v) :
    ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧
    ∀ {S : Set E} {h : ℝ} {w : E} {v : ℝ → E → ℝ},
      proper_in S P₀ → embedded_surface S → stationary (N := E) G S P₀ →
      0 < h → h ≤ h₀ → ‖w‖ = 1 → comparisonDisks (fun y => G (h • y)) w v d →
      let T := (fun x : E => h • x) ⁻¹' S
      ∀ U : Set T, IsOpen U →
        (∀ x ∈ U, ‖diskBase w x‖ < 1 ∧ |⟪w, (x : E)⟫| ≤ 1 / 2) →
        (0 : E) ∈ closure (Subtype.val '' U) →
        (∀ x ∈ frontier U, ‖diskBase w x‖ = 1 ∧ graphHeight w (v 0) x = 0) →
        let V := (Subtype.val '' U : Set E)
        diskLabel w v 0 = 0 ∧ v 0 0 = 0 ∧ V = puncturedDisk w (v 0) ∧
          embedded_surface (insert 0 ((fun x : E => h • x) '' V)) := by
  obtain ⟨d, h₀, hd, hh₀, hslide⟩ := slide_comparison_disks hl hb hh hg hm hell
  refine ⟨d, min h₀ (1 / 6), hd, by positivity, ?_⟩
  intro S h w v hp hs hstat hpos hsmall hw hv T U ho hcy hz hbdy V
  have hslide' := hslide hp hs hstat hpos (hsmall.trans (min_le_left _ _)) hw hv U ho hcy
  have ht : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have he : ∀ x ∈ closure V, graphHeight w (v 0) x = 0 := by
    refine hslide'.2.1 0 ht ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hbdy x hx).2
  have hu : diskLabel w v 0 = 0 :=
    ((diskLabel_spec hw hv (x := 0) (by simp [diskBase]) (by simp)).2.2 _ ht).mp (he _ hz)
  have hv₀ : v 0 0 = 0 := by simpa [graphHeight] using he _ hz
  have hc (y) (hy : ⟪w, y⟫ = 0) (hy' : ‖y‖ < 1) : ContDiffAt ℝ 2 (v 0) y :=
    (hv.2.2.2 0 (by constructor <;> norm_num) _ hy hy').1
  have hm (x) (hx : x ∈ V) : h • x ∈ S := by
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hcy' (x) (hx : x ∈ V) : ‖diskBase w x‖ < 1 ∧ |⟪w, x⟫| ≤ 1 / 2 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hcy y hy
  have hV : V ⊆ puncturedDisk w (v 0) := by
    intro x hx
    refine ⟨he _ (subset_closure hx), (hcy' _ hx).1, ?_⟩
    rintro rfl
    exact (hp.1 (hm _ hx)).2 (smul_zero _)
  have hne : V.Nonempty := nonempty_iff_ne_empty.mpr fun h => by
    rw [show (Subtype.val '' U : Set E) = ∅ from h, closure_empty] at hz
    exact hz
  have ho' (x) (hx : x ∈ V) : V ∈ 𝓝[T] x := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← map_nhds_subtype_val]
    exact image_mem_map (ho.mem_nhds hy)
  have hb (x) (hx : x ∈ closure V \ V) (hne : x ≠ 0) : 1 ≤ ‖diskBase w x‖ := by
    have hfr : (closure V \ V) \ {(0 : E)} = Subtype.val '' frontier U :=
      (comparison_relative_boundary hp hpos (hsmall.trans (min_le_right _ _)) hw hm hcy').trans
        (surface_frontier_of_open ho).symm
    obtain ⟨y, hy, rfl⟩ := hfr.subset ⟨hx, hne⟩
    exact (hbdy y hy).1.ge
  have hfill := fill_puncturedDisk hw hv₀ hc hs hpos hne hV hm ho' hb
  refine ⟨hu, hv₀, hfill, ?_⟩
  rw [hfill]
  exact embedded_filled_disk hpos hw hv₀ hc

/-- The same disks serve every larger second derivative tolerance. -/
theorem comparisonDisks.mono {d' : ℝ} (hv : comparisonDisks G w v d) (hd : d ≤ d') :
    comparisonDisks G w v d' := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, fun t ht y hy hy' => ?_⟩
  obtain ⟨hc, h₁, h₂, he⟩ := hv.2.2.2 t ht y hy hy'
  exact ⟨hc, h₁, h₂.trans hd, he⟩

end RemovableSingularityLean.RemovalCriteria
