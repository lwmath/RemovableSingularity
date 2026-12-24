/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.MovingNormal
public import RemovableSingularityLean.FiniteGenus.RegularDirections
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum

/-!
# Regular directions on a punctured embedded surface

§3. Work in a direction chart. Cover the actual critical pairs
in the product of ambient space and the parameter plane by neighborhoods
on which one tangency branch suffices. Apply the equal-dimensional Sard
theorem on a countable subcover. At each surviving critical point transfer
the branch to a centered normal graph, as used in the saddle calculation.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The normalized spatial gradient in a direction chart. -/
@[expose] noncomputable def diskNormal (u : E3 × Plane → ℝ) (q : E3 × Plane) : E3 :=
  normalize (gradient (fun y => u (y, q.2)) q.1)

variable {S : Set E3} {R : ℝ} {D : Set Plane} {u : E3 × Plane → ℝ}
  {φ : Plane → E3} {x : E3} {a d : Plane}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "Z" => (fun b : Plane => surface_critical S 0 R (fun y => u (y, b)))

/-- The subcover is taken in the space of pairs, so a single spatial point
can support several local branches. No measurability of the set is required. -/
private theorem ae_all_local {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {T : Set X} {P : Plane → X → Prop} {μ : Measure Plane}
    (h : ∀ z ∈ T, ∃ U ∈ 𝓝 z, ∀ᵐ d ∂μ, ∀ q ∈ T, q ∈ U → P d q) :
    ∀ᵐ d ∂μ, ∀ z ∈ T, P d z := by
  rcases T.eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  let : Nonempty T := hne.to_subtype
  choose U hu hp using fun z : T => h z z.property
  obtain ⟨i, hi⟩ := (HereditarilyLindelofSpace.isLindelof T).indexed_countable_subcover
    (fun z => interior (U z)) (fun _ => isOpen_interior) (fun z hz =>
      mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hu ⟨z, hz⟩)⟩)
  filter_upwards [ae_all_iff.mpr (fun k => hp (i k))] with d hd z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hi hz)
  exact hd k z hz (interior_subset hk)

private theorem spatial_differentiable (hu : DifferentiableAt ℝ u (x, d)) :
    DifferentiableAt ℝ (fun y => u (y, d)) x :=
  (hu.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const d _))).differentiableAt

private theorem gradient_ne_of_unit (hn : ‖diskNormal u (x, d)‖ = 1) :
    gradient (fun y => u (y, d)) x ≠ 0 := by
  intro he
  change ‖normalize (gradient (fun y => u (y, d)) x)‖ = 1 at hn
  rw [he, normalize_zero_eq_zero, norm_zero] at hn
  exact zero_ne_one hn

private theorem critical_sign {n : E3} (hz : φ a ∈ Z d)
    (hu : DifferentiableAt ℝ u (φ a, d)) (hN : ‖diskNormal u (φ a, d)‖ = 1)
    (hφ : DifferentiableAt ℝ φ a) (hm : ∀ᶠ b in 𝓝 a, φ b ∈ S)
    (hi : Function.Injective (fderiv ℝ φ a)) (hn : ‖n‖ = 1)
    (ht : ∀ w, ⟪n, fderiv ℝ φ a w⟫ = 0) :
    diskNormal u (φ a, d) = n ∨ diskNormal u (φ a, d) = -n := by
  have hd := spatial_differentiable hu
  apply (critical_height_iff_tangency (by simp [E3]) hd hφ hi hn ht (gradient_ne_of_unit hN)).mp
  obtain ⟨_, f, hf, hc⟩ := hz
  have he : f ∘ φ =ᶠ[𝓝 a] fun _ => 0 :=
    (hm.and (hφ.continuousAt.eventually hf.2.2)).mono fun _ h => h.2.mp h.1
  have hz' := ((strict_surface_equation hf).1.hasFDerivAt.comp a hφ.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq he)
  rw [fderiv_comp _ hd hφ]
  exact ContinuousLinearMap.ext fun v => hc _ (DFunLike.congr_fun hz' v)

private theorem near_chart_injective {n : E3} (h : normal_chart S x n φ) :
    ∀ᶠ a in 𝓝 (0 : Plane), Function.Injective (fderiv ℝ φ a) := by
  obtain ⟨_, _, hc, _, ⟨Q, he, _⟩, _⟩ := h
  filter_upwards [hc.eventually (by norm_num), eventually_eventually_nhds.mpr he] with a ha he'
  have hd := Q.hasFDerivAt.comp a ((ha.differentiableAt (by norm_num)).hasFDerivAt.sub_const x)
  have heq := hd.unique ((hasFDerivAt_id a).congr_of_eventuallyEq he')
  have hl (v : Plane) : Q (fderiv ℝ φ a v) = v := DFunLike.congr_fun heq v
  exact Function.LeftInverse.injective (show Function.LeftInverse Q (fderiv ℝ φ a) from hl)


/-- Transfer a regular branch through an overlapping chart to the normal
graph centered at the current critical point. The transition has injective
derivative because the centered graph is an immersion. -/
private theorem recenter_branch {ψ ν : Plane → E3} {F : Plane → Plane} {Q : E3 → Plane}
    (hψ : normal_chart S x (diskNormal u (x, d)) ψ) (hQ : ContDiffAt ℝ 1 Q x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → φ (Q y) = y)
    (hφ : ContDiffAt ℝ 1 φ (Q x)) (hν : ContDiffAt ℝ 1 ν (Q x))
    (h1 : ∀ᶠ b in 𝓝 (Q x), ‖ν b‖ = 1)
    (ht : ∀ᶠ b in 𝓝 (Q x), ∀ v, ⟪ν b, fderiv ℝ φ b v⟫ = 0)
    (hF : ContDiffAt ℝ 1 F (Q x)) (hd : F (Q x) = d)
    (hr : (fderiv ℝ F (Q x)).det ≠ 0)
    (hb : ∀ᶠ b in 𝓝 (Q x), diskNormal u (φ b, F b) = ν b) :
    ∃ (m : Plane → E3) (G : Plane → Plane), m 0 = diskNormal u (x, d) ∧
      ContDiffAt ℝ 1 m 0 ∧ (∀ᶠ y in 𝓝 0, ‖m y‖ = 1) ∧
      (∀ᶠ y in 𝓝 0, ∀ v, ⟪m y, fderiv ℝ ψ y v⟫ = 0) ∧
      G 0 = d ∧ ContDiffAt ℝ 1 G 0 ∧ (fderiv ℝ G 0).det ≠ 0 ∧
      ∀ᶠ y in 𝓝 0, diskNormal u (ψ y, G y) = m y := by
  let T := Q ∘ ψ
  have hψ0 := hψ.2.1
  have hc : ContDiffAt ℝ 1 ψ 0 := hψ.2.2.1.of_le (by norm_num)
  have hT : ContDiffAt ℝ 1 T 0 := (show ContDiffAt ℝ 1 Q (ψ 0) by rwa [hψ0]).comp 0 hc
  have hT0 : T 0 = Q x := congrArg Q hψ0
  have hlim : Tendsto T (𝓝 0) (𝓝 (Q x)) := hT0 ▸ hT.continuousAt.tendsto
  have hlim' : Tendsto ψ (𝓝 0) (𝓝 x) := hψ0 ▸ hc.continuousAt.tendsto
  have heq : φ ∘ T =ᶠ[𝓝 0] ψ :=
    ((hlim'.eventually he).and hψ.2.2.2.1).mono fun _ hy => hy.1 hy.2
  have heq' : ∀ᶠ y in 𝓝 (0 : Plane),
      (fderiv ℝ φ (T y)).comp (fderiv ℝ T y) = fderiv ℝ ψ y := by
    filter_upwards [heq.fderiv (𝕜 := ℝ), hlim.eventually (hφ.eventually (by norm_num)),
      hT.eventually (by norm_num)] with y hy hy' hy''
    rw [← hy, fderiv_comp _ (hy'.differentiableAt one_ne_zero) (hy''.differentiableAt one_ne_zero)]
  have hi : Function.Injective (fderiv ℝ T 0) := by
    have hh := (near_chart_injective hψ).self_of_nhds
    rw [← heq'.self_of_nhds] at hh
    exact fun v w hvw => hh (congrArg (fderiv ℝ φ (T 0)) hvw)
  have hν' : ContDiffAt ℝ 1 ν (T 0) := by rwa [hT0]
  have hF' : ContDiffAt ℝ 1 F (T 0) := by rwa [hT0]
  have he' : ∀ᶠ y in 𝓝 0, diskNormal u (ψ y, (F ∘ T) y) = (ν ∘ T) y := by
    filter_upwards [heq, hlim.eventually hb] with y hy hby
    rw [← hy]
    exact hby
  have hd' : (F ∘ T) 0 = d := by rw [Function.comp_apply, hT0, hd]
  refine ⟨ν ∘ T, F ∘ T, ?_, hν'.comp 0 hT, hlim.eventually h1, ?_, hd', hF'.comp 0 hT, ?_, he'⟩
  · have hh := he'.self_of_nhds
    rw [hψ0, hd'] at hh
    exact hh.symm
  · filter_upwards [heq', hlim.eventually ht] with y hy hy' v
    rw [← hy]
    exact hy' _
  · rw [fderiv_comp _ (hF'.differentiableAt one_ne_zero) (hT.differentiableAt one_ne_zero), hT0]
    have hi' : Function.Injective ((fderiv ℝ F (Q x)).comp (fderiv ℝ T 0)) :=
      ((fderiv ℝ F (Q x)).toContinuousLinearEquivOfDetNeZero hr).injective.comp hi
    intro hz
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hi')


/-- The extra direction variable is essential. After fixing the sign at
a critical pair, continuity excludes the opposite sign nearby. -/
private theorem local_critical_graph (hs : embedded_surface S) (hx : x ∈ Z d)
    (hu : DifferentiableAt ℝ u (x, d))
    (hN : ContDiffAt ℝ 1 (diskNormal u) (x, d))
    (h1 : ∀ᶠ q in 𝓝 (x, d), ‖diskNormal u q‖ = 1)
    (hi : Function.Injective (fun w => fderiv ℝ (diskNormal u) (x, d) (0, w))) :
    ∃ (φ ν : Plane → E3) (F : Plane → Plane) (Q : E3 → Plane),
      ∀ᶠ q in 𝓝 (x, d), q.1 ∈ Z q.2 → DifferentiableAt ℝ u q →
        ContDiffAt ℝ 1 Q q.1 ∧ (∀ᶠ y in 𝓝 q.1, y ∈ S → φ (Q y) = y) ∧
        ContDiffAt ℝ 1 φ (Q q.1) ∧ ContDiffAt ℝ 1 ν (Q q.1) ∧
        (∀ᶠ b in 𝓝 (Q q.1), ‖ν b‖ = 1) ∧
        (∀ᶠ b in 𝓝 (Q q.1), ∀ v, ⟪ν b, fderiv ℝ φ b v⟫ = 0) ∧
        ContDiffAt ℝ 1 F (Q q.1) ∧ F (Q q.1) = q.2 ∧
        ∀ᶠ b in 𝓝 (Q q.1), diskNormal u (φ b, F b) = ν b := by
  obtain ⟨φ, ν, hφ, hν0, hν, hv, ht⟩ :=
    critical_oriented_chart hs hx (spatial_differentiable hu) (gradient_ne_of_unit h1.self_of_nhds)
  have he := hφ.2.1
  have hc : ContDiffAt ℝ 1 φ 0 := hφ.2.2.1.of_le (by norm_num)
  let A := fun p : Plane × Plane => (φ p.1, p.2)
  let p := ((0 : Plane), d)
  have hA : ContDiffAt ℝ 1 A p :=
    (hc.comp p (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd
  have hp : A p = (x, d) := Prod.ext he rfl
  have hA' : Tendsto A (𝓝 p) (𝓝 (x, d)) := hp ▸ hA.continuousAt.tendsto
  have hN' : ContDiffAt ℝ 1 (diskNormal u) (A p) := by rwa [hp]
  have hi' : Function.Injective (fun w => fderiv ℝ (diskNormal u ∘ A) p (0, w)) := by
    have hd := (hN'.differentiableAt one_ne_zero).hasFDerivAt.comp p
      (((hc.differentiableAt one_ne_zero).hasFDerivAt.comp p (f := Prod.fst)
        hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    have h (w : Plane) : fderiv ℝ (diskNormal u ∘ A) p (0, w) =
        fderiv ℝ (diskNormal u) (x, d) (0, w) := by
      erw [hd.fderiv]
      change fderiv ℝ (diskNormal u) (A p) (fderiv ℝ φ 0 0, w) = _
      rw [hp, map_zero]
    exact fun v w hvw => hi ((h v).symm.trans (hvw.trans (h w)))
  have heq : (diskNormal u ∘ A) p = ν 0 := by
    rw [Function.comp_apply, hp, hν0]
    rfl
  obtain ⟨F, hF, _, hb, huniq⟩ := local_tangency_branch (by simp [E3])
    (hN'.comp p hA) hν (hA'.eventually h1) hv heq hi'
  obtain ⟨L, _, hL⟩ := hφ.2.2.2.2.1
  let Q := fun y => L (y - x)
  have hQ : ContDiff ℝ 1 Q := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hq : Tendsto Q (𝓝 x) (𝓝 0) := by
    simpa only [Q, sub_self, map_zero] using hQ.continuous.tendsto x
  have hfst := continuous_fst.tendsto (x, d)
  have hq' := hq.comp hfst
  have hpair : Tendsto (fun q : E3 × Plane => (Q q.1, q.2)) (𝓝 (x, d)) (𝓝 p) :=
    hq'.prodMk_nhds (continuous_snd.tendsto (x, d))
  have hne : diskNormal u (x, d) ≠ -ν 0 := by
    have h0 : ν 0 = diskNormal u (x, d) := hν0
    rw [← h0]
    intro h
    have hz : (2 : ℝ) • ν 0 = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
    exact norm_ne_zero_iff.mp (hv.self_of_nhds.trans_ne one_ne_zero)
      ((smul_eq_zero.mp hz).resolve_left two_ne_zero)
  have hdif : ∀ᶠ q in 𝓝 (x, d), diskNormal u q ≠ -ν (Q q.1) :=
    ((hN.continuousAt.tendsto.sub (hν.continuousAt.tendsto.comp hq').neg).eventually_ne
      (sub_ne_zero.mpr hne)).mono fun _ hz => sub_ne_zero.mp hz
  refine ⟨φ, ν, F, Q, ?_⟩
  filter_upwards [hfst.eventually (eventually_eventually_nhds.mpr hL),
    hq'.eventually (hc.eventually (by norm_num)), hq'.eventually (hν.eventually (by norm_num)),
    hq'.eventually (eventually_eventually_nhds.mpr hv),
    hq'.eventually (eventually_eventually_nhds.mpr ht),
    hq'.eventually (hF.eventually (by norm_num)),
    hq'.eventually (eventually_eventually_nhds.mpr hb),
    hq'.eventually (near_chart_injective hφ),
    hq'.eventually (eventually_eventually_nhds.mpr hφ.2.2.2.1),
    hpair.eventually huniq, hdif, h1] with q hqL hφq hνq hvq htq hFq hbq hiq hmq huq hdq h1q hz hdu
  refine ⟨hQ.contDiffAt, hqL, hφq, hνq, hvq, htq, hFq, huq ?_, hbq⟩
  have hy : φ (Q q.1) = q.1 := hqL.self_of_nhds hz.1.1
  have hs' := critical_sign (u := u) (a := Q q.1) (d := q.2)
    (φ := φ) (n := ν (Q q.1)) (R := R) (S := S)
    (by rw [hy]; exact hz) (by rw [hy]; exact hdu) (by rw [hy]; exact h1q)
    (hφq.differentiableAt one_ne_zero) hmq hiq hvq.self_of_nhds htq.self_of_nhds
  rw [hy] at hs'
  change diskNormal u (φ (Q q.1), q.2) = ν (Q q.1)
  rw [hy]
  exact hs'.resolve_right hdq


variable (μ : Measure Plane) [Measure.IsAddHaarMeasure μ]

/-- At a regular point of F any nonzero differential factors through
DF. Applied to the radial level this excludes the rim image without
choosing a parametrization of its components. -/
private theorem ae_avoid_regular_level (F : Plane → Plane) (g : Plane → ℝ) :
    ∀ᵐ d ∂μ, ∀ a, F a = d → DifferentiableAt ℝ F a → (fderiv ℝ F a).det ≠ 0 →
      DifferentiableAt ℝ g a → fderiv ℝ g a ≠ 0 → g a ≠ 0 := by
  let s := {a | DifferentiableAt ℝ F a ∧ (fderiv ℝ F a).det ≠ 0 ∧
    DifferentiableAt ℝ g a ∧ fderiv ℝ g a ≠ 0}
  have hz : μ (F '' {a ∈ s | g a = 0}) = 0 := by
    refine zero_height_image_null μ (fun _ ha => ha.1) ?_
    rintro a ⟨_, hr, hd, hn⟩ _
    let B := (fderiv ℝ F a).toContinuousLinearEquivOfDetNeZero hr
    let L := (fderiv ℝ g a).comp B.symm.toContinuousLinearMap
    have he : L.comp (fderiv ℝ F a) = fderiv ℝ g a := by
      ext v
      change fderiv ℝ g a (B.symm (B v)) = _
      rw [B.symm_apply_apply]
    refine ⟨L, ?_, by rw [he]; exact hd.hasFDerivAt⟩
    intro h
    exact hn (by rw [← he, h, ContinuousLinearMap.zero_comp])
  have ha : ∀ᵐ d ∂μ, d ∉ F '' {a ∈ s | g a = 0} := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hz
  filter_upwards [ha] with d hd a he hF hr hg hn h0
  exact hd ⟨a, ⟨⟨hF, hr, hg, hn⟩, h0⟩, he⟩

omit [Measure.IsAddHaarMeasure μ] in
private theorem rim_projection_derivative {Q : E3 → Plane} {ψ : Plane → E3} {n : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hne : x ≠ 0) (hr : regular_radius S 0 R)
    (hxR : dist x 0 = R) (hψ : normal_chart S x n ψ)
    (hQ : ContDiffAt ℝ 1 Q x) (he : ∀ᶠ y in 𝓝 x, y ∈ S → φ (Q y) = y)
    (hφ : ContDiffAt ℝ 1 φ (Q x)) :
    let g := fun a => dist (φ a) 0 - R
    DifferentiableAt ℝ g (Q x) ∧ fderiv ℝ g (Q x) ≠ 0 := by
  intro g
  obtain ⟨f, hf⟩ := hs _ hx
  obtain ⟨w, hw, hw'⟩ := hr x hx hxR f hf
  obtain ⟨v, hv⟩ := (hψ.tangent hf _).mp hw
  let r := fun y : E3 => dist y 0 - R
  have hd : DifferentiableAt ℝ (fun y : E3 => dist y 0) x :=
    (contDiffAt_id.dist ℝ (n := 1) contDiffAt_const hne).differentiableAt one_ne_zero
  have hdr : HasFDerivAt r (fderiv ℝ (fun y : E3 => dist y 0) x) x := hd.hasFDerivAt.sub_const R
  have hg : DifferentiableAt ℝ g (Q x) :=
    (show DifferentiableAt ℝ r (φ (Q x)) by
      rw [he.self_of_nhds hx]
      exact hdr.differentiableAt).comp _ (hφ.differentiableAt one_ne_zero)
  refine ⟨hg, fun hz => ?_⟩
  have hc := hψ.2.2.1.differentiableAt (by norm_num)
  have he0 := hψ.2.1
  have ht := hc.continuousAt.tendsto
  rw [he0] at ht
  have heq : r ∘ ψ =ᶠ[𝓝 0] g ∘ (Q ∘ ψ) := by
    filter_upwards [ht.eventually he, hψ.2.2.2.1] with a ha hm
    exact congrArg r (ha hm).symm
  have hQ' : DifferentiableAt ℝ Q (ψ 0) := by rw [he0]; exact hQ.differentiableAt one_ne_zero
  have hg' : HasFDerivAt g (0 : Plane →L[ℝ] ℝ) ((Q ∘ ψ) 0) := by
    rw [Function.comp_apply, he0, ← hz]
    exact hg.hasFDerivAt
  have hd' : HasFDerivAt r (fderiv ℝ (fun y : E3 => dist y 0) x) (ψ 0) := by rwa [he0]
  have h := (hd'.comp 0 hc.hasFDerivAt).unique
    ((hg'.comp 0 (hQ'.comp _ hc).hasFDerivAt).congr_of_eventuallyEq heq)
  exact hw' (by rw [← hv]; exact DFunLike.congr_fun h v)


private theorem ae_regular_on_branch (u : E3 × Plane → ℝ) (φ : Plane → E3)
    (F : Plane → Plane) :
    ∀ᵐ d ∂μ, ∀ a, F a = d → DifferentiableAt ℝ F a → DifferentiableAt ℝ φ a →
      DifferentiableAt ℝ u (φ a, d) → φ a ≠ 0 →
      (∀ v, ⟪diskNormal u (φ a, d), fderiv ℝ φ a v⟫ = 0) →
      (u (φ a, d) = 0 → ‖φ a‖ / 2 ≤ ‖fderiv ℝ (fun b => u (φ a, b)) d‖) →
      (fderiv ℝ F a).det ≠ 0 ∧ u (φ a, d) ≠ 0 := by
  let s := {a | DifferentiableAt ℝ F a ∧ DifferentiableAt ℝ φ a ∧
    DifferentiableAt ℝ u (φ a, F a) ∧ φ a ≠ 0 ∧
    (∀ v, ⟪diskNormal u (φ a, F a), fderiv ℝ φ a v⟫ = 0) ∧
    (u (φ a, F a) = 0 → ‖φ a‖ / 2 ≤ ‖fderiv ℝ (fun b => u (φ a, b)) (F a)‖)}
  have h := ae_regular_nonzero_height μ (ι := Unit) (s := fun _ => s)
    (F := fun _ => F) (u := fun _ q => u (φ q.1, q.2)) (fun _ _ ha => ha.1)
    (fun _ _ ha hz => height_sard_derivative ha.2.2.1 ha.2.1 ha.2.2.2.2.1
      ha.2.2.2.1 (ha.2.2.2.2.2 hz))
  filter_upwards [h] with d hd a he hF hφ hu hn ht hl
  subst d
  exact hd () a ⟨hF, hφ, hu, hn, ht, hl⟩ rfl

omit [Measure.IsAddHaarMeasure μ] in
private theorem ae_critical_of_local {P : Plane → E3 → Prop}
    (h : ∀ d ∈ D, ∀ x ∈ Z d, ∃ U ∈ 𝓝 (x, d),
      ∀ᵐ b ∂μ, b ∈ D → ∀ y ∈ Z b, (y, b) ∈ U → P b y) :
    ∀ᵐ d ∂μ, d ∈ D → ∀ x ∈ Z d, P d x := by
  let T := {q : E3 × Plane | q.2 ∈ D ∧ q.1 ∈ Z q.2}
  have hh : ∀ᵐ d ∂μ, ∀ q ∈ T, q.2 = d → P d q.1 := by
    apply ae_all_local
    rintro ⟨x, d⟩ ⟨hd, hx⟩
    obtain ⟨U, hU, hgood⟩ := h d hd x hx
    refine ⟨U, hU, ?_⟩
    filter_upwards [hgood] with b hb q hq hmem he
    subst b
    exact hb hq.1 _ hq.2 hmem
  filter_upwards [hh] with d hd hD x hx
  exact hd (x, d) ⟨hD, hx⟩ rfl

/-- §3 in a direction chart. For almost every parameter every
surface critical point has nonzero height and lies strictly inside the
outer sphere. The centered graph and branch are ready for
`regular_stationary_saddle`. The hypotheses on the height and direction
are local, with no globally chosen normal of the surface. -/
theorem ae_regular_surface_contacts (hs : embedded_surface S) (hp : (0 : E3) ∉ S)
    (hr : regular_radius S 0 R)
    (hu : ∀ d ∈ D, ∀ x ∈ W, DifferentiableAt ℝ u (x, d))
    (hN : ∀ d ∈ D, ∀ x ∈ W, ContDiffAt ℝ 1 (diskNormal u) (x, d))
    (h1 : ∀ d ∈ D, ∀ x ∈ W, ∀ᶠ q in 𝓝 (x, d), ‖diskNormal u q‖ = 1)
    (hi : ∀ d ∈ D, ∀ x ∈ W,
      Function.Injective (fun w => fderiv ℝ (diskNormal u) (x, d) (0, w)))
    (hl : ∀ d ∈ D, ∀ x ∈ W, u (x, d) = 0 → ‖x‖ / 2 ≤ ‖fderiv ℝ (fun b => u (x, b)) d‖) :
    ∀ᵐ d ∂μ, d ∈ D → ∀ x ∈ Z d, u (x, d) ≠ 0 ∧ dist x 0 < R ∧
      ∃ (ψ m : Plane → E3) (G : Plane → Plane),
        normal_chart S x (diskNormal u (x, d)) ψ ∧ m 0 = diskNormal u (x, d) ∧
        ContDiffAt ℝ 1 m 0 ∧ (∀ᶠ y in 𝓝 0, ‖m y‖ = 1) ∧
        (∀ᶠ y in 𝓝 0, ∀ v, ⟪m y, fderiv ℝ ψ y v⟫ = 0) ∧
        G 0 = d ∧ ContDiffAt ℝ 1 G 0 ∧ (fderiv ℝ G 0).det ≠ 0 ∧
        ∀ᶠ y in 𝓝 0, diskNormal u (ψ y, G y) = m y := by
  apply ae_critical_of_local
  intro d hd x hx
  obtain ⟨φ, ν, F, Q, hlocal⟩ := local_critical_graph hs hx (hu d hd x hx.1) (hN d hd x hx.1)
    (h1 d hd x hx.1) (hi d hd x hx.1)
  obtain ⟨U, hU, hloc⟩ := eventually_iff_exists_mem.mp hlocal
  refine ⟨U, hU, ?_⟩
  filter_upwards [ae_regular_on_branch μ u φ F,
    ae_avoid_regular_level μ F (fun a => dist (φ a) 0 - R)] with b hb hb' hD y hy hmem
  have huy := hu b hD y hy.1
  obtain ⟨hQ, he, hφ, hν, hv, ht, hF, hFb, hmatch⟩ := hloc (y, b) hmem hy huy
  have hne : y ≠ 0 := fun h => hp (h ▸ hy.1.1)
  have heq : φ (Q y) = y := he.self_of_nhds hy.1.1
  have horth : ∀ v, ⟪diskNormal u (φ (Q y), b), fderiv ℝ φ (Q y) v⟫ = 0 := by
    have hh : diskNormal u (φ (Q y), F (Q y)) = ν (Q y) := hmatch.self_of_nhds
    rw [show F (Q y) = b from hFb] at hh
    rw [hh]
    exact ht.self_of_nhds
  have hdF := hF.differentiableAt one_ne_zero
  obtain ⟨hdet, hheight⟩ := hb (Q y) hFb hdF (hφ.differentiableAt one_ne_zero)
    (by rwa [heq]) (by rwa [heq]) horth (by rw [heq]; exact hl b hD y hy.1)
  rw [heq] at hheight
  obtain ⟨ψ, _, hψ, _⟩ := critical_oriented_chart hs hy (spatial_differentiable huy)
    (gradient_ne_of_unit (h1 b hD y hy.1).self_of_nhds)
  refine ⟨hheight, lt_of_le_of_ne (mem_closedBall.mp hy.1.2) ?_, ?_⟩
  · intro hR
    obtain ⟨hdg, hreg⟩ := rim_projection_derivative hs hy.1.1 hne hr hR hψ hQ he hφ
    exact hb' (Q y) hFb hdF hdet hdg hreg (by rw [heq, hR, sub_self])
  · obtain ⟨m, G, hm⟩ := recenter_branch (u := u) (d := b) hψ hQ he hφ hν hv ht hF hFb hdet hmatch
    exact ⟨ψ, m, G, hψ, hm⟩

end RemovableSingularityLean.FiniteGenus
