/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.NormalCharts
public import RemovableSingularityLean.FiniteGenus.IsolatedHeight
public import RemovableSingularityLean.FiniteGenus.IndexEstimate
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Critical points of the height in the original window

§3. Transfer critical points between normal
charts and the embedded surface. Local finiteness is relative to the
punctured window. Only the extremum argument uses the compactification.
-/

public section

open Set Metric Filter Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {p x n : E3} {R : ℝ} {u : E3 → ℝ} {φ : Plane → E3}

local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "q" => (Subtype.mk p (mem_insert p W) : K)
local notation "U" => (u ∘ (Subtype.val : K → E3))
local notation "Γ" => outer_rim S p R
local notation "Z" => surface_critical S p R u

private theorem critical_in_parametrization {a : Plane}
    (hφ : DifferentiableAt ℝ φ a) (hm : ∀ᶠ b in 𝓝 a, φ b ∈ S)
    (hu : DifferentiableAt ℝ u (φ a)) (hz : φ a ∈ Z) : fderiv ℝ (u ∘ φ) a = 0 := by
  obtain ⟨_, f, hf, hc⟩ := hz
  have he : f ∘ φ =ᶠ[𝓝 a] fun _ => 0 :=
    (hm.and (hφ.continuousAt.eventually hf.2.2)).mono fun _ h => h.2.mp h.1
  have hd := (strict_surface_equation hf).1.hasFDerivAt.comp a hφ.hasFDerivAt
  have hs := hd.unique ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq he)
  rw [fderiv_comp _ hu hφ]
  exact ContinuousLinearMap.ext fun v => hc _ (DFunLike.congr_fun hs v)

/-- The existential definition by a surface equation is equivalent to
the zero derivative condition in any of the normal graph charts. -/
theorem normal_chart.critical_iff (h : normal_chart S x n φ) (hs : embedded_surface S)
    (hx : x ∈ W) (hu : DifferentiableAt ℝ u x) :
    x ∈ Z ↔ fderiv ℝ (u ∘ φ) 0 = 0 := by
  have h0 := h.2.1
  have hd := h.2.2.1.differentiableAt (by norm_num)
  have hu' : DifferentiableAt ℝ u (φ 0) := h0.symm ▸ hu
  constructor
  · intro hz
    exact critical_in_parametrization hd h.2.2.2.1 hu' (h0.symm ▸ hz)
  · intro hz
    obtain ⟨f, hf⟩ := hs x hx.1
    refine ⟨hx, f, hf, fun v hv => ?_⟩
    obtain ⟨a, rfl⟩ := (h.tangent hf v).mp hv
    rw [fderiv_comp _ hu' hd, h0] at hz
    exact DFunLike.congr_fun hz a

/-- Local isolation on the whole punctured window, including the rim.
No uniform separation of critical points is used near the puncture. -/
theorem normal_chart.local_finite (h : normal_chart S x n φ)
    (hu : ∀ y ∈ W, DifferentiableAt ℝ u y)
    (hi : ∀ᶠ a in 𝓝 (0 : Plane), fderiv ℝ (u ∘ φ) a = 0 → a = 0) :
    ∃ V ∈ 𝓝[W] x, (Z ∩ V).Finite := by
  obtain ⟨_, h0, hc, hm, ⟨Q, _, hQ⟩, _⟩ := h
  have ha : ∀ᶠ a in 𝓝 (0 : Plane), φ a ∈ Z → a = 0 := by
    filter_upwards [hi, hc.eventually (by norm_num), eventually_eventually_nhds.mpr hm]
      with a hi' hc' hm' hz
    exact hi' (critical_in_parametrization (hc'.differentiableAt (by norm_num)) hm'
      (hu _ hz.1) hz)
  have ht : Tendsto (fun y => Q (y - x)) (𝓝 x) (𝓝 0) := by
    have hcont : Continuous (fun y => Q (y - x)) := Q.continuous.comp (continuous_id.sub continuous_const)
    simpa only [sub_self, map_zero] using hcont.tendsto x
  have hiso : ∀ᶠ y in 𝓝 x, y ∈ Z → y = x := by
    filter_upwards [hQ, ht.eventually ha] with y hy hh hz
    have he := hy hz.1.1
    have he' := hh (he.symm ▸ hz)
    exact he.symm.trans (by rw [he', h0])
  refine ⟨{y | y ∈ Z → y = x}, mem_nhdsWithin_of_mem_nhds hiso, ?_⟩
  exact (finite_singleton x).subset fun y hy => hy.2 hy.1

/-- Interior extrema on the compactification would be extrema on the
graph. This uses only continuity of the parametrization near its center. -/
theorem normal_chart.no_extrema_in_window {z : K} (h : normal_chart S z.val n φ)
    (hz : z ≠ q) (hb : z ∉ Γ) (he : ¬ IsLocalExtr (u ∘ φ) 0) : ¬ IsLocalExtr U z := by
  obtain ⟨_, h0, hc, hm, _⟩ := h
  have hw : z.val ∈ W := (mem_insert_iff.mp z.property).resolve_left
    (fun h => hz (Subtype.ext h))
  have hi : z.val ∈ ball p R := mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hw.2) hb)
  have ht := hc.continuousAt.tendsto
  rw [h0] at ht
  have ht' : Tendsto φ (𝓝 0) (𝓝[K] z.val) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [hm, ht.eventually (isOpen_ball.mem_nhds hi)] with a ha ha'
    exact mem_insert_of_mem _ ⟨ha, ball_subset_closedBall ha'⟩
  intro hh
  apply he
  rcases hh with hh | hh
  · have hh' : ∀ᶠ y in 𝓝[K] z.val, u z.val ≤ u y := by
      rw [← map_nhds_subtype_val, eventually_map]
      exact hh
    left
    change ∀ᶠ a in 𝓝 (0 : Plane), u (φ 0) ≤ u (φ a)
    rw [h0]
    exact ht'.eventually hh'
  · have hh' : ∀ᶠ y in 𝓝[K] z.val, u y ≤ u z.val := by
      rw [← map_nhds_subtype_val, eventually_map]
      exact hh
    right
    change ∀ᶠ a in 𝓝 (0 : Plane), u (φ a) ≤ u (φ 0)
    rw [h0]
    exact ht'.eventually hh'

/-- The spatial differential of the leaf restricted to a C² chart
varies differentiably with the parameter. No second parameter derivative
enters the calculation. -/
theorem chart_leaf_differential {ℓ : ℝ → E3 → ℝ} {a : Plane} {s : ℝ}
    (hc : ContDiffAt ℝ 2 φ a)
    (hg : DifferentiableAt ℝ (fun p : E3 × ℝ => fderiv ℝ (ℓ p.2) p.1) (φ a, s))
    (hd : ∀ᶠ p in 𝓝 (φ a, s), DifferentiableAt ℝ (ℓ p.2) p.1) :
    DifferentiableAt ℝ (fun p : Plane × ℝ => fderiv ℝ (ℓ p.2 ∘ φ) p.1) (a, s) := by
  let j := fun p : Plane × ℝ => (φ p.1, p.2)
  have hj : DifferentiableAt ℝ j (a, s) :=
    ((hc.differentiableAt (by norm_num)).comp (a, s) (f := Prod.fst)
      differentiableAt_fst).prodMk differentiableAt_snd
  have hf := hg.hasFDerivAt.comp (a, s) hj.hasFDerivAt
  have hφ := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := (hφ.comp (a, s) (f := Prod.fst) differentiableAt_fst).hasFDerivAt
  apply (hf.clm_comp hs).differentiableAt.congr_of_eventuallyEq
  filter_upwards [hj.continuousAt.eventually hd,
    (continuous_fst.tendsto (a, s)).eventually (hc.eventually (by norm_num))] with p hp hp'
  exact fderiv_comp _ hp (hp'.differentiableAt (by norm_num))

/-- Starting with the actual height and ambient family, discharge the
local finiteness and both extremum hypotheses of signed_critical_count.
The negative determinant is only required at actual critical points. -/
theorem critical_window_of_leaf {ℓ : ℝ → E3 → ℝ} {a b : ℝ}
    (hs : embedded_surface S) (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (hgraph : ∀ x ∈ W, ∀ᶠ y in 𝓝 x,
      u y ∈ Icc a b ∧ ℓ (u y) y = 0 ∧ AntitoneOn (fun t => ℓ t y) (Icc a b))
    (hℓ : ∀ x ∈ W, ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hc : ∀ x ∈ W, ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x))
    (hd : ∀ x ∈ W, DifferentiableAt ℝ (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1) (x, u x))
    (hdet : ∀ x ∈ Z, ∃ (n : E3) (φ : Plane → E3) (B : Module.Basis (Fin 2) ℝ Plane), normal_chart S x n φ ∧
      (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (B i) (B j)).det < 0) :
    (∀ x ∈ W, ∃ V ∈ 𝓝[W] x, (Z ∩ V).Finite) ∧
    ∀ z ≠ q, z ∉ Γ → ¬ IsLocalExtr U z := by
  have step (x : E3) (hx : x ∈ W) :
      (∃ V ∈ 𝓝[W] x, (Z ∩ V).Finite) ∧
      ∀ z : K, z.val = x → z ≠ q → z ∉ Γ → ¬ IsLocalExtr U z := by
    obtain ⟨n, φ, B, h, hneg⟩ :
        ∃ (n : E3) (φ : Plane → E3) (B : Module.Basis (Fin 2) ℝ Plane), normal_chart S x n φ ∧ (x ∈ Z →
          (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (B i) (B j)).det < 0) := by
      by_cases hz : x ∈ Z
      · obtain ⟨n, φ, B, h, hh⟩ := hdet x hz
        exact ⟨n, φ, B, h, fun _ => hh⟩
      · obtain ⟨n, φ, h⟩ := exists_normal_chart hs hx.1
        exact ⟨n, φ, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, h, fun he => (hz he).elim⟩
    have h0 := h.2.1
    have hφ := h.2.2.1
    let v := u ∘ φ
    let g := fun t => ℓ t ∘ φ
    have hv : ContDiffAt ℝ 1 v 0 :=
      (show ContDiffAt ℝ 1 u (φ 0) by rw [h0]; exact hu x hx).comp 0
        (hφ.of_le (by norm_num))
    have ht := hφ.continuousAt.tendsto
    rw [h0] at ht
    have he := ht.eventually (hgraph x hx)
    have hcrit (hz : fderiv ℝ v 0 = 0) :
        (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (g (v 0))) 0 (B i) (B j)).det < 0 := by
      have hh := hneg ((h.critical_iff hs hx ((hu x hx).differentiableAt one_ne_zero)).mpr hz)
      simpa only [g, v, Function.comp_apply, h0] using hh
    constructor
    · refine h.local_finite (fun y hy => (hu y hy).differentiableAt one_ne_zero)
        (isolated_height_critical (g := g) hv ?_ (he.mono fun _ hy => hy.2.1)
          ?_ B fun hz => (hcrit hz).ne)
      · have ht' : Tendsto (fun y => (φ y, v y)) (𝓝 0) (𝓝 (x, u x)) := by
          exact ht.prodMk_nhds ((hu x hx).continuousAt.tendsto.comp ht)
        filter_upwards [hφ.eventually (by norm_num), ht'.eventually ((hc x hx).eventually
          (by norm_num))] with y hy hy'
        exact (hy'.differentiableAt one_ne_zero).comp (y, v y)
          (f := fun z : Plane × ℝ => (φ z.1, z.2))
          (((hy.differentiableAt (by norm_num)).comp (y, v y) (f := Prod.fst)
            differentiableAt_fst).prodMk differentiableAt_snd)
      · apply chart_leaf_differential hφ
        · simpa only [v, Function.comp_apply, h0] using hd x hx
        · simp only [Function.comp_apply, h0]
          filter_upwards [(hc x hx).eventually (by norm_num)] with z hz
          exact (hz.differentiableAt one_ne_zero).comp z.1 (f := fun y => (y, z.2))
            (differentiableAt_id.prodMk (differentiableAt_const z.2))
    · intro z hz hz' hb
      have hh : normal_chart S z.val n φ := hz.symm ▸ h
      apply hh.no_extrema_in_window hz' hb
      apply no_extremum_of_antitone_leaf (g := g) (a := a) (b := b)
        (hv.differentiableAt one_ne_zero) he _ B (fun hz => hcrit hz.fderiv)
      apply ContDiffAt.comp (f := φ) (g := ℓ (v 0)) 0 _ hφ
      simpa only [v, Function.comp_apply, h0] using hℓ x hx
  refine ⟨fun x hx => (step x hx).1, fun z hz hb => ?_⟩
  have hw : z.val ∈ W := (mem_insert_iff.mp z.property).resolve_left
    (fun h => hz (Subtype.ext h))
  exact (step z.val hw).2 z rfl hz hb

end RemovableSingularityLean.FiniteGenus
