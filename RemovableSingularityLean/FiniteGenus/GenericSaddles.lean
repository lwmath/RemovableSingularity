/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RegularContact
public import RemovableSingularityLean.FiniteGenus.RimSphere
public import RemovableSingularityLean.RemovalCriteria.StrongEquation
public import RemovableSingularityLean.FiniteGenus.CriticalChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Generic saddles for spherical Hausdorff measure

§3. Use the regular branch through each genuine tangency.
The surface equation comes from stationarity. On each leaf only the
pointwise equation where it passes through the surface is needed. No Morse regularity of the C¹
height is assumed.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {R ρ a b m M : ℝ} {u : E3 × E3 → ℝ}
  {G : E3 → E3 → ℝ} {ℓ : E3 → ℝ → E3 → ℝ}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "K" => (insert (0 : E3) W : Set E3)
local notation "q" => (Subtype.mk (0 : E3) (mem_insert 0 W) : K)
local notation "Γ" => outer_rim S 0 R
local notation "U" => (fun d : E3 => fun y : E3 => u (y, d))
local notation "Z" => (fun d : E3 => surface_critical S 0 R (U d))
local notation "B" => (fun d : E3 => rim_critical S 0 R (U d))

private theorem leaf_conormal {f : E3 → ℝ} {L : ℝ → E3 → ℝ} {x : E3}
    (hu : DifferentiableAt ℝ f x)
    (hc : DifferentiableAt ℝ (fun z : E3 × ℝ => L z.2 z.1) (x, f x))
    (ht : fderiv ℝ (fun z : E3 × ℝ => L z.2 z.1) (x, f x) (0, 1) < 0)
    (hz : ∀ᶠ y in 𝓝 x, L (f y) y = 0) :
    normalize (gradient f x) = normalize (gradient (L (f x)) x) := by
  let J := fun z : E3 × ℝ => L z.2 z.1
  have he := fderiv_implicit_height (V := J) hu (differentiableAt_const (0 : ℝ)) hc ht.ne hz
  have hs : (fun y => 0 - J (y, f x)) = -(L (f x)) := by ext; simp [J]
  rw [hs, fderiv_neg, smul_neg, ← neg_smul] at he
  have hpos : 0 < -(fderiv ℝ J (x, f x) (0, 1))⁻¹ := neg_pos.mpr (inv_lt_zero.mpr ht)
  rw [gradient, he, map_smul, normalize_smul_of_pos hpos]
  rfl

/-- Along the graph of the height the spatial conormals agree on a
whole neighborhood. The fixed leaf is regular at the contact. -/
theorem leaf_conormal_near {f : E3 → ℝ} {L : ℝ → E3 → ℝ} {x : E3}
    (hu : ContDiffAt ℝ 1 f x) (hgrad : gradient f x ≠ 0)
    (hc : ContDiffAt ℝ 1 (fun z : E3 × ℝ => L z.2 z.1) (x, f x))
    (ht : fderiv ℝ (fun z : E3 × ℝ => L z.2 z.1) (x, f x) (0, 1) < 0)
    (hz : ∀ᶠ y in 𝓝 x, L (f y) y = 0) :
    (∀ᶠ y in 𝓝 x, normalize (gradient f y) = normalize (gradient (L (f y)) y)) ∧
      gradient (L (f x)) x ≠ 0 := by
  let J := fun z : E3 × ℝ => L z.2 z.1
  have hT : Tendsto (fun y => (y, f y)) (𝓝 x) (𝓝 (x, f x)) :=
    (continuousAt_id.prodMk hu.continuousAt).tendsto
  have hcont : ContinuousAt (fun z => fderiv ℝ J z (0, 1)) (x, f x) :=
    (hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have he : ∀ᶠ y in 𝓝 x, normalize (gradient f y) = normalize (gradient (L (f y)) y) := by
    filter_upwards [hu.eventually (by norm_num), hT.eventually (hc.eventually (by norm_num)),
      hT.eventually (hcont.eventually (gt_mem_nhds ht)), hz.eventually_nhds] with y hy hcy hty hgy
    exact leaf_conormal (f := f) (L := L) (hy.differentiableAt one_ne_zero)
      (hcy.differentiableAt one_ne_zero) hty hgy
  refine ⟨he, fun h => ?_⟩
  have h1 := norm_normalize hgrad
  rw [he.self_of_nhds] at h1
  simp [h] at h1

private theorem angular_on_graph {u : E3 × Plane → ℝ} {φ : Plane → E3} {x : E3} {d : Plane}
    (h0 : φ 0 = x) (hc : DifferentiableAt ℝ φ 0)
    (hN : DifferentiableAt ℝ (diskNormal u) (x, d))
    (hi : Function.Injective (fun w => fderiv ℝ (diskNormal u) (x, d) (0, w))) :
    Function.Injective (fun w => fderiv ℝ
      (fun p : Plane × Plane => diskNormal u (φ p.1, p.2)) (0, d) (0, w)) := by
  subst x
  have he := hN.hasFDerivAt.comp (0, d)
    ((hc.hasFDerivAt.comp (0, d) (f := Prod.fst) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  erw [he.fderiv]
  change Function.Injective (fun w => fderiv ℝ (diskNormal u) (φ 0, d)
    (fderiv ℝ φ 0 0, w))
  rw [map_zero]
  exact hi

/-- Simultaneous generic conclusions on the boundary and in the
interior. All are for the same height and the same direction. -/
theorem generic_saddle_window
    (hs : embedded_surface S) (hp : proper_in S (ball 0 ρ \ {0}))
    (hρ : R < ρ) (hR : 0 < R) (hr : regular_radius S 0 R)
    (hu : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 1 u (x, d))
    (hgrad : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, gradient (U d) x ≠ 0)
    (hN : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 1 (sphereDiskNormal u) (x, d))
    (herr : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, directionError (sphereDiskNormal u ∘ Prod.mk x) d < 1)
    (hl : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, u (x, d) = 0 →
      ∃ w, ⟪d, w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧ ‖x‖ / 2 ≤ ‖fderiv ℝ (fun b => u (x, b)) d w‖)
    (hgraph : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ∀ᶠ y in 𝓝 x,
      u (y, d) ∈ Icc a b ∧ ℓ d (u (y, d)) y = 0 ∧ AntitoneOn (fun t => ℓ d t y) (Icc a b))
    (hℓ : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 2 (ℓ d (u (x, d))) x)
    (hc : ∀ d, ‖d‖ = 1 → ∀ x ∈ W,
      ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ d z.2 z.1) (x, u (x, d)))
    (ht : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, fderiv ℝ (fun z : E3 × ℝ => ℓ d z.2 z.1)
      (x, u (x, d)) (0, 1) < 0)
    (hd : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, DifferentiableAt ℝ
      (fun z : E3 × ℝ => fderiv ℝ (ℓ d z.2) z.1) (x, u (x, d)))

    (hR1 : R < 1) (hm : 0 < m)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ x ∈ W, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hleaf : ∀ d, ‖d‖ = 1 → ∀ x ∈ W, let f := ℓ d (u (x,d))
      leafOperator G f x (leafNormal f x) = 0) :
    let σ := (μH[2] : Measure E3).restrict (sphere 0 1)
    let count := fun d => (B d).ncard
    (∀ᵐ d ∂σ, (B d).Finite ∧ (∀ z ∈ B d, simple_spherical_rim_zero S R u d z.val) ∧
      (∀ x ∈ Z d, u (x, d) ≠ 0 ∧ dist x 0 < R) ∧
      (∀ x ∈ Z d, ∃ (n : E3) (φ : Plane → E3) (e : Module.Basis (Fin 2) ℝ Plane),
        normal_chart S x n φ ∧
          (Matrix.of fun i j =>
            fderiv ℝ (fderiv ℝ (ℓ d (u (x, d)) ∘ φ)) 0 (e i) (e j)).det < 0) ∧
      (∀ x ∈ W, ∃ V ∈ 𝓝[W] x, (Z d ∩ V).Finite) ∧
      ∀ z ≠ q, z ∉ Γ → ¬ IsLocalExtr ((U d) ∘ (Subtype.val : K → E3)) z) ∧
    AEMeasurable count σ ∧ (∫⁻ d, (count d : ℝ≥0∞) ∂σ) < ∞ ∧
      Integrable (fun d => (count d : ℝ)) σ := by
  intro σ count
  have hud := fun d h x hx => (hu d h x hx).differentiableAt one_ne_zero
  obtain ⟨hbdy, hint⟩ := rim_count_on_sphere hs hp hρ hR hr hud hgrad hN herr
  refine ⟨?_, hint⟩
  have hz := ae_spherical_surface_contacts hs (fun hz => (hp.1 hz).2 rfl)
    hr hud hgrad hN herr hl
  filter_upwards [hbdy, ae_restrict_of_ae hz, ae_restrict_mem isClosed_sphere.measurableSet]
    with d hdB hdZ hmem
  have hdD := mem_sphere_zero_iff_norm.mp hmem
  obtain ⟨E, c, he, hE, h1, hi, hZ⟩ := hdZ hdD
  obtain ⟨hf, hsimple⟩ := hdB
  refine ⟨hf, hsimple, fun x hx => ⟨(hZ x hx).1, (hZ x hx).2.1⟩, ?_⟩
  have hux : ∀ x ∈ W, ContDiffAt ℝ 1 (U d) x := fun x hx =>
    (hu d hdD x hx).comp x (f := fun y => (y, d)) (contDiffAt_id.prodMk contDiffAt_const)
  suffices hhess : ∀ x ∈ Z d, ∃ (n : E3) (φ : Plane → E3) (e : Module.Basis (Fin 2) ℝ Plane),
      normal_chart S x n φ ∧ (Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ (ℓ d (u (x, d)) ∘ φ)) 0 (e i) (e j)).det < 0 from
    ⟨hhess, critical_window_of_leaf (ℓ := ℓ d) hs hux (hgraph d hdD) (hℓ d hdD)
      (hc d hdD) (hd d hdD) hhess⟩
  intro x hx
  obtain ⟨φ, ν, F, h, hν, hνc, hunit, hperp, hF0, hF, hdet, hbranch⟩ := (hZ x hx).2.2
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨_, φ, e.toBasis, h, ?_⟩
  subst d
  let v := fun p : E3 × Plane => u (p.1, E p.2)
  obtain ⟨hNd, hNd1, hNdi⟩ := diskNormal_in_chart (hN _ hdD x hx.1) (hgrad _ hdD x hx.1)
    (herr _ hdD x hx.1) hE h1 hi
  have hxB : x ∈ ball (0 : E3) 1 :=
    mem_ball.mpr (lt_trans (hZ x hx).2.1 hR1)
  have hφ := h.2.2.1.differentiableAt (by norm_num)
  have h0 := h.2.1
  have hν' := hνc.differentiableAt one_ne_zero
  have hv := hux x hx.1
  obtain ⟨he', hn⟩ := leaf_conormal_near (f := U (E c)) (L := ℓ (E c)) hv
    (hgrad _ hdD x hx.1) (hc _ hdD x hx.1) (ht _ hdD x hx.1)
    ((hgraph _ hdD x hx.1).mono fun _ hy => hy.2.1)
  have he : ∀ᶠ y in 𝓝 x, sphereDiskNormal u (y, E c) =
      normalize (gradient (ℓ (E c) (u (y, E c))) y) := he'
  have hG := hg _ hxB _ (norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero))
  have hG' : ContDiffAt ℝ 2 (G x) (sphereDiskNormal u (x, E c)) :=
    hG.comp _ (f := fun z => (x, z)) (contDiffAt_const.prodMk contDiffAt_id)
  let L := fun p : Plane × Plane => (φ p.1, p.2)
  have hL : DifferentiableAt ℝ L (0, F 0) :=
    (hφ.comp _ (f := Prod.fst) differentiableAt_fst).prodMk differentiableAt_snd
  have hL0 : L (0, F 0) = (x, c) := Prod.ext h0 hF0
  refine regular_stationary_saddle (G := G) (M := M) (ℓ := ℓ (E c)) (N := diskNormal v ∘ L)
    hs hx (hv.differentiableAt one_ne_zero) h hν hν' hunit hperp ?_ ?_ ?_
    (hF.differentiableAt one_ne_zero) hdet hbranch (hℓ (E c) hdD x hx.1) ?_ hn ?_
    e (hh x hxB) hG' hm ?_
    (stationary_trace_of_moving_normal hm hb hh hg hs hstat h hxB hν hν' hperp e) ?_
  · exact DifferentiableAt.comp _ (by rw [hL0]; exact hNd.differentiableAt one_ne_zero) hL
  · have hT' := hL.continuousAt.tendsto
    rw [hL0] at hT'
    exact hT'.eventually hNd1
  · rw [hF0]
    exact angular_on_graph (u := v) h0 hφ (hNd.differentiableAt one_ne_zero) hNdi
  · exact (toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt.comp _ (hd (E c) hdD x hx.1)
  · rw [hF0]
    have hT' := hφ.continuousAt.tendsto
    rw [h0] at hT'
    exact hT'.eventually he
  · obtain ⟨i, hi', hi''⟩ := h.2.2.2.2.2.1
    refine frameElliptic_of_hessian ?_ ?_ (hP x hx.1 _ h.1)
    · rw [show fderiv ℝ φ 0 ∘ e = i ∘ e from funext fun _ => hi' _]
      exact e.orthonormal.comp_linearIsometry i
    · exact fun j => (hi'' _).mpr ⟨e j, (hi' _).symm⟩
  · rw [he.self_of_nhds]
    exact hleaf (E c) hdD x hx.1

end RemovableSingularityLean.FiniteGenus
