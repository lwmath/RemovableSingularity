/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlSurface
import RemovableSingularityLean.OneSidedCurvature.NHSheetOrientation
import RemovableSingularityLean.LocalGeometry.TangentInverse
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.Linarith

/-!
# Weak curl of a single actual label

§7. Use the fixed surface chart to restrict the coefficient
to the surface before differentiating it. All signs are relative
to the continuous unit normal in the original counting frame.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "μ" => surfaceMeasure E3

variable {S : Set E3} {c e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {d M T θ : ℝ} {u : Plane → ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {y : ℝ} {W : E3 → ℝ} {k : ℝ → ℝ}

theorem band_curl_height_test (hs : embedded_surface S)
    (hd' : 0 < d) (hn : ‖e‖ = 1) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu : tubeWallUnit S c e d j u) (h0 : u 0 = 0) (hc : 0 < ‖c‖)
    (hf : bandFrame S M δ i c p n s a) (hy : y ∈ s) (hne : y ≠ 0)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hk : Continuous k) (hi : Integrable k) (θ : ℝ) (ht : 0 < T) :
    let h := bandHeight p a y
    let w := bandLabelAverage s W p n a k θ T y
    let f := bandCurlDensity S n h (w ∘ p)
    let V := bandHeightField S h w
    ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ IntegrableOn f (S ∩ O) μ ∧
      higherLocalTest S O 1 f 0 (bandCurlFlux n V) 0 := by
  intro h w f V
  let Y := fun z => c + d • (j z + u z • e)
  let Q := j.toContinuousLinearMap.adjoint
  let R := fun z => d⁻¹ • Q (z-c)
  have hperp (v) : ⟪e,j v⟫ = 0 := (hj _).mpr ⟨v,rfl⟩
  obtain ⟨_,hqn,hqj⟩ := nh_graph_projection hperp
  have hR (x) : R (Y x) = x := by
    unfold Y R Q
    rw [add_sub_cancel_left,map_smul,inv_smul_smul₀ hd'.ne',map_add,hqj,map_smul,hqn,
      smul_zero,add_zero]
  have hQ (x) (_ : x ∈ ball (0:Plane) 1) : (d⁻¹ • Q) (Y x - c) = x := hR _
  have hC (x) (hx : x ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 Y x :=
    contDiffAt_const.add ((contDiffAt_const (c := d)).smul
      (nh_graph_diff hn hperp (hu.1 x hx)).1)
  have hS (x) (hx : x ∈ ball (0:Plane) 1) : Y x ∈ S := (hu.2.2 x hx).1
  have hY₀ : Y 0 = c := by simp [Y,h0]
  have hlim : Tendsto Y (𝓝 0) (𝓝 c) := by
    rw [← hY₀]
    exact (hC 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto
  have hh : ContDiffAt ℝ 1 h c := by
    have hc' : 0 < ‖p c‖ := by rwa [hf.1]
    exact (((hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).1).abs
      ((hf.2.2.2.2.2.2.2.2.2.1 y hy).trans_ne hne)).mul
      (hf.2.1.norm ℝ (norm_pos_iff.mp hc'))
  have hh' : 0 < h c := (band_height_tangent hf hc hy hne e).1
  have hnear : ∀ᶠ x in 𝓝 (0:Plane),
      ContDiffAt ℝ 1 h (Y x) ∧ 0 < h (Y x) ∧ ContinuousAt n (Y x) ∧
      (gapBaseNormal S (p (Y x)) (p (Y x)) = n (Y x) ∨
      gapBaseNormal S (p (Y x)) (p (Y x)) = -n (Y x)) := by
    filter_upwards [hlim.eventually (hh.eventually (by simp)),
      hlim.eventually (hh.continuousAt.eventually (lt_mem_nhds hh')),
      hlim.eventually (hf.2.2.2.2.2.1.eventually (by simp)),
      hlim.eventually hf.2.2.2.2.2.2.1] with x hx hpos hcn hsign
    exact ⟨hx,hpos,hcn.continuousAt,hsign⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hl := band_label_average_lip hf hw hreg hy hne hk hi θ ht
  have hv := band_height_lip_retraction hd' hj hu h0 hf hl
  obtain ⟨R',⟨⟨hpos,hR'⟩,hε'⟩,hret,⟨C,hC'⟩,hder⟩ :=
    (((eventually_mem_nhdsWithin.and
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 from nhdsWithin_le_nhds
        (eventually_lt_nhds zero_lt_one))).and
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), r < ε from nhdsWithin_le_nhds (eventually_lt_nhds hε))).and hv).exists
  change ∀ x ∈ closedBall (0:Plane) R', p (Y x) = Y x at hret
  have hR₀ : 0 < R' := hpos
  obtain ⟨r,hr₀,hr⟩ := exists_between hR₀
  have hsub' : closedBall (0:Plane) R' ⊆ ball 0 1 := closedBall_subset_ball hR'
  have hsign (x) (hx : x ∈ closedBall (0:Plane) R') :
      gapBaseNormal S (Y x) (Y x) = n (Y x) ∨
      gapBaseNormal S (Y x) (Y x) = -n (Y x) := by
    simpa only [hret x hx] using (hsub (closedBall_subset_ball hε' hx)).2.2.2
  have hopen : Y '' ball 0 r ∈ 𝓝[S] c := by
    have hcov : Y '' ball 0 1 ∈ 𝓝[S] c := by
      rw [← hY₀]
      exact (hu.2.2 0 (mem_ball_self zero_lt_one)).2
    have ht₀ : Tendsto R (𝓝 c) (𝓝 (0:Plane)) := by
      have hR₀ : R c = 0 := by simp [R]
      rw [← hR₀]
      exact (show Continuous R from by unfold R; fun_prop).continuousAt.tendsto
    filter_upwards [hcov,mem_nhdsWithin_of_mem_nhds (ht₀ (ball_mem_nhds _ hr₀))] with z hz hz'
    obtain ⟨x,_,rfl⟩ := hz
    exact ⟨x,by simpa only [mem_preimage,hR] using hz',rfl⟩
  obtain ⟨O,ho,hco,hO⟩ := mem_nhdsWithin.mp hopen
  have hO' : S ∩ O ⊆ Y '' ball 0 r := fun _ hz => hO ⟨hz.2,hz.1⟩
  have hN (x) (hx : x ∈ closedBall (0:Plane) R') : ‖n (Y x)‖ = 1 ∧ ContinuousAt n (Y x) := by
    refine ⟨?_,(hsub (closedBall_subset_ball hε' hx)).2.2.1⟩
    rcases hsign x hx with h'|h' <;>
      simpa only [h',norm_neg] using norm_gapBaseNormal hs (hS x (hsub' hx))
  have hT (x) (hx : x ∈ closedBall (0:Plane) R') (k) :
      ⟪n (Y x),fderiv ℝ Y x (b k)⟫ = 0 := by
    obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs (hS x (hsub' hx))
    have ht' := tangent_normal_deriv_zero hg ((hC x (hsub' hx)).differentiableAt (by decide))
      ((isOpen_ball.eventually_mem (hsub' hx)).mono hS) (b k)
    rw [← hg'] at ht'
    rcases hsign x hx with h'|h' <;> simpa only [h',inner_neg_left,neg_eq_zero] using ht'
  obtain ⟨hint,hweak⟩ := band_curl_surface hs hr₀ hr hR' hC hS hQ hO' hN hT
    (fun x hx => let H := hsub (closedBall_subset_ball hε' hx); And.intro H.1 H.2.1)
    hC' hder
  refine ⟨O,ho,hco,hint,hweak.congr ho ?_⟩
  filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter ho.measurableSet)] with z hz
  obtain ⟨x,hx,rfl⟩ := hO' hz
  have hp : p (Y x) = Y x := hret x (closedBall_subset_closedBall hr.le (ball_subset_closedBall hx))
  exact ⟨rfl,by simp only [bandCurlFlux,V,w,bandHeightField,Function.comp_apply,hp],rfl⟩

end RemovableSingularityLean.Weights
