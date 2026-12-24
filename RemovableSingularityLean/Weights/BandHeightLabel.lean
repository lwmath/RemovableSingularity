/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightCharts
public import RemovableSingularityLean.Weights.BandLabelAverageLip
public import RemovableSingularityLean.Weights.BandHeightProduct
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Lipschitz coefficients in a fixed band chart

A Lipschitz scalar on the surface need not have an ambient derivative
at almost every surface point. Extend it by the retraction of the
fixed band frame. Rademacher in the plane then gives the ambient
differentiability required in the product trace.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {T : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {l : ℕ} {p m : E3 → E3}
  {S : Finset ℝ} {a : ℝ → E3 → ℝ} {j : ℝ}

theorem band_height_retraction (hs : 0 < s)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    (h0 : u 0 = 0) (hf : bandFrame T M δ l c p m S a) (w : E3 → ℝ) :
    let Y := fun z => c + s • (i z + u z • n)
    ∀ᶠ x in 𝓝 (0:Plane), p (Y x) = Y x ∧
      (DifferentiableAt ℝ (w ∘ Y) x → DifferentiableAt ℝ (w ∘ p) (Y x)) := by
  intro Y
  let Q := i.toContinuousLinearMap.adjoint
  let R := fun z => s⁻¹ • Q (z-c)
  have hperp (v) : ⟪n,i v⟫ = 0 := (hi _).mpr ⟨v,rfl⟩
  obtain ⟨_,hqn,hqi⟩ := nh_graph_projection hperp
  have hr (z) : R (Y z) = z := by
    unfold R Y Q
    rw [add_sub_cancel_left,map_smul,map_add,hqi,map_smul,hqn,smul_zero,add_zero,
      inv_smul_smul₀ hs.ne']
  have hR (y : E3) : DifferentiableAt ℝ R y :=
    (Q.differentiableAt.comp y (differentiableAt_id.sub_const c)).const_smul s⁻¹
  have hy : Y 0 = c := by simp [Y,h0]
  have hmem : (0:Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hY : ContinuousAt Y 0 := continuousAt_const.add
    ((continuousAt_const (y := s)).smul (i.continuous.continuousAt.add
      ((hu.1 0 hmem).continuousAt.smul continuousAt_const)))
  have ht : Tendsto Y (𝓝 0) (𝓝 c) := by rw [← hy]; exact hY.tendsto
  have ht' : Tendsto Y (𝓝 0) (𝓝[T] c) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,(isOpen_ball.eventually_mem hmem).mono fun x hx => (hu.2.2 x hx).1⟩
  have hp : Tendsto p (𝓝 c) (𝓝[T] c) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [hf.1] using hf.2.1.continuousAt.tendsto,hf.2.2.1⟩
  have hv : Y '' ball 0 1 ∈ 𝓝[T] c := by rw [← hy]; exact (hu.2.2 0 hmem).2
  have he : ∀ᶠ z in 𝓝 c, Y (R (p z)) = p z := by
    filter_upwards [hp hv] with z hz
    obtain ⟨y,_,he⟩ := hz
    rw [← he,hr]
  filter_upwards [ht'.eventually hf.2.2.2.1,ht.eventually (hf.2.1.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr he)] with x hx hd he'
  refine ⟨hx,fun hw => ?_⟩
  have hw' : DifferentiableAt ℝ (w ∘ Y) ((R ∘ p) (Y x)) := by
    rw [Function.comp_apply,hx,hr]
    exact hw
  refine (hw'.comp _ ((hR _).comp _ (hd.differentiableAt one_ne_zero))).congr_of_eventuallyEq ?_
  exact he'.mono fun _ hz => congrArg w hz.symm

theorem band_height_lip_retraction (hs : 0 < s)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    (h0 : u 0 = 0) (hf : bandFrame T M δ l c p m S a)
    (hl : ∃ K V, V ∈ 𝓝 c ∧ LipschitzOnWith K w V) :
    let Y := fun z => c + s • (i z + u z • n)
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ x ∈ closedBall (0:Plane) r, p (Y x) = Y x) ∧
      (∃ C, LipschitzOnWith C ((w ∘ p) ∘ Y) (closedBall 0 r)) ∧
      ∀ᵐ x ∂volume.restrict (ball (0:Plane) r), DifferentiableAt ℝ (w ∘ p) (Y x) := by
  intro Y
  obtain ⟨K,V,hV,hK⟩ := hl
  have hmem : (0:Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hY : ContDiffAt ℝ 1 Y 0 := contDiffAt_const.add
    ((contDiffAt_const (c := s)).smul (i.toContinuousLinearMap.contDiff.contDiffAt.add
      (((hu.1 0 hmem).of_le (by decide)).smul contDiffAt_const)))
  have hy : Y 0 = c := by simp [Y,h0]
  have ht : Tendsto Y (𝓝 0) (𝓝 c) := by rw [← hy]; exact hY.continuousAt.tendsto
  obtain ⟨B,U,hU,hB⟩ := hY.exists_lipschitzOnWith
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp
    ((band_height_retraction hs hi hu h0 hf w).and
      (show ∀ᶠ x in 𝓝 (0:Plane), x ∈ U ∧ Y x ∈ V from inter_mem hU (ht hV)))
  filter_upwards [(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with r hr
  have hv (x) (hx : x ∈ closedBall (0:Plane) r) := hsub (closedBall_subset_ball hr hx)
  have hC : LipschitzOnWith (K * B) (w ∘ Y) (closedBall 0 r) :=
    hK.comp (hB.mono fun x hx => (hv x hx).2.1) (fun x hx => (hv x hx).2.2)
  refine ⟨fun x hx => (hv x hx).1.1,⟨K * B,?_⟩,?_⟩
  · intro x hx y hy
    have hx' : p (Y x) = Y x := (hv x hx).1.1
    have hy' : p (Y y) = Y y := (hv y hy).1.1
    simpa only [Function.comp_apply,hx',hy'] using hC hx hy
  · have hD := (hC.mono ball_subset_closedBall).ae_differentiableWithinAt
      (μ := volume) measurableSet_ball
    filter_upwards [ae_restrict_mem measurableSet_ball,hD] with x hx hd'
    exact (hv x (ball_subset_closedBall hx)).1.2 (hd'.differentiableAt (isOpen_ball.mem_nhds hx))

end RemovableSingularityLean.Weights

/-!
## Local weak identity at the center of the fixed chart

Only the height germ at the center and local Lipschitz continuity
of the coefficient are required. The radius is chosen after these
data, and the same weak derivatives work on every smaller disk.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {T : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {l : ℕ} {p m : E3 → E3}
  {S : Finset ℝ} {a : ℝ → E3 → ℝ} {j : ℝ}

theorem band_height_product_local (hT : embedded_surface T) (hs : 0 < s) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    (h0 : u 0 = 0) (hc : 0 < ‖c‖) (hf : bandFrame T M δ l c p m S a)
    (hh : ∀ y w (t : ℝ), F y (t • w) = |t| * F y w)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (c,nhGraphNormal i n u 0))
    {q : ℝ≥0∞} {W : Fin 2 → Fin 2 → Plane → ℝ}
    (hp : 1 ≤ q) (hH : ∀ x ∈ ball (0:Plane) (1/2), 0 < H x ∧ ContDiffAt ℝ 1 H x)
    (hw : ∀ k j,
      let D₀ := ball (0:Plane) (1/2)
      MemLp (W k j) q (volume.restrict D₀) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D₀ →
        (∫ x in D₀, ψ x * W k j x) = -(∫ x in D₀, D ψ x (b j) * D H x (b k)))
    (hd : ContDiffAt ℝ 1 h c) (hl : ∃ K V, V ∈ 𝓝 c ∧ LipschitzOnWith K w V)
    (he : ∀ᶠ z in 𝓝 (0:Plane), h (c + s • (i z + u z • n)) = s * H z) :
    let Y := fun z => c + s • (i z + u z • n)
    let E := nhGraphFrame i n u
    let Q := i.toContinuousLinearMap.adjoint
    let g := nhChartGradient Q E H
    let B := fun x => s⁻¹ • nhHessianColumn Q E x (fun j => ⟪g x,E j x⟫)
      (nhSlopePartial Q E H W x)
    let ν := fun x => gapBaseNormal T (Y x) (Y x)
    let f := fun x j => E j x
    let A := fun x j => gapTangentialShape T (gapBaseNormal T (Y x)) (Y x) (f x j)
    let L := fun x => bandProductTrace F (Y x) (ν x) (f x) (A x) h (w ∘ p) (B x)
    let V := fun x => (w (Y x) / h (Y x)) • bandTangent (ν x) h (Y x)
    ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/2 ∧
    (∀ x ∈ closedBall (0:Plane) r, p (Y x) = Y x) ∧
    MemLp (fun x => joArea Y x * (L x / ‖Y x‖^2)) q (volume.restrict (ball (0:Plane) r)) ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ (ball (0:Plane) r) →
      IntegrableOn (fun x => joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x)) (ball (0:Plane) r) ∧
      (∫ x in (ball (0:Plane) r), ψ x * (joArea Y x * (L x / ‖Y x‖^2))) =
        ∫ x in (ball (0:Plane) r), joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x) := by
  intro Y E Q g B ν f A L V
  let N := nhGraphNormal i n u
  have hperp (v) : ⟪n,i v⟫ = 0 := (hi _).mpr ⟨v,rfl⟩
  have hX := nh_graph_diff hn hperp (hu.1 0 (mem_ball_self zero_lt_one))
  have hy : Y 0 = c := by simp [Y,h0]
  have hY : ContinuousAt Y 0 :=
    continuousAt_const.add ((continuousAt_const (y := s)).smul hX.1.continuousAt)
  have ht : Tendsto Y (𝓝 0) (𝓝 c) := by rw [← hy]; exact hY.tendsto
  have hZ : Tendsto (fun z => (Y z,N z)) (𝓝 0) (𝓝 (c,N 0)) :=
    ht.prodMk_nhds hX.2.1.continuousAt.tendsto
  have hsmall : ∀ᶠ x in 𝓝 (0:Plane), ContDiffAt ℝ 3 (Function.uncurry F) (Y x,N x) ∧
      0 < ‖Y x‖ ∧ DifferentiableAt ℝ h (Y x) ∧ (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) := by
    filter_upwards [hZ.eventually (hg.eventually (by simp)),
      ht.norm.eventually (eventually_gt_nhds hc),ht.eventually (hd.eventually (by simp)),
      eventually_eventually_nhds.mpr he] with x hx hr hd' he'
    exact ⟨hx,hr,hd'.differentiableAt one_ne_zero,he'⟩
  obtain ⟨d,hd',hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  filter_upwards [band_height_lip_retraction hs hi hu h0 hf hl,
    (eventually_lt_nhds hd').filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with r hr hrd hr'
  have hK (x) (hx : x ∈ closedBall (0:Plane) r) := hsub (closedBall_subset_ball hrd hx)
  have hae : ∀ᵐ x ∂volume.restrict (ball (0:Plane) r),
      DifferentiableAt ℝ h (Y x) ∧ (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) ∧
        DifferentiableAt ℝ (w ∘ p) (Y x) := by
    filter_upwards [hr.2.2,ae_restrict_mem measurableSet_ball] with x hw' hx
    have hh' := hK x (ball_subset_closedBall hx)
    exact ⟨hh'.2.2.1,hh'.2.2.2,hw'⟩
  obtain ⟨hm,hj⟩ := band_height_product_disk (h := h) (w := w ∘ p)
    hT hs hn hi hu hh hr' hp (fun x hx => (hH x hx).2) hw
    (fun x hx => (hK x hx).1) (fun x hx => (hH x (closedBall_subset_ball hr' hx)).1)
    (fun x hx => (hK x hx).2.1) hr.2.1 hae
  refine ⟨hr',hr.1,hm,?_⟩
  intro ψ hψ hsup hsu
  obtain ⟨hi',heq⟩ := hj ψ hψ hsup hsu
  let V' := fun x => (w (p (Y x)) / h (Y x)) • bandTangent (ν x) h (Y x)
  have he' : (fun x => joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V' x)) =ᵐ[
      volume.restrict (ball (0:Plane) r)]
      fun x => joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : p (Y x) = Y x := hr.1 x (ball_subset_closedBall hx)
    simp only [V',V,hx']
  exact ⟨Integrable.congr hi' he',heq.trans (integral_congr_ae he')⟩

end RemovableSingularityLean.Weights

/-!
## The contribution of a single moving label

§6. In a neighborhood of the center the label is
followed on one target sheet. The averaged coefficient is extended
by the retraction p and is unchanged at points of the base sheet.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {T : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {l : ℕ} {p m : E3 → E3}
  {S : Finset ℝ} {a : ℝ → E3 → ℝ} {j : ℝ}

theorem band_height_product_label (hT : embedded_surface T) (hs : 0 < s) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    {v : Plane → ℝ} (hv : tubeWallUnit T c n s i v)
    (h0 : u 0 = 0) (hc : 0 < ‖c‖)
    (hd : ∀ z ∈ ball 0 1, ‖D u z‖ ≤ 1/32 ∧ ‖D v z‖ ≤ 1/12)
    (hh : ∀ y w (t : ℝ), F y (t • w) = |t| * F y w)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (c,nhGraphNormal i n u 0))
    {q : ℝ≥0∞} {W : Fin 2 → Fin 2 → Plane → ℝ}
    (hp : 1 ≤ q) (hH : ∀ x ∈ ball (0:Plane) (1/2), 0 < H x ∧ ContDiffAt ℝ 1 H x)
    (hw : ∀ k j,
      let D₀ := ball (0:Plane) (1/2)
      MemLp (W k j) q (volume.restrict D₀) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D₀ →
        (∫ x in D₀, ψ x * W k j x) = -(∫ x in D₀, D ψ x (b j) * D H x (b k)))
    (hl : ∀ z ∈ ball 0 (1/2),
      let Y := c + s • (i z + u z • n)
      let N := nhGraphNormal i n u z
      0 < H z ∧ (N = gapBaseNormal T Y Y ∨ N = -gapBaseNormal T Y Y) ∧
        Y + (s * H z) • N ∈ (fun w => c + s • (i w + v w • n)) '' ball 0 1)
    (hf : bandFrame T M δ l c p m S a) (hj : j ∈ S) (hne : j ≠ 0)
    (hhit : bandHit p m a j c ∈ (fun z => c + s • (i z + v z • n)) '' ball 0 1)
    {W₀ : E3 → ℝ} (hw' : ∀ z ∈ countDomain T M δ l, 0 < W₀ z)
    (hreg : bandRegular E3 T (countDomain T M δ l) W₀)
    {k : ℝ → ℝ} (hk : Continuous k) (hki : Integrable k) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    let h := bandHeight p a j
    let w := bandLabelAverage S W₀ p m a k θ t j
    let Y := fun z => c + s • (i z + u z • n)
    let E := nhGraphFrame i n u
    let Q := i.toContinuousLinearMap.adjoint
    let g := nhChartGradient Q E H
    let B := fun x => s⁻¹ • nhHessianColumn Q E x (fun j => ⟪g x,E j x⟫)
      (nhSlopePartial Q E H W x)
    let ν := fun x => gapBaseNormal T (Y x) (Y x)
    let f := fun x j => E j x
    let A := fun x j => gapTangentialShape T (gapBaseNormal T (Y x)) (Y x) (f x j)
    let L := fun x => bandProductTrace F (Y x) (ν x) (f x) (A x) h (w ∘ p) (B x)
    let V := fun x => (w (Y x) / h (Y x)) • bandTangent (ν x) h (Y x)
    ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/2 ∧
    (∀ x ∈ closedBall (0:Plane) r, p (Y x) = Y x) ∧
    MemLp (fun x => joArea Y x * (L x / ‖Y x‖^2)) q (volume.restrict (ball (0:Plane) r)) ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ (ball (0:Plane) r) →
      IntegrableOn (fun x => joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x)) (ball (0:Plane) r) ∧
      (∫ x in (ball (0:Plane) r), ψ x * (joArea Y x * (L x / ‖Y x‖^2))) =
        ∫ x in (ball (0:Plane) r), joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x) := by
  intro h w
  have ha := (hf.2.2.2.2.2.2.2.2.2.1 j hj).trans_ne hne
  have hr : 0 < ‖p c‖ := by rwa [hf.1]
  have hhd : ContDiffAt ℝ 1 h c :=
    ((hf.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1.abs ha).mul (hf.2.1.norm ℝ (norm_pos_iff.mp hr))
  have he := band_height_graph_germ hT hs hn hi hu hv hd
    (mem_ball_self (show (0:ℝ) < 1/2 by norm_num))
    (show c + s • (i 0 + u 0 • n) = c by simp [h0]) hf hj hhit hl
  have hLip := band_label_average_lip hf hw' hreg hj hne hk hki θ ht
  exact band_height_product_local (w := w) hT hs hn hi hu h0 hc hf hh hg hp hH hw hhd hLip he

end RemovableSingularityLean.Weights
