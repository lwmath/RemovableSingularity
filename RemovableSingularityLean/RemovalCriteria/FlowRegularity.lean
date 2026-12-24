/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.CofactorArea
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint C¹ regularity of Euclidean flows

For a compactly supported C¹ field, rescale each short trajectory to
the unit interval. The integral equation is locally invertible in the
Banach space of continuous paths. Time translation and uniqueness
propagate the resulting C¹ regularity to the entire interval.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E)
local notation "J" => Icc (0 : ℝ) 1
local notation "Path₃" => C(↥J, E)
local notation "End₃" => E →L[ℝ] E

variable {Y : E → E} {x : E} {δ : ℝ} {Φ : ℝ → E → E}

private noncomputable def constantPath : E →L[ℝ] Path₃ where
  toFun := ContinuousMap.const ↥J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

private noncomputable def pathApply : C(↥J, End₃) →L[ℝ] Path₃ →L[ℝ] Path₃ :=
  let L : C(↥J, End₃) →ₗ[ℝ] Path₃ →ₗ[ℝ] Path₃ :=
    LinearMap.mk₂ ℝ
      (fun p q => ⟨fun s => p s (q s), p.continuous.clm_apply q.continuous⟩)
      (by intros; ext; rfl) (by intros; ext; rfl)
      (by intros; ext; simp only [ContinuousMap.add_apply, map_add]; rfl)
      (by intros; ext; simp only [ContinuousMap.smul_apply, map_smul]; rfl)
  have hb : ∀ p q, ‖L p q‖ ≤ 1 * ‖p‖ * ‖q‖ := by
    intro p q
    rw [one_mul]
    refine (ContinuousMap.norm_le (L p q) (mul_nonneg (norm_nonneg p) (norm_nonneg q))).mpr
      fun s => ?_
    exact ((p s).le_opNorm (q s)).trans (mul_le_mul (p.norm_coe_le_norm s)
      (q.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _))
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) («E» := C(↥J, End₃))
    (F := Path₃) (G := Path₃) L 1 hb

/-- The superposition map on continuous paths. Its derivative acts pointwise
by the spatial differential. -/
private theorem contDiff_postcomp (hY : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 ((⟨Y, hY.continuous⟩ : C(E,E)).comp : Path₃ → Path₃) := by
  let D : Path₃ → C(↥J, End₃) :=
    (⟨fderiv ℝ Y, hY.continuous_fderiv one_ne_zero⟩ : C(E,End₃)).comp
  have hc : Continuous D := ContinuousMap.continuous_postcomp _
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨pathApply ∘ D, pathApply.continuous.comp hc, ?_⟩
  intro p
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hδ⟩ := (Metric.continuousAt_iff (f := D) (a := p)).mp hc.continuousAt ε hε
  filter_upwards [ball_mem_nhds p hr] with q hq
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (q - p)))).mpr fun s => ?_
  have hb (z : E) (hz : z ∈ ball (p s) r) :
      ‖fderiv ℝ Y z - fderiv ℝ Y (p s)‖ ≤ ε := by
    let u := p + constantPath (z - p s)
    have hu : dist u p < r := by
      rw [dist_eq_norm, show u = p + constantPath (z - p s) from rfl, add_sub_cancel_left]
      rw [mem_ball, dist_eq_norm] at hz
      exact lt_of_le_of_lt (by
        refine (ContinuousMap.norm_le _ (norm_nonneg (z - p s))).mpr ?_
        exact fun _ => le_rfl) hz
    have hd := (ContinuousMap.dist_apply_le_dist s).trans_lt (hδ hu)
    change dist (fderiv ℝ Y (p s + (z - p s))) (fderiv ℝ Y (p s)) < ε at hd
    rw [add_sub_cancel, dist_eq_norm] at hd
    exact hd.le
  have hqs : q s ∈ ball (p s) r :=
    (ContinuousMap.dist_apply_le_dist s).trans_lt (show dist q p < r from hq)
  exact ((convex_ball (p s) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hY.differentiable one_ne_zero z) hb (mem_ball_self hr) hqs).trans
    (mul_le_mul_of_nonneg_left ((q - p).norm_coe_le_norm s) hε.le)

private noncomputable def pathVal (p : Path₃) (t : ℝ) : E := p (projIcc 0 1 zero_le_one t)

private theorem continuous_pathVal (p : Path₃) : Continuous (pathVal p) :=
  p.continuous.comp continuous_projIcc

private noncomputable def pathIntegral : Path₃ →L[ℝ] Path₃ :=
  let L : Path₃ →ₗ[ℝ] Path₃ :=
    { toFun := fun p => ⟨fun s => ∫ t in (0 : ℝ)..(s : ℝ), pathVal p t, by
        have h : Continuous (fun s => ∫ t in (0 : ℝ)..s, pathVal p t) := by
          refine continuous_iff_continuousAt.mpr fun s => ?_
          have hp := continuous_pathVal p
          exact (intervalIntegral.integral_hasDerivAt_right
            (hp.intervalIntegrable 0 s) (hp.stronglyMeasurableAtFilter _ _)
            hp.continuousAt).continuousAt
        exact h.comp continuous_subtype_val⟩
      map_add' := by
        intro p q
        apply ContinuousMap.ext
        intro s
        exact intervalIntegral.integral_add (μ := volume)
          ((continuous_pathVal p).intervalIntegrable 0 (s : ℝ))
          ((continuous_pathVal q).intervalIntegrable 0 (s : ℝ))
      map_smul' := by
        intro c p
        apply ContinuousMap.ext
        intro s
        exact intervalIntegral.integral_smul (μ := volume) (a := 0) (b := s) c (pathVal p) }
  L.mkContinuous 1 (by
    intro p
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ?_
    have h : ‖∫ t in (0 : ℝ)..(s : ℝ), pathVal p t‖ ≤ ‖p‖ * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => p.norm_coe_le_norm _
    rw [sub_zero, abs_of_nonneg s.2.1] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) s.2.2))

private noncomputable def integralField (hY : ContDiff ℝ 1 Y) : Path₃ → Path₃ :=
  pathIntegral ∘ (⟨Y, hY.continuous⟩ : C(E,E)).comp

private theorem contDiff_integralField (hY : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 (integralField hY) :=
  pathIntegral.contDiff.comp (contDiff_postcomp hY)

/-- Center the integral term at the constant path so the differential of
the triangular map at time zero is the identity. -/
private theorem contDiffAt_integral_solution {F : Path₃ → Path₃}
    (hF : ContDiff ℝ 1 F) {p : ℝ × E → Path₃}
    (ht : Tendsto p (𝓝 (0, x)) (𝓝 (constantPath x)))
    (he : ∀ᶠ u in 𝓝 ((0 : ℝ), x), p u = constantPath u.2 + u.1 • F (p u)) :
    ContDiffAt ℝ 1 p (0, x) := by
  let c := constantPath x
  let a := ((0 : ℝ), c)
  let T := fun q : ℝ × Path₃ => (q.1, q.2 - q.1 • (F q.2 - F c))
  let R := fun u : ℝ × E => (u.1, constantPath u.2 + u.1 • F c)
  have hc : ContDiffAt ℝ 1 T a :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub
      (contDiffAt_fst.smul ((hF.contDiffAt.comp _ contDiffAt_snd).sub contDiffAt_const)))
  have hD : HasFDerivAt T (ContinuousLinearEquiv.refl ℝ (ℝ × Path₃)).toContinuousLinearMap a := by
    have hu := hasFDerivAt_fst (𝕜 := ℝ) (p := a)
    have hv := hasFDerivAt_snd (𝕜 := ℝ) (p := a)
    have h := hu.prodMk (hv.sub (hu.smul
      (((hF.differentiable one_ne_zero a.2).hasFDerivAt.comp a hv).sub_const (F c))))
    convert h using 1
    · rfl
    · ext q <;> simp [a]
  let g := hc.localInverse hD one_ne_zero
  have hg : ContDiffAt ℝ 1 g (R (0, x)) := by
    rw [show R (0, x) = T a by
      ext <;> simp [R, T, a, c]]
    exact hc.to_localInverse hD one_ne_zero
  have hR : ContDiffAt ℝ 1 R (0, x) :=
    contDiffAt_fst.prodMk ((constantPath.contDiff.contDiffAt.comp _ contDiffAt_snd).add
      (contDiffAt_fst.smul contDiffAt_const))
  have hs : ∀ᶠ q in 𝓝 a, g (T q) = q :=
    (hc.toOpenPartialHomeomorph T hD one_ne_zero).eventually_left_inverse
      (hc.mem_toOpenPartialHomeomorph_source hD one_ne_zero)
  have ht' : Tendsto (fun u => (u.1, p u)) (𝓝 ((0 : ℝ), x)) (𝓝 a) :=
    continuousAt_fst.tendsto.prodMk_nhds ht
  refine (hg.comp (f := R) (0, x) hR).snd.congr_of_eventuallyEq ?_
  filter_upwards [ht'.eventually hs, he] with u hu he'
  have he'' : T (u.1, p u) = R u := by
    change (u.1, p u - u.1 • (F (p u) - F c)) = (u.1, constantPath u.2 + u.1 • F c)
    congr 1
    rw [smul_sub]
    conv => lhs; lhs; rw [he']
    abel
  rw [he''] at hu
  exact (congrArg Prod.snd hu).symm

private theorem scaled_time_mem {t s : ℝ} (ht : t ∈ Ioo (-δ) δ) (hs : s ∈ J) :
    t * s ∈ Ioo (-δ) δ := by
  apply abs_lt.mp
  rw [abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans_lt (abs_lt.mpr ht)

private theorem scaled_deriv
    (hf : ∀ x, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => Φ t x) (Y (Φ t x)) t)
    {t s : ℝ} (ht : t ∈ Ioo (-δ) δ) (hs : s ∈ J) (x : E) :
    HasDerivAt (fun s => Φ (t * s) x) (t • Y (Φ (t * s) x)) s := by
  have hm : HasDerivAt (fun r => t * r) t s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul t
  exact (hf _ _ (scaled_time_mem ht hs)).scomp (h := fun r => t * r) s hm

private theorem exists_scaled_paths
    (hY : ContDiff ℝ 1 Y) (h₀ : Φ 0 = id)
    (hf : ∀ x, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => Φ t x) (Y (Φ t x)) t) :
    ∃ p : ℝ × E → Path₃, ∀ u : ℝ × E, u.1 ∈ Ioo (-δ) δ →
      (∀ s : ↥J, p u s = Φ (u.1 * (s : ℝ)) u.2) ∧
        p u = constantPath u.2 + u.1 • integralField hY (p u) := by
  classical
  have hc (u : ℝ × E) (hu : u.1 ∈ Ioo (-δ) δ) :
      Continuous (fun s : ↥J => Φ (u.1 * (s : ℝ)) u.2) :=
    continuous_iff_continuousAt.mpr fun s =>
      (scaled_deriv hf hu s.2 u.2).continuousAt.comp continuousAt_subtype_val
  let p := fun u : ℝ × E => if hu : u.1 ∈ Ioo (-δ) δ then
    (⟨_, hc u hu⟩ : Path₃) else constantPath u.2
  refine ⟨p, fun u hu => ?_⟩
  have he (s : ↥J) : p u s = Φ (u.1 * (s : ℝ)) u.2 := by
    simp only [p, dite_eq_left hu, ContinuousMap.coe_mk]
  refine ⟨he, ?_⟩
  apply ContinuousMap.ext
  intro s
  let v : Path₃ := (⟨Y, hY.continuous⟩ : C(E,E)).comp (p u)
  have he' : (∫ r in (0 : ℝ)..(s : ℝ), u.1 • pathVal v r) =
      Φ (u.1 * (s : ℝ)) u.2 - Φ (u.1 * 0) u.2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => Φ (u.1 * r) u.2)
      (fun r hr => ?_) ((show Continuous (fun r => u.1 • pathVal v r)
        from (continuous_pathVal v).const_smul u.1).intervalIntegrable _ _)
    have hr' : r ∈ J := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) s.2 hr
    rw [pathVal, projIcc_of_mem _ hr']
    change HasDerivAt _ (u.1 • Y (p u ⟨r, hr'⟩)) _
    rw [he]
    exact scaled_deriv hf hu hr' u.2
  rw [intervalIntegral.integral_smul, mul_zero, h₀, id_eq] at he'
  change p u s = u.2 + u.1 • ∫ r in (0 : ℝ)..(s : ℝ), pathVal v r
  rw [he, he', add_sub_cancel]

private theorem integralField_bounded (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    ∃ C : ℝ, ∀ p : Path₃, ‖integralField hY p‖ ≤ C := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous hY.continuous
  refine ⟨‖pathIntegral‖ * M, fun p => ?_⟩
  let v : Path₃ := (⟨Y, hY.continuous⟩ : C(E,E)).comp p
  have h : ‖v‖ ≤ M := (v.norm_le ((norm_nonneg _).trans (hM 0))).mpr fun _ => hM _
  exact (pathIntegral.le_opNorm v).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

private theorem contDiffAt_flow_zero (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => Φ t x) (Y (Φ t x)) t) (x : E) :
    ContDiffAt ℝ 1 (Function.uncurry Φ) (0, x) := by
  obtain ⟨p, hp⟩ := exists_scaled_paths hY h₀ hf
  obtain ⟨C, hC⟩ := integralField_bounded hY hk
  have hs : ∀ᶠ u in 𝓝 ((0 : ℝ), x), u.1 ∈ Ioo (-δ) δ :=
    continuousAt_fst.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
  have he := hs.mono fun u hu => (hp u hu).2
  have hlim : Tendsto p (𝓝 ((0 : ℝ), x)) (𝓝 (constantPath x)) := by
    have hc : Continuous (fun u : ℝ × E => ‖u.1‖ * C + ‖constantPath u.2 - constantPath x‖) :=
      (continuous_fst.norm.mul continuous_const).add
        ((constantPath.continuous.comp continuous_snd).sub continuous_const).norm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun u => ‖u.1‖ * C + ‖constantPath u.2 - constantPath x‖) ?_ ?_
    · filter_upwards [he] with u hu
      change ‖p u - constantPath x‖ ≤ _
      conv => lhs; rw [hu, add_comm, add_sub_assoc]
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) le_rfl)
    · simpa only [norm_zero, zero_mul, sub_self, zero_add] using hc.tendsto ((0 : ℝ), x)
  have hd := contDiffAt_integral_solution (contDiff_integralField hY) hlim he
  let s : ↥J := ⟨1, zero_le_one, le_rfl⟩
  refine ((ContinuousMap.evalCLM ℝ (M := E) s).contDiff.contDiffAt.comp
    (f := p) (0, x) hd).congr_of_eventuallyEq ?_
  filter_upwards [hs] with u hu
  change Φ u.1 u.2 = p u s
  rw [(hp u hu).1, show (s : ℝ) = 1 from rfl, mul_one]

private theorem flow_translate {K : NNReal} (hl : LipschitzWith K Y) (h₀ : Φ 0 = id)
    (hf : ∀ x, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => Φ t x) (Y (Φ t x)) t)
    {s t : ℝ} (hs : s ∈ Ioo (-δ) δ) (ht : t ∈ Ioo (-δ) δ)
    (hd : t - s ∈ Ioo (-δ) δ) (x : E) :
    Φ t x = Φ (t - s) (Φ s x) := by
  let I := Ioo (max (-δ) (s - δ)) (min δ (s + δ))
  have hs' : s ∈ I := by
    refine ⟨max_lt hs.1 ?_, lt_min hs.2 ?_⟩ <;> linarith [hs.1, hs.2]
  have ht' : t ∈ I := by
    refine ⟨max_lt ht.1 ?_, lt_min ht.2 ?_⟩ <;> linarith [hd.1, hd.2]
  have hu (u) (h : u ∈ I) : u ∈ Ioo (-δ) δ ∧ u - s ∈ Ioo (-δ) δ := by
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h.1
    obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h.2
    exact ⟨⟨h₁, h₃⟩, by linarith, by linarith⟩
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => Y) (s := fun _ => univ)
    (f := fun t => Φ t x) (g := fun t => Φ (t - s) (Φ s x))
    (fun _ _ => hl.lipschitzOnWith) hs'
    (fun u h => ⟨hf _ _ (hu _ h).1, mem_univ _⟩) ?_ ?_ ht'
  · intro u h
    refine ⟨?_, mem_univ _⟩
    have hh := (hf (Φ s x) _ (hu _ h).2).scomp (h := fun r => r - s) u
      ((hasDerivAt_id' u).sub_const s)
    rw [one_smul] at hh
    exact hh
  · rw [sub_self, h₀, id_eq]

private theorem contDiffAt_flow_translate {K : NNReal} (hl : LipschitzWith K Y)
    (h₀ : Φ 0 = id)
    (hf : ∀ x, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => Φ t x) (Y (Φ t x)) t)
    {s t : ℝ} (hs : s ∈ Ioo (-δ) δ) (ht : t ∈ Ioo (-δ) δ)
    (hd : t - s ∈ Ioo (-δ) δ)
    (hc : ContDiffAt ℝ 1 (Function.uncurry Φ) (s, x))
    (hw : ContDiffAt ℝ 1 (Function.uncurry Φ) (t - s, Φ s x)) :
    ContDiffAt ℝ 1 (Function.uncurry Φ) (t, x) := by
  let R := fun u : ℝ × E => (u.1 - s, Φ s u.2)
  have hc' : ContDiffAt ℝ 1 (Φ s) x :=
    hc.comp (f := fun z => (s, z)) x (contDiffAt_const.prodMk contDiffAt_id)
  have hR : ContDiffAt ℝ 1 R (t, x) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk (hc'.comp _ contDiffAt_snd)
  have ht' : ∀ᶠ u in 𝓝 (t, x), u.1 ∈ Ioo (-δ) δ :=
    continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)
  have hd' : ∀ᶠ u in 𝓝 (t, x), u.1 - s ∈ Ioo (-δ) δ :=
    (continuousAt_fst.sub continuousAt_const).eventually (isOpen_Ioo.mem_nhds hd)
  refine (hw.comp (f := R) (t, x) hR).congr_of_eventuallyEq ?_
  filter_upwards [ht', hd'] with u hu hv
  exact flow_translate hl h₀ hf hs hu hv u.2

/-- Dependence on time and initial point for an ambient Euclidean flow.
The interval is the entire interval on which the trajectories are given. -/
theorem contDiffOn_euclidean_flow (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => Φ t x) (Y (Φ t x)) t) :
    ContDiffOn ℝ 1 (Function.uncurry Φ) (Ioo (-δ) δ ×ˢ univ) := by
  obtain ⟨M, hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hY.continuous_fderiv one_ne_zero)
  let K : NNReal := ⟨M, (norm_nonneg _).trans (hM 0)⟩
  have hl : LipschitzWith K Y := lipschitzWith_of_nnNorm_fderiv_le
    (hY.differentiable one_ne_zero) (fun x => hM x)
  let I := Ioo (-δ) δ
  have hz : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ, hδ⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩
  let P := fun s => ContDiffAt ℝ 1 (Function.uncurry Φ) (s, x)
  have hp (s) (hs : s ∈ I) : ∀ᶠ u in 𝓝[I] s, P s ↔ P u := by
    have hc := (contDiffAt_flow_zero hY hk hδ h₀ hf (Φ s x)).eventually (by norm_num)
    have h₁ : Tendsto (fun u => (u - s, Φ s x)) (𝓝 s) (𝓝 (0, Φ s x)) := by
      simpa only [Pi.sub_apply, id_eq, sub_self] using
        ((continuous_id.sub (continuous_const (y := s))).prodMk
          (continuous_const (y := Φ s x))).tendsto s
    have h₂ : Tendsto (fun u => (s - u, Φ u x)) (𝓝 s) (𝓝 (0, Φ s x)) := by
      simpa only [Pi.sub_apply, id_eq, sub_self] using
        (((continuousAt_const (y := s)).sub continuousAt_id).prodMk
          (hf x s hs).continuousAt).tendsto
    have hI : I ×ˢ (univ : Set E) ∈ 𝓝 ((0 : ℝ), Φ s x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
    filter_upwards [self_mem_nhdsWithin,
      (h₁.eventually hc).filter_mono nhdsWithin_le_nhds,
      (h₂.eventually hc).filter_mono nhdsWithin_le_nhds,
      (h₁.eventually (eventually_mem_set.mpr hI)).filter_mono nhdsWithin_le_nhds,
      (h₂.eventually (eventually_mem_set.mpr hI)).filter_mono nhdsWithin_le_nhds]
      with u hu hsu hus hsu' hus'
    exact ⟨fun h => contDiffAt_flow_translate hl h₀ hf hs hu hsu'.1 h hsu,
      fun h => contDiffAt_flow_translate hl h₀ hf hu hs hus'.1 h hus⟩
  have he : P 0 ↔ P t := isPreconnected_Ioo.induction₂ (fun s t => P s ↔ P t) hp
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hz ht
  exact (he.mp (contDiffAt_flow_zero hY hk hδ h₀ hf x)).contDiffWithinAt

/-- The ambient regularity hypothesis of the cofactor area argument is
automatic for the compactly supported C¹ test fields in stationarity. -/
theorem euclideanFlowRegularity_of_contDiff (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    euclideanFlowRegularity Y := by
  intro δ Φ hδ h₀ hf
  exact contDiffOn_euclidean_flow hY hk hδ h₀ fun x t ht =>
    hasDerivAt_iff_hasFDerivAt.mpr
      (((hf x t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)).hasFDerivAt)

local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {l : ℝ} {G : E → E → ℝ} {S : Set E} {ν : E → E}

/-- The localized Hausdorff stationarity test gives the punctured Euclidean
first variation on the surface for every measurable unit normal. -/
theorem euclidean_punctured_firstVariation
    (hl : 0 < l) (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hstat : stationary (N := E) G S P₀)
    (hs : embedded_surface S)
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) (hsub : tsupport Y ⊆ P₀) :
    Integrable (fun x => firstVariationDensity G Y x (ν x)) ((surfaceMeasure E).restrict S) ∧
      (∫ x, firstVariationDensity G Y x (ν x) ∂((surfaceMeasure E).restrict S)) = 0 :=
  punctured_firstVariation_of_embedded_stationary hl hb hh hg hν hn hstat hs
    (fun _ hc hk' _ => euclideanFlowRegularity_of_contDiff hc hk') Y hY hk hsub

/-- §3 in the Euclidean chart. The localized stationarity test
suffices for Wulff monotonicity, power growth, finite area at the puncture
and the first variation identity on the whole ball. -/
theorem wulff_power_and_stationarity_of_surface {U : ℝ} (hl : 0 < l) (hlu : l ≤ U) :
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
  obtain ⟨σ, t₀, hσ, hσ₂, ht₀, hu, hw⟩ := wulff_power_of_embedded_stationary hl hlu
  refine ⟨σ, t₀, hσ, hσ₂, ht₀, hu, ?_⟩
  intro G hh hg hb ht hr S hs he hstat
  exact hw hh hg hb ht hr hs he hstat (fun _ hc hk _ => euclideanFlowRegularity_of_contDiff hc hk)

end RemovableSingularityLean.RemovalCriteria
