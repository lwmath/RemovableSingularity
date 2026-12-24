/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaBound
public import RemovableSingularityLean.FiniteGenus.DirectionAreaSphere
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tangency charts on a punctured surface window

§3. Recenter the normal graph to recognize critical points at
nearby parameters. A strict Jacobian comparison at the center then
holds on an entire relatively open piece of the surface.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "Σ₁" => (sphere (0 : E3) 1)

variable {S T : Set E3} {x n : E3} {φ ν θ : Plane → E3} {F : Plane → Plane}
    {U : E3 × E3 → ℝ} {D : Set Plane} {k : E3 → ℝ} {R C r : ℝ}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "Z" => (fun e : E3 => surface_critical S 0 R (fun y => U (y, e)))
local notation "Nᵤ" => (sphereDiskNormal U)

private theorem critical_of_matching {Q : E3 → Plane} {e : E3}
    (hs : embedded_surface S) (hx : x ∈ W) (hQ : ContDiff ℝ 1 Q)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → φ (Q y) = y) (hd : DifferentiableAt ℝ φ (Q x))
    (hU : DifferentiableAt ℝ (fun z => U (z, e)) x)
    (hm : ‖Nᵤ (x, e)‖ = 1) (ht : ∀ v, ⟪Nᵤ (x, e), fderiv ℝ φ (Q x) v⟫ = 0) :
    x ∈ Z e := by
  obtain ⟨m, ψ, hψ⟩ := exists_normal_chart hs hx.1
  have hg : gradient (fun z => U (z, e)) x ≠ 0 := by
    intro hz
    change ‖normalize (gradient (fun z => U (z, e)) x)‖ = 1 at hm
    rw [hz, normalize_zero_eq_zero, norm_zero] at hm
    exact zero_ne_one hm
  refine (hψ.critical_iff_normal hs hx hU hg).mpr (hψ.unit_normal_sign hm ?_)
  let A := Q ∘ ψ
  have hdψ := hψ.2.2.1.differentiableAt (by norm_num)
  have hψ0 := hψ.2.1
  have ha : DifferentiableAt ℝ A 0 := (hQ.differentiable one_ne_zero _).comp 0 hdψ
  have hl : Tendsto ψ (𝓝 0) (𝓝 x) := hψ0 ▸ hdψ.continuousAt
  have heq : φ ∘ A =ᶠ[𝓝 0] ψ :=
    ((hl.eventually he).and hψ.2.2.2.1).mono fun _ hb => hb.1 hb.2
  have ha0 : A 0 = Q x := congrArg Q hψ0
  have hd' : DifferentiableAt ℝ φ (A 0) := by rwa [ha0]
  have hder := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd' ha, ha0] at hder
  intro v
  rw [← hder]
  exact ht _

private theorem normal_chart.lipschitz_two (h : normal_chart S x n φ) :
    ∃ t ∈ 𝓝 (0 : Plane), LipschitzOnWith 2 φ t := by
  have hd : ContDiffAt ℝ 1 φ 0 := h.2.2.1.of_le (by norm_num)
  obtain ⟨i, hi, _⟩ := h.2.2.2.2.2.1
  have hbound : ‖fderiv ℝ φ 0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [hi, i.norm_map, one_mul]
  refine hd.exists_lipschitzOnWith_of_nnNorm_lt 2 ?_
  rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_ofNat]
  exact hbound.trans_lt (by norm_num)

private theorem local_det_bound (hx : x ∈ T) (hk : ContinuousOn k T)
    (hφ : Tendsto φ (𝓝 0) (𝓝 x)) (hF : ContDiffAt ℝ 1 F 0)
    (hbound : ‖k x‖ < C * |(fderiv ℝ F 0).det|) :
    ∀ᶠ a in 𝓝 0, φ a ∈ T → ‖k (φ a)‖ ≤ C * |(fderiv ℝ F a).det| := by
  have hc : ContinuousAt (fun a => C * |(fderiv ℝ F a).det|) 0 :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hF.continuousAt_fderiv one_ne_zero)).abs
  obtain ⟨s, hs, hs'⟩ := exists_between hbound
  have hlim : ∀ᶠ y in 𝓝 x, y ∈ T → ‖k y‖ < s :=
    eventually_nhdsWithin_iff.mp ((hk x hx).norm.eventually (gt_mem_nhds hs))
  filter_upwards [hφ.eventually hlim, hc.eventually (lt_mem_nhds hs')] with a ha ha' ht
  exact ((ha ht).trans ha').le

private theorem normal_chart.angular_piece
    (hs : embedded_surface S) (hx : x ∈ T) (hT : T ⊆ W) (hk : ContinuousOn k T)
    (h : normal_chart S x n φ) (hν : ∀ᶠ a in 𝓝 0, ‖ν a‖ = 1)
    (ht : ∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0)
    (hU : ∀ e, ‖e‖ = 1 → ∀ y ∈ W, DifferentiableAt ℝ (fun z => U (z, e)) y)
    (hF : ContDiffAt ℝ 1 F 0) (hD : ∀ᶠ a in 𝓝 0, F a ∈ D)
    (hm : ∀ᶠ a in 𝓝 0, ‖θ (F a)‖ = 1 ∧ Nᵤ (φ a, θ (F a)) = ν a)
    (hbound : ‖k x‖ < C * |(fderiv ℝ F 0).det|) :
    ∃ t : Set Plane, IsOpen t ∧ LipschitzOnWith 2 φ t ∧ InjOn φ t ∧
      (∀ᶠ y in 𝓝 x, y ∈ T → y ∈ φ '' t) ∧ ∀ a ∈ t, φ a ∈ T →
        DifferentiableAt ℝ F a ∧ ‖k (φ a)‖ ≤ C * |(fderiv ℝ F a).det| ∧
        F a ∈ D ∧ φ a ∈ Z (θ (F a)) := by
  obtain ⟨Q, hleft, hright⟩ := h.2.2.2.2.1
  let P := fun y => Q (y - x)
  have hc : ContDiff ℝ 1 P := Q.contDiff.comp (contDiff_id.sub contDiff_const)
  have hlim : Tendsto P (𝓝 x) (𝓝 0) := by
    simpa only [P, sub_self, map_zero] using hc.continuous.tendsto x
  have hφ := h.2.2.1
  have hl : Tendsto φ (𝓝 0) (𝓝 x) := h.2.1 ▸ hφ.continuousAt
  have ha : ∀ᶠ a in 𝓝 (0 : Plane), P (φ a) = a ∧ (φ a ∈ T →
      DifferentiableAt ℝ F a ∧ ‖k (φ a)‖ ≤ C * |(fderiv ℝ F a).det| ∧
      F a ∈ D ∧ φ a ∈ Z (θ (F a))) := by
    filter_upwards [hleft, hl.eventually hright.eventually_nhds, hν, ht, hm, hD,
      hφ.eventually (by norm_num), hF.eventually (by norm_num), local_det_bound hx hk hl hF hbound]
      with a ha ha' hn ht' hm' hD' hd hf hb
    refine ⟨ha, fun hx' => ⟨hf.differentiableAt one_ne_zero, hb hx', hD', ?_⟩⟩
    have hex : P (φ a) = a := ha
    refine critical_of_matching hs (hT hx') hc (φ := φ) ha' ?_
      (hU _ hm'.1 _ (hT hx')) ?_ ?_
    · rw [hex]
      exact hd.differentiableAt (by norm_num)
    · rw [hm'.2, hn]
    · rw [hm'.2, hex]
      exact ht'
  obtain ⟨t, ht', hL⟩ := h.lipschitz_two
  obtain ⟨V, hV, ho, hz⟩ := _root_.mem_nhds_iff.mp (inter_mem ht' ha)
  have hi : LeftInvOn P φ V := fun _ h => (hV h).2.1
  refine ⟨V, ho, hL.mono (hV.trans inter_subset_left), hi.injOn, ?_, fun _ h => (hV h).2.2⟩
  filter_upwards [hright, hlim.eventually (ho.mem_nhds hz)] with y hy hy' hyT
  exact ⟨P y, hy', hy (hT hyT).1⟩

private theorem inverse_in_sphere
    (hr : r < 1)
    (hN : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 Nᵤ (y, e) ∧
      ‖Nᵤ (y, e)‖ = 1 ∧ directionError (Nᵤ ∘ Prod.mk y) e ≤ r) (hn : ‖n‖ = 1) :
    directionInverse Nᵤ (x, n) ∈ Σ₁ := by
  have hn' := hN.self_of_nhds
  rw [mem_sphere, dist_zero_right]
  exact (directionInverse_spec (N := Nᵤ)
    (fun e he => (((hn' e he).1.differentiableAt one_ne_zero).hasFDerivAt.comp e
      ((hasFDerivAt_const x e).prodMk (hasFDerivAt_id e))).differentiableAt)
    (fun e he => (hn' e he).2.1) hr (fun e he => (hn' e he).2.2) hn).1

private theorem angular_maps_to {P : E3 → Plane}
    (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hd : ContDiffAt ℝ 1 ν 0) (hu : ∀ᶠ a in 𝓝 0, ‖ν a‖ = 1)
    (hr : r < 1)
    (hN : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 Nᵤ (y, e) ∧
      ‖Nᵤ (y, e)‖ = 1 ∧ directionError (Nᵤ ∘ Prod.mk y) e ≤ r)
    (he : ∀ᶠ e in 𝓝 (directionInverse Nᵤ (x, n)), e ∈ Σ₁ → P e ∈ D) :
    ∀ᶠ a in 𝓝 0, angularDirection Nᵤ φ ν P a ∈ D := by
  have hφ : Tendsto φ (𝓝 0) (𝓝 x) := h.2.1 ▸ h.2.2.1.continuousAt
  have hl : Tendsto ν (𝓝 0) (𝓝 n) := hν ▸ hd.continuousAt
  have hlim := (contDiffAt_directionInverse hr hN h.1).continuousAt.tendsto.comp
    (hφ.prodMk_nhds hl)
  filter_upwards [hlim.eventually he, hφ.eventually hN.eventually_nhds, hu] with a ha hn hv
  exact ha (inverse_in_sphere hr hn hv)

variable {ι : Type*} {P : ι → E3 → Plane} {E : ι → Plane → E3}
    {A : ι → Set Plane} {G : E3 → E3 → ℝ} {m M H L : ℝ}

/-- On the part where the additive constant is dominated by a quarter
of the curvature term, use a single angular map on a whole surface piece.
The estimate only has to hold on the prescribed subset of the window. -/
theorem normal_chart.local_angular_control
    (hs : embedded_surface S) (hx : x ∈ T) (hT : T ⊆ W) (hk : ContinuousOn k T)
    (h : normal_chart S x n φ) (hx' : x ∈ ball (0 : E3) 1)
    (hν : ν 0 = n) (hd : ContDiffAt ℝ 1 ν 0) (hu : ∀ᶠ a in 𝓝 0, ‖ν a‖ = 1)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (hkx : ∀ b : Frame, k x = ∑ i, ∑ j, normalMatrix φ ν b i j ^ 2)
    (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ v, ⟪n, v⟫ = 0 → m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hH : |mixedNormalTrace G x n| ≤ H)
    (hU : ∀ e, ‖e‖ = 1 → ∀ y ∈ W, DifferentiableAt ℝ (fun z => U (z, e)) y)
    (hr : r < 1)
    (hN : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 Nᵤ (y, e) ∧
      ‖Nᵤ (y, e)‖ = 1 ∧ directionError (Nᵤ ∘ Prod.mk y) e ≤ r)
    (hL : ∀ e, ‖e‖ = 1 → ‖fderiv ℝ Nᵤ (x, e)‖ ≤ L)
    (hatlas : ∀ i, angular_patch (P i) (E i) (A i))
    (hcover : ∀ e ∈ Σ₁, ∃ i, ∀ᶠ z in 𝓝 e, z ∈ Σ₁ → P i z ∈ A i ∧ E i (P i z) = z)
    (hhigh : let c := m / (2 * M)
      H ^ 2 / (2 * m ^ 2) + (1 / 2 + 1 / (2 * c)) * (4 * L ^ 2) < c / 4 * ‖k x‖) :
    let c := m / (2 * M)
    ∃ (i : ι) (t : Set Plane), let f := angularDirection Nᵤ φ ν (P i)
      IsOpen t ∧ LipschitzOnWith 2 φ t ∧ InjOn φ t ∧
      (∀ᶠ y in 𝓝 x, y ∈ T → y ∈ φ '' t) ∧ ∀ a ∈ t, φ a ∈ T →
        DifferentiableAt ℝ f a ∧ ‖k (φ a)‖ ≤ 2 * (L * 2) ^ 2 / (c / 4) * |(fderiv ℝ f a).det| ∧
        f a ∈ A i ∧ φ a ∈ Z (E i (f a)) := by
  intro c
  have hc : 0 < c := div_pos hm (mul_pos two_pos hM)
  have he := inverse_in_sphere hr hN h.1
  obtain ⟨i, hi⟩ := hcover _ he
  have he' := (hi.self_of_nhds he).1
  have hi' := (hatlas i).2.2.2.2.2 _ he'
  have ha := angular_jacobian_bound hs h hx' hν hd hu ht hm hM hb hh hg hP hstat hH hr hN
    (hL _ (mem_sphere_zero_iff_norm.mp he)) (hatlas i).2.1 hi'.1 hi'.2
    (hi.mono fun _ hz hnorm => (hz (mem_sphere_zero_iff_norm.mpr hnorm)).2)
  obtain ⟨hf, hmatch, b, hb'⟩ := ha
  have hm' := angular_maps_to h hν hd hu hr hN
    (P := P i) (D := A i) (hi.mono fun _ hz hy => (hz hy).1)
  exact ⟨i, h.angular_piece hs hx hT hk hu ht hU hf hm' hmatch (by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (show 0 < c / 4 by positivity)]
    have hk0 : ‖k x‖ = ∑ j, ∑ l, normalMatrix φ ν b j l ^ 2 := by
      rw [Real.norm_eq_abs, hkx b, abs_of_nonneg]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← hk0] at hb'
    change H ^ 2 / (2 * m ^ 2) + (1 / 2 + 1 / (2 * c)) * (4 * L ^ 2) < c / 4 * ‖k x‖ at hhigh
    change c / 2 * ‖k x‖ - (H ^ 2 / (2 * m ^ 2) + (1 / 2 + 1 / (2 * c)) * (4 * L ^ 2)) ≤ _ at hb'
    linarith only [hhigh, hb'])⟩

end RemovableSingularityLean.FiniteGenus
