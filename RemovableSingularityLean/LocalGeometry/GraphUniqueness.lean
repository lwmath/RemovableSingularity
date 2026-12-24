/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.ODE.Basic
import RemovableSingularityLean.LocalGeometry.GraphFlowApproximation
import RemovableSingularityLean.LocalGeometry.GraphSmoothFrames
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen

/-!
# Uniqueness of geodesics on a C² surface graph

§2. Compare on short segments with arbitrary starting times.
Both trajectories have compact image between the meeting time and any
target time, so one smooth approximation works over the whole segment.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology ContDiff

/-- Recenter at the target, allowing the starting time to be either
endpoint. Only within-interval derivatives of the solution are needed. -/
private theorem tendsto_flow_sub_of_tendstoUniformlyOn_field
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : F → F} {W : ℕ → F → F} {Φ : ℕ → ℝ → F → F} {M : Set F} {C T : ℝ}
    (hC : 0 ≤ C) (hlim : TendstoUniformlyOn W V atTop M)
    (h0 : ∀ i, ∀ x ∈ M, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ M, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ Ioo (-T) T, ∀ x ∈ M,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ Ioo (-T) T, ∀ x ∈ M,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hb : ∀ i, ∀ τ ∈ Ioo (-T) T, ∀ x ∈ M, ‖fderiv ℝ (Φ i τ) x‖ ≤ C)
    {z : ℝ → F} {a b : ℝ} (hz : IsIntegralCurveOn z (fun _ => V) (uIcc a b))
    (hm : MapsTo z (uIcc a b) M) (hab : dist b a < T) :
    Tendsto (fun i => Φ i (b - a) (z a)) atTop (𝓝 (z b)) := by
  rw [Real.dist_eq] at hab
  have hτ (s : ℝ) (hs : s ∈ uIcc a b) : b - s ∈ Ioo (-T) T :=
    abs_lt.mp ((abs_sub_right_of_mem_uIcc hs).trans_lt hab)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hpos : 0 < C * ‖b - a‖ + 1 := by positivity
  let δ := ε / (C * ‖b - a‖ + 1)
  have hδ : 0 < δ := div_pos hε hpos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with i hi
  let D := fun s => fderiv ℝ (Φ i (b - s)) (z s) (V (z s) - W i (z s))
  have hd' (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivWithinAt (fun r => Φ i (b - r) (z r)) (D s) (uIcc a b) s :=
    hasDerivWithinAt_flow_recenter (hz s hs) (h0 i _ (hm hs)) (hW i _ (hm hs))
      (hlaw i _ (hτ s hs) _ (hm hs)) (hd i _ (hτ s hs) _ (hm hs))
  have hb' (s : ℝ) (hs : s ∈ uIcc a b) : ‖D s‖ ≤ C * δ := by
    have he : ‖V (z s) - W i (z s)‖ ≤ δ :=
      (dist_eq_norm _ _).symm.le.trans (hi _ (hm hs)).le
    exact ((fderiv ℝ (Φ i (b - s)) (z s)).le_opNorm _).trans
      (mul_le_mul (hb i _ (hτ s hs) _ (hm hs)) he (norm_nonneg _) hC)
  rw [dist_comm, dist_eq_norm]
  calc
    ‖z b - Φ i (b - a) (z a)‖ ≤ C * δ * ‖b - a‖ := by
      simpa only [sub_self, h0 i _ (hm right_mem_uIcc)] using
        (convex_uIcc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd' hb'
          left_mem_uIcc right_mem_uIcc
    _ = δ * (C * ‖b - a‖) := by rw [mul_comm C, mul_assoc]
    _ < δ * (C * ‖b - a‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ hpos.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {u : E → ℝ}

/-- The smooth flows compare with every short solution segment inside the
same compact neighborhood, for either orientation of the segment. -/
private theorem exists_graph_flow_sub_tendsto {M : Set (E × E)}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hM : IsCompact M) (hMU : MapsTo Prod.fst M U) :
    ∃ (T : ℝ) (Φ : ℕ → ℝ → (E × E) → E × E), 0 < T ∧
      ∀ (z : ℝ → E × E) (a b : ℝ), IsIntegralCurveOn z (fun _ => graphSpray u) (uIcc a b) →
        MapsTo z (uIcc a b) (interior M) → dist b a < T →
        Tendsto (fun i => Φ i (b - a) (z a)) atTop (𝓝 (z b)) := by
  obtain ⟨K, L, hK, hKU, hL, hML, f, C, T, hf, _, h1, h2, hC, _, hBi, hT, hex⟩ :=
    exists_graph_smooth_frames ho hu hM hMU
  have hsub : interior M ⊆ K ×ˢ L := interior_subset.trans (hML.trans interior_subset)
  have hlim := (tendstoUniformlyOn_graphSpray ho hK hKU hL hu h1 h2).2.mono hsub
  choose! Z P Y he hz hout _ _ _ _ _ using hex
  let Φ := fun i t x => Z i x t
  have h0 (i : ℕ) (x : E × E) (hx : x ∈ interior M) : Φ i 0 x = x :=
    he i x (interior_subset hx)
  have hc (i : ℕ) (x : E × E) (hx : x ∈ interior M) :
      IsIntegralCurveOn (fun s => Φ i s x) (fun _ => graphSpray (f i)) (Icc (-T) T) :=
    hz i x (interior_subset hx)
  have hpos : 0 ≤ C * (C * Real.exp (C * T)) := by positivity
  refine ⟨T, Φ, hT, fun z a b hz' hm hab =>
    tendsto_flow_sub_of_tendstoUniformlyOn_field hpos hlim h0 ?_ ?_ ?_ ?_ hz' hm hab⟩
  · intro i x hx
    have hv := (hc i x hx 0 ⟨neg_nonpos.mpr hT.le, hT.le⟩).hasDerivAt
      (Icc_mem_nhds (neg_lt_zero.mpr hT) hT)
    simpa only [h0 i x hx] using hv
  · intro i t ht x hx
    exact eventually_smooth_flow_law hT isOpen_interior (contDiff_graphSpray (hf i))
      (h0 i) (hc i) ht hx
  · intro i t ht x hx
    exact ((contDiffOn_graphFlow hT isOpen_interior (hf i) (h0 i) (hc i)).contDiffAt
      ((isOpen_Ioo.prod isOpen_interior).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
  · intro i t ht x hx
    exact graphFlow_derivative_bound hd (hf i) isOpen_interior hx (h0 i) (hc i) hC (hBi i)
      (hout i x (interior_subset hx)) (Ioo_subset_Icc_self ht)

/-- Two integral curves of the graph spray that meet in phase space agree
on their common time interval while both remain over the chart. -/
theorem eqOn_graph_integralCurve
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {I : Set ℝ} (hI : Convex ℝ I) {z w : ℝ → E × E}
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hw : IsIntegralCurveOn w (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) (hn : ∀ t ∈ I, (w t).1 ∈ U)
    {t : ℝ} (ht : t ∈ I) (he : z t = w t) : EqOn z w I := by
  intro r hr
  let J := uIcc t r
  have hJI : J ⊆ I := hI.ordConnected.uIcc_subset ht hr
  have hS : IsCompact (z '' J ∪ w '' J) :=
    (isCompact_uIcc.image_of_continuousOn (hz.continuousOn.mono hJI)).union
      (isCompact_uIcc.image_of_continuousOn (hw.continuousOn.mono hJI))
  have hSU : z '' J ∪ w '' J ⊆ Prod.fst ⁻¹' U :=
    union_subset (mapsTo_iff_image_subset.mp fun s hs => hm s (hJI hs))
      (mapsTo_iff_image_subset.mp fun s hs => hn s (hJI hs))
  obtain ⟨M, hM, hSM, hMU⟩ := exists_compact_between hS (ho.preimage continuous_fst) hSU
  obtain ⟨T, Φ, hT, hcmp⟩ := exists_graph_flow_sub_tendsto hd ho hu hM hMU
  have hstep (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (hab : dist b a < T)
      (heq : z a = w a) : z b = w b := by
    have hsub : uIcc a b ⊆ J := uIcc_subset_Icc ha hb
    have hsub' := hsub.trans hJI
    have h₁ := hcmp z a b (hz.mono hsub')
      (fun _ hs => hSM (Or.inl (mem_image_of_mem z (hsub hs)))) hab
    have h₂ := hcmp w a b (hw.mono hsub')
      (fun _ hs => hSM (Or.inr (mem_image_of_mem w (hsub hs)))) hab
    rw [heq] at h₁
    exact tendsto_nhds_unique h₁ h₂
  refine isPreconnected_uIcc.induction₂' (s := J) (fun a b => z a = w a → z b = w b)
    ?_ (fun _ _ _ _ _ _ hab hbc => hbc ∘ hab) left_mem_uIcc right_mem_uIcc he
  intro a ha
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hT)]
    with b hb hba
  exact ⟨hstep a b ha hb hba, hstep b a hb ha ((dist_comm _ _).trans_lt hba)⟩

end RemovableSingularityLean.LocalGeometry
