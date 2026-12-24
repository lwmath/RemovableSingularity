/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import RemovableSingularityLean.LocalGeometry.MinDistanceSubpath
import RemovableSingularityLean.LocalGeometry.MinGeodesic
import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import RemovableSingularityLean.LocalGeometry.TangentExp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A uniform minimizing interval for the rays of a cell

§2 and §4. Lift each short unit geodesic and a minimizing
competitor to the same tangent disk. At time one their positions agree,
so the two-point estimate for the exponential forces equal initial
velocities. Their norms recover the two lengths, even for a constant
competitor.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane
local notation "I" => Icc (0 : ℝ) 1

variable {S K : Set E3} {p n : E3} {T r H : ℝ} {u : Plane → ℝ}
  {i : Plane →ₗᵢ[ℝ] E3} {γ V : ℝ → E3}

private theorem mass_ray_time_one {Z : ℝ → Phase} (ht : 0 ≤ T)
    (h0 : (Z 0).1 = 0)
    (hz : IsIntegralCurveOn Z (fun _ => graphSpray u) (Icc 0 T))
    (hm : ∀ s ∈ Icc 0 T, (Z s).1 ∈ ball 0 r) (hv : T ≠ 0 → ‖(Z 0).2‖ = 1) :
    ∃ (v : Plane) (z : ℝ → Phase), ‖v‖ = T ∧ (z 1).1 = (Z T).1 ∧
      z 0 = (0, v) ∧ IsIntegralCurveOn z (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z s).1 ∈ ball 0 r := by
  have hmap : MapsTo (fun s => s * T) I (Icc 0 T) :=
    fun _ hs => ⟨mul_nonneg hs.1 ht, mul_le_of_le_one_left ht hs.2⟩
  have hcurve := graphSpray_affine hz hmap
    (fun _ _ => (hasDerivAt_mul_const T).hasDerivWithinAt)
  refine ⟨T • (Z 0).2, _, ?_, ?_, ?_, hcurve, fun _ hs => hm _ (hmap hs)⟩
  · rw [norm_smul, Real.norm_of_nonneg ht]
    rcases ht.eq_or_lt with h|h
    · rw [← h, zero_mul]
    · rw [hv h.ne', mul_one]
  · rw [one_mul]
  · rw [zero_mul, h0]

/-- In a tangent disk, a competitor of least length has the same
time-one endpoint and therefore the same length as the original ray. -/
private theorem mass_graph_reach {X : Plane → E3} {Z : ℝ → Phase}
    (hg : IsMetricGraph u (ball 0 r) X S) (hd : fderiv ℝ u 0 = 0)
    (hh : ∀ a ∈ ball 0 r, ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ H)
    (hs : r * H ≤ 1 / 4)
    (hb : ∀ q ∈ S, intrinsicEDist S (X 0) q < ENNReal.ofReal r → q ∈ X '' ball 0 r)
    (ht : 0 < T) (hlt : T < r)
    (h0 : (Z 0).1 = 0) (hv : ‖(Z 0).2‖ = 1)
    (hz : IsIntegralCurveOn Z (fun _ => graphSpray u) (Icc 0 T))
    (hm : ∀ s ∈ Icc 0 T, (Z s).1 ∈ ball 0 r)
    (he : intrinsicEDist S (X 0) (X (Z T).1) ≤ ENNReal.ofReal T) :
    intrinsicEDist S (X 0) (X (Z T).1) = ENNReal.ofReal T := by
  obtain ⟨ρ, hTρ, hρ⟩ := exists_between hlt
  have hr := ht.trans hlt
  have ha := mem_ball_self (x := (0 : Plane)) hr
  have hsub := closedBall_subset_ball hρ (x := (0 : Plane))
  have hinside (q) (hq : q ∈ S) (hdist : intrinsicEDist S (X 0) q < ENNReal.ofReal ρ) :
      q ∈ X '' closedBall 0 ρ := by
    obtain ⟨a, h, rfl⟩ := hb q hq (hdist.trans_le (ENNReal.ofReal_le_ofReal hρ.le))
    have hdist' := (edist_le_intrinsicEDist _ _ _).trans_lt hdist
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hdist'
    exact ⟨a, mem_closedBall.mpr (by rw [dist_comm]; exact
      ((hg.2.2.2.2.1 0 ha a h).trans hdist'.le)), rfl⟩
  obtain ⟨L, Y, hL, hLρ, heq, hy0, hy1, hy, hyK, hspeed, _⟩ :=
    hg.exists_minimizing_geodesic (by simp) ha (isCompact_closedBall _ _) hsub hinside
      (hg.2.2.2.1 (hm T (right_mem_Icc.mpr ht.le)))
      (he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hTρ))
  have hyv (h : L ≠ 0) : ‖(Y 0).2‖ = 1 := by
    have hsz := hspeed 0 (left_mem_Icc.mpr hL)
    rw [hy0, hd, graphMetric, real_inner_self_eq_norm_sq, zero_apply, zero_mul, add_zero,
      ite_eq_right h] at hsz
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsz.trans (one_pow _).symm)
  obtain ⟨v, z, hv', hzt, hzr⟩ := mass_ray_time_one ht.le h0 hz hm (fun _ => hv)
  obtain ⟨w, y, hw', hyt, hyr⟩ :=
    mass_ray_time_one hL hy0 hy (fun s h => hsub (hyK s h)) hyv
  have hpos : (z 1).1 = (y 1).1 := hzt.trans ((hg.injOn
    (hm T (right_mem_Icc.mpr ht.le)) (hsub (hyK L (right_mem_Icc.mpr hL))) hy1.symm).trans hyt.symm)
  have hbound := norm_sub_graph_exp_sub_le hg.2.1 hd hh hs
    (hv'.le.trans hlt.le) (hw'.le.trans (hLρ.trans hρ).le) hzr hyr
  rw [hpos, sub_self, zero_sub, norm_neg] at hbound
  have hH := (norm_nonneg (fderiv ℝ (fderiv ℝ u) 0)).trans (hh _ ha)
  have hsmall : 10 * (r * H) ^ 2 < 1 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg hr.le hH) hs 2]
  have hvw : v = w := by
    by_contra hne
    exact hbound.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hsmall)
  rw [heq, ← hw', ← hv', hvw]

theorem mass_tangent_reach (hdisk : IsTangentGraphDisk S p i n u r H)
    (hs : r * H ≤ 1 / 4) (ht : 0 < T) (hlt : T < r)
    (h0 : γ 0 = p) (h : ∀ s ∈ Icc 0 T, ∀ᶠ t in 𝓝 s, MassUnitAt S γ V t) :
    intrinsicEDist S p (γ T) = ENNReal.ofReal T := by
  have hm : MapsTo γ (Icc 0 T) S := fun _ h' => (h _ h').self_of_nhds.1
  have hl : LipschitzOnWith 1 γ (Icc 0 T) := by
    refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := V)
      (fun s hs => (h s hs).self_of_nhds.2.2.1.hasDerivWithinAt) ?_
    intro s hs
    change ‖V s‖ ≤ 1
    exact (h s hs).self_of_nhds.2.1.le
  have he (s) (hs : s ∈ Icc 0 T) : intrinsicEDist S p (γ s) ≤ ENNReal.ofReal s := by
    simpa only [h0, sub_zero] using intrinsicEDist_interval_le hm hl le_rfl hs.1 hs.2
  obtain ⟨hn, hi, hu0, hd, hu, _, hh, P, hP, _, hG, hshort⟩ := hdisk
  let c : MassChart S := ⟨p, n, i, u, ball 0 r, P, hn, hi, hP,
    isMetricGraph_of_frame isOpen_ball hu hn hi (o := p) (fun a ha => (hG a ha).1),
    fun a ha => (hG a ha).2.1, fun a ha => (hG a ha).2.2.2.1⟩
  have hc : c.X 0 = p := by simp only [c, MassChart.X, tangentGraph, hu0, map_zero,
    zero_smul, add_zero]
  have hball (q) (hq : q ∈ S) (hdist : intrinsicEDist S p q < ENNReal.ofReal r) :
      q ∈ c.X '' c.D := ⟨P q - P p, hshort _ hq hdist⟩
  have hmem (s) (hs : s ∈ Icc 0 T) : γ s ∈ c.X '' c.D :=
    hball _ (hm hs) ((he s hs).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.1).mpr (hs.2.trans_lt hlt)))
  let Z := fun s => (c.coord (γ s), c.P (V s))
  have hz : IsIntegralCurveOn Z (fun _ => graphSpray u) (Icc 0 T) :=
    fun s hs => (c.to_graph (hmem _ hs) (h s hs)).hasDerivWithinAt
  have hz0 : (Z 0).1 = 0 := by
    change P (γ 0) - P p = 0
    rw [h0, sub_self]
  have hv : ‖(Z 0).2‖ = 1 := by
    have ha := left_mem_Icc.mpr ht.le
    have hv₀ := h 0 ha
    have hdv := c.velocity (hmem 0 ha)
      (show MassTangent S (γ 0) (V 0) from
        ⟨γ, 0, rfl, hv₀.self_of_nhds.2.2.1, hv₀.mono fun _ h' => h'.1⟩)
    have hdu := (hu.contDiffAt (ball_mem_nhds _ (ht.trans hlt))).differentiableAt (by simp)
    change c.coord (γ 0) = 0 at hz0
    change fderiv ℝ (tangentGraph p i n u) (c.coord (γ 0)) (c.P (V 0)) = V 0 at hdv
    rw [hz0, fderiv_tangentGraph_apply p i n hdu, hd, zero_apply, zero_smul, add_zero] at hdv
    exact (i.norm_map _).symm.trans ((congrArg norm hdv).trans hv₀.self_of_nhds.2.1)
  have hT := right_mem_Icc.mpr ht.le
  have hend : c.X (Z T).1 = γ T := (c.coord_mem (hmem _ hT)).2
  have hmin := mass_graph_reach (X := c.X) (Z := Z) c.graph hd hh hs
    (by rw [hc]; exact hball) ht hlt hz0 hv hz
    (fun s hs => (c.coord_mem (hmem s hs)).1)
    (by rw [hc, hend]; exact he T hT)
  rwa [hc, hend] at hmin

/-- A unit-speed geodesic starting at a selected center realizes
intrinsic distance up to any time strictly below the tangent disk radius. -/
theorem mass_unit_reach (hs : embedded_surface S) (hp : p ∈ S)
    (hk : IsCompact K) (hks : K ⊆ S)
    (hq : 4 < gapBaseCurvature S p)
    (hcore : ∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (1 / (8 * gapBaseCurvature S p)) →
      x ∈ K ∧ gapBaseCurvature S x ≤ 2 * gapBaseCurvature S p)
    (ht : 0 < T) (hlt : T < (1 / 2048) / gapBaseCurvature S p)
    (h0 : γ 0 = p) (h : ∀ s ∈ Icc 0 T, ∀ᶠ t in 𝓝 s, MassUnitAt S γ V t) :
    intrinsicEDist S p (γ T) = ENNReal.ofReal T := by
  let Q := gapBaseCurvature S p
  change 4 < Q at hq
  have hQ : 0 < Q := by linarith only [hq]
  let L := 1 / (8 * Q)
  have hl : 0 < L := by unfold L; positivity
  have hl' : L ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < 8 * Q)).mpr (by linarith only [hq])
  obtain ⟨i, u, hdisk⟩ := exists_uniform_tangent_disk hs hp hk hks hl hl' (C := 1) zero_le_one
    (fun x hx hd => (hcore x hx hd.le).1) (fun x hx hd => by
      unfold L
      rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 8 * Q), mul_one]
      exact (hcore x hx hd.le).2.trans (by linarith only [hQ]))
  have hrad : tangentFraction 1 * L = (1 / 2048) / Q := by
    unfold L
    rw [div_mul_eq_div_div, ← mul_div_assoc]
    norm_num [tangentFraction]
  exact mass_tangent_reach hdisk (tangentFraction_small zero_le_one hl hl').2.2 ht
    (by rw [hrad]; exact hlt) h0 h

/-- Every direction in the fan has a minimizing representative beyond
the inner radius. Take the smaller of the curvature constant and 1/8192. -/
theorem mass_fan_reach {z : E3} {t d c : ℝ} {F : ℝ × ℝ → E3 × E3} {A : Set (ℝ × ℝ)}
    (hs : embedded_surface S) (hp : z ∈ S) (hk : IsCompact K) (hks : K ⊆ S)
    (ht : 0 < t) (ht' : t < 1 / 8) (hq : 1 / (2 * t) < gapBaseCurvature S z)
    (hcore : ∀ x ∈ S, intrinsicEDist S z x ≤ ENNReal.ofReal (1 / (8 * gapBaseCurvature S z)) →
      x ∈ K ∧ gapBaseCurvature S x ≤ 2 * gapBaseCurvature S z)
    (hc : c ≤ 1 / 8192) (hd : 0 < d)
    (hF : MassFlowOn S F (Ioo (-d) (2 * t))) (h0 : ∀ θ : ℝ, (F (0, θ)).1 = z)
    (hA : ∀ θ ∈ Prod.snd '' A, ∀ R ∈ Ioo 0 (2 * t),
      intrinsicEDist S z (F (R, θ)).1 = ENNReal.ofReal R → (R, θ) ∈ A) :
    ∀ θ ∈ Prod.snd '' A, ∃ R, c / gapBaseCurvature S z < R ∧ (R, θ) ∈ A ∧
      intrinsicEDist S z (F (R, θ)).1 = ENNReal.ofReal R := by
  let Q := gapBaseCurvature S z
  have hlarge : 1 < Q * (2 * t) := (div_lt_iff₀ (by positivity)).mp hq
  have hQ : 4 < Q := by
    refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 2 * t)
    linarith only [hlarge, ht']
  have hq₀ : 0 < Q := by linarith only [hQ]
  let R := (1 / 4096) / Q
  have hR : 0 < R := by unfold R; positivity
  have hRt : R < 2 * t := (div_lt_iff₀' hq₀).mpr (by linarith only [hlarge])
  have hsR : R < (1 / 2048) / Q := div_lt_div_of_pos_right (by norm_num) hq₀
  intro θ hθ
  have he : intrinsicEDist S z (F (R, θ)).1 = ENNReal.ofReal R := by
    refine mass_unit_reach (γ := fun r => (F (r, θ)).1) (V := fun r => (F (r, θ)).2)
      hs hp hk hks hQ hcore hR hsR (h0 θ) ?_
    intro s h
    exact (isOpen_Ioo.eventually_mem (show s ∈ Ioo (-d) (2 * t) from
        ⟨(neg_lt_zero.mpr hd).trans_le h.1, h.2.trans_lt hRt⟩)).mono
      fun _ hu => (hF _ hu θ).1
  have hsmall : c < 1 / 4096 := hc.trans_lt (by norm_num)
  exact ⟨R, div_lt_div_of_pos_right hsmall hq₀, hA θ hθ R ⟨hR, hRt⟩ he, he⟩

end RemovableSingularityLean.OneSidedCurvature
