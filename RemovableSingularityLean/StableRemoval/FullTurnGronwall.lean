/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnDisk
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Analysis.ODE.Gronwall

public section

/-!
# Comparing nearby trajectories on a controlled sheet

§7. On the intrinsic ball of a good point,
the tangent graph compares intrinsic and ambient distance.
The same ball gives a uniform Lipschitz bound for the angular
field in ambient coordinates, including critical points.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff NNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {p q : E3} {N : E3 → E3} {l : ℝ}

private theorem full_turn_disk_distance {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {R H : ℝ} (h : IsTangentGraphDisk S p i n u R H)
    (hq : q ∈ S) (hd : D S p q < E R) :
    D S p q ≤ E (2 * ‖p-q‖) := by
  obtain ⟨_,_,h₀,_,hc,_,_,P,hP,_,hG,hshort⟩ := h
  let G := tangentGraph p i n u
  let a := P q - P p
  obtain ⟨ha,hqa⟩ := hshort _ hq hd
  have ha' : ‖a‖ ≤ ‖p-q‖ := by
    unfold a
    rw [← map_sub,norm_sub_rev p]
    exact (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hlip : LipschitzOnWith 2 G (ball 0 R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    have hd (z) (hz : z ∈ ball (0:Plane) R) : DifferentiableAt ℝ G z :=
      differentiableAt_tangentGraph p i n
        ((hc.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by decide))
    exact (convex_ball (0:Plane) R).norm_image_sub_le_of_norm_fderiv_le hd
      (fun z hz => (hG z hz).2.2.1.trans (by norm_num)) hy hx
  let γ : ℝ → Plane := AffineMap.lineMap 0 a
  have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp ha)
  have hγ : MapsTo γ (Icc 0 1) (ball 0 R) :=
    (convex_ball _ _).mapsTo_lineMap (mem_ball_self hR) ha
  have hl : LipschitzWith (nndist 0 a) γ := lipschitzWith_lineMap _ _
  have hD := intrinsicEDist_le_of_lipschitzOnWith zero_le_one
    (show MapsTo (G ∘ γ) (Icc 0 1) S from fun _ ht => (hG _ (hγ ht)).1)
    (hlip.comp hl.lipschitzOnWith hγ)
  have he : G 0 = p := by simp [G,tangentGraph,h₀]
  change G a = q at hqa
  simp only [Function.comp_apply,γ,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,
    he,hqa,NNReal.coe_mul,coe_nndist,dist_zero_left,mul_one] at hD
  exact hD.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha' zero_le_two))

theorem full_turn_local_distance (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (h₁ : p ∈ S) (h₂ : q ∈ S) (hr : ‖p‖ ≤ 1/4) (hl : 0 < l)
    (hscale : l ≤ relativeCurvatureRadius S p)
    (h : D S p q ≤ E (l*‖p‖/1024)) :
    D S p q ≤ E (2*‖p-q‖) ∧
      ‖N p-N q‖ * ‖p‖ ≤ (4/l)*‖p-q‖ ∧
      ‖tubeCross (N p) p - tubeCross (N q) q‖ ≤ (1+4/l)*‖p-q‖ := by
  have hr' : 0 < ‖p‖ := norm_pos_iff.mpr (hp.1 h₁).2
  obtain ⟨hk,hks⟩ := full_turn_terminal_ball hp h₁ hr hscale
  have hcap := (le_div_iff₀ hr').mp hscale
  have hu := hcap.trans (cappedRadius_le_cap (by positivity : 0 ≤ ‖p‖/100) S p)
  let t := l*‖p‖/2
  have ht : 0 < t := half_pos (mul_pos hl hr')
  have ht' : t ≤ 1 := by unfold t; linarith only [hu,hr]
  have hκ (z) (hz : z ∈ S) (h : D S p z < E t) : t*gapBaseCurvature S z ≤ 1 := by
    have hpos := cappedRadius_pos hs (by positivity : 0 < ‖p‖/100) h₁
    have h₀ : t ≤ cappedRadius S (‖p‖/100) p / 2 := div_le_div_of_nonneg_right hcap zero_le_two
    have h₁' := gapBaseCurvature_le_of_intrinsicEDist_le_half hs
      (by positivity : 0 < ‖p‖/100) h₁ hz (h.le.trans (ENNReal.ofReal_le_ofReal h₀))
    linarith only [(le_div_iff₀ hpos).mp h₁',mul_le_mul_of_nonneg_right h₀
      (gapBaseCurvature_nonneg S z)]
  obtain ⟨i,u,hdisk⟩ := exists_uniform_tangent_disk hs h₁ hk (hks.trans inter_subset_left)
    ht ht' zero_le_one (fun _ hz h => subset_closure ⟨hz,h⟩) hκ
  have hD := full_turn_disk_distance hdisk h₂ (h.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by
      unfold t
      norm_num [tangentFraction]
      linarith only [mul_pos hl hr'])))
  have ha := (edist_le_intrinsicEDist _ _ _).trans h
  rw [edist_dist,dist_eq_norm,ENNReal.ofReal_le_ofReal_iff (by positivity)] at ha
  let b := 2*‖p-q‖/(l*‖p‖)
  have hb : b ∈ Ico (0:ℝ) (1/2) := by
    refine ⟨by unfold b; positivity,(div_lt_iff₀ (mul_pos hl hr')).mpr ?_⟩
    linarith only [ha,mul_pos hl hr']
  have hNb := full_turn_terminal_normal hs hp hc hn h₁ hr hl hscale h₂ hb
    (by unfold b; rw [div_mul_cancel₀ _ (mul_pos hl hr').ne']; exact hD)
  have hN : ‖N p-N q‖ * ‖p‖ ≤ (4/l)*‖p-q‖ := by
    refine (mul_le_mul_of_nonneg_right hNb hr'.le).trans_eq ?_
    unfold b
    field_simp
    ring
  refine ⟨hD,hN,?_⟩
  have hc' (v w : E3) : ‖tubeCrossL v w‖ ≤ ‖v‖*‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    exact (tubeCross_norm_sq v w).trans_le (sub_le_self _ (sq_nonneg _))
  change ‖tubeCrossL (N p) p - tubeCrossL (N q) q‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tubeCrossL (N q) p) _).trans ?_
  rw [← sub_apply,← map_sub,← map_sub]
  have h₃ := hc' (N q) (p-q)
  rw [(hn _ h₂).1,one_mul] at h₃
  linarith only [hc' (N p-N q) p,h₃,hN]

end RemovableSingularityLean.StableRemoval

/-!
# Intrinsic control up to the first exit

§7. Use the ambient differential inequality only
while the two points lie in the same intrinsic disk. At the first
possible exit this inequality and the graph comparison give a
strictly smaller intrinsic distance.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {N : E3 → E3} {X Y : ℝ → E3} {l T r d : ℝ}

private theorem full_turn_distance_continuous (hs : embedded_surface S)
    (hX : Continuous X) (hY : Continuous Y) (hx : ∀ t, X t ∈ S) (hy : ∀ t, Y t ∈ S) :
    Continuous (fun t => D S (X t) (Y t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h₁ : Tendsto X (𝓝 t) (𝓝[S] (X t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hX.continuousAt,Eventually.of_forall hx⟩
  have h₂ : Tendsto Y (𝓝 t) (𝓝[S] (Y t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hY.continuousAt,Eventually.of_forall hy⟩
  have h₃ := ((mass_distance_continuous hs (X t) _ (hx t)).tendsto.comp h₁).add
    ((mass_distance_continuous hs (Y t) _ (hy t)).tendsto.comp h₂)
  rw [intrinsicEDist_self (hx t),intrinsicEDist_self (hy t),zero_add] at h₃
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε => ?_
  filter_upwards [h₃.eventually (gt_mem_nhds hε)] with s h
  change D S (X t) (X s) + D S (Y t) (Y s) < ε at h
  refine ⟨tsub_le_iff_right.mpr ?_,?_⟩
  · have h₄ := intrinsicEDist_triangle S (X s) (Y s) (Y t)
    rw [intrinsicEDist_comm S (Y s) (Y t)] at h₄
    refine (intrinsicEDist_triangle S (X t) (X s) (Y t)).trans ?_
    exact (add_le_add le_rfl h₄).trans (by
      rw [add_left_comm]
      exact add_le_add_right h.le _)
  · have h₄ := intrinsicEDist_triangle S (X t) (Y t) (Y s)
    have h₅ := intrinsicEDist_triangle S (X s) (X t) (Y s)
    rw [intrinsicEDist_comm S (X s) (X t)] at h₅
    refine h₅.trans ((add_le_add le_rfl h₄).trans ?_)
    rw [add_left_comm]
    exact add_le_add_right h.le _

/-- Uniform intrinsic distance comparison along a good reference
trajectory. The bound involves no regularity of the radial level. -/
theorem full_turn_gronwall (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hr' : r ≤ 1/4) (hl : 0 < l)
    (hx : ∀ t, X t ∈ S ∧ ‖X t‖ = r ∧ HasDerivAt X (tubeCross (N (X t)) (X t)) t)
    (hy : ∀ t, Y t ∈ S ∧ HasDerivAt Y (tubeCross (N (Y t)) (Y t)) t)
    (hscale : ∀ t ∈ Icc 0 T, l ≤ relativeCurvatureRadius S (X t))
    (hd : 0 ≤ d) (hinit : D S (X 0) (Y 0) ≤ E d)
    (hsmall : 2*(d * Real.exp ((1+4/l)*T)) < l*r/1024) :
    ∀ t ∈ Icc 0 T, D S (X t) (Y t) ≤ E (2*(d * Real.exp ((1+4/l)*T))) ∧
      ‖X t - Y t‖ ≤ d * Real.exp ((1+4/l)*T) ∧
      ‖N (X t) - N (Y t)‖ * r ≤ (4/l)*(d * Real.exp ((1+4/l)*T)) := by
  let K := 1+4/l
  let R := E (l*r/1024)
  let A := fun t => D S (X t) (Y t)
  let f := fun t => X t - Y t
  let g := fun t => tubeCross (N (X t)) (X t) - tubeCross (N (Y t)) (Y t)
  have hK : 0 ≤ K := by unfold K; positivity
  have hX : Continuous X := continuous_iff_continuousAt.mpr fun t => (hx t).2.2.continuousAt
  have hY : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hy t).2.continuousAt
  have hA : Continuous A := full_turn_distance_continuous hs hX hY
    (fun t => (hx t).1) (fun t => (hy t).1)
  have hf : Continuous f := hX.sub hY
  have h0 : ‖f 0‖ ≤ d := by
    have h := (edist_le_intrinsicEDist _ _ _).trans hinit
    rwa [edist_dist,dist_eq_norm,ENNReal.ofReal_le_ofReal_iff hd] at h
  have hloc (t) (ht : t ∈ Icc 0 T) (h : A t ≤ R) :
      A t ≤ E (2*‖f t‖) ∧ ‖N (X t) - N (Y t)‖*r ≤ (4/l)*‖f t‖ ∧
        ‖g t‖ ≤ K*‖f t‖ := by
    have hrx := (hx t).2.1
    have h' := full_turn_local_distance hs hp hc hn (hx t).1 (hy t).1 (hrx.trans_le hr')
      hl (hscale t ht) (by rw [hrx]; exact h)
    rw [hrx] at h'
    exact h'
  have hb (t) (ht : t ∈ Icc 0 T) (hprev : ∀ s ∈ Ico 0 t, A s < R) :
      ‖f t‖ ≤ d * Real.exp (K*T) := by
    have hu := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0)
      (f' := g) (hf.continuousOn (s := Icc 0 t))
      (fun z _ => ((hx z).2.2.sub (hy z).2).hasDerivWithinAt) h0
      (fun z hz => by
        rw [add_zero]
        exact (hloc z ⟨hz.1,hz.2.le.trans ht.2⟩ (hprev z hz).le).2.2)
      t (right_mem_Icc.mpr ht.1)
    rw [sub_zero] at hu
    exact hu.trans ((gronwallBound_mono hd le_rfl hK ht.2).trans_eq (gronwallBound_ε0 _ _ _))
  intro t ht
  have h₀ : A 0 < R := by
    have h₁ : 1 ≤ Real.exp (K*T) := Real.one_le_exp (mul_nonneg hK (ht.1.trans ht.2))
    refine hinit.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).mpr ?_)
    change 2*(d*Real.exp (K*T)) < _ at hsmall
    linarith only [mul_le_mul_of_nonneg_left h₁ hd,hd,hsmall]
  have hstay (s) (hs : s ∈ Icc 0 T) : A s < R := by
    by_contra! h
    have hclosed : IsClosed (Icc 0 T ∩ A ⁻¹' Ici R) := isClosed_Icc.inter (isClosed_Ici.preimage hA)
    obtain ⟨u,hu,hmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
      ⟨s,hs,h⟩
    have hu₀ : 0 < u := lt_of_le_of_ne hu.1.1 (by rintro rfl; exact h₀.not_ge hu.2)
    have hprev (z) (hz : z ∈ Ico 0 u) : A z < R :=
      lt_of_not_ge fun h' => hz.2.not_ge (hmin ⟨⟨hz.1,hz.2.le.trans hu.1.2⟩,h'⟩)
    have hu' : A u ≤ R := by
      have hsub : closure (Ico 0 u) ⊆ A ⁻¹' Iic R :=
        closure_minimal (fun z hz => (hprev z hz).le) (isClosed_Iic.preimage hA)
      rw [closure_Ico hu₀.ne] at hsub
      exact hsub (right_mem_Icc.mpr hu₀.le)
    refine (not_lt_of_ge (show R ≤ A u from hu.2)) ((hloc u hu.1 hu').1.trans_lt ?_)
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_
    exact (mul_le_mul_of_nonneg_left (hb u hu.1 hprev) zero_le_two).trans_lt hsmall
  have ht' := hb t ht (fun z hz => hstay z ⟨hz.1,hz.2.le.trans ht.2⟩)
  obtain ⟨hD,hN,_⟩ := hloc t ht (hstay t ht).le
  exact ⟨hD.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht' zero_le_two)),ht',
    hN.trans (mul_le_mul_of_nonneg_left ht' (by positivity))⟩

end RemovableSingularityLean.StableRemoval
