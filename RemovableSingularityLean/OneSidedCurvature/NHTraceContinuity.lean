/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceRemainder
public import RemovableSingularityLean.LocalGeometry.NHRegular
public import RemovableSingularityLean.LocalGeometry.DTInterpolate
public import RemovableSingularityLean.LocalGeometry.ChartScale
import RemovableSingularityLean.LocalGeometry.DTInterpJet
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RemovableSingularityLean.LocalGeometry.ChartScaleBounds
import RemovableSingularityLean.OneSidedCurvature.TubeTaylor
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.NormNum

/-!
# Shape difference at the points joined by a short normal

§2. Interpolate the jets at the same parameter
point first. Moving the target parameter costs the Hölder modulus of
its jet. A final tangent lift compares the ambient shape columns.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => Plane →L[ℝ] ℝ
local notation "Hess" => Plane →L[ℝ] (Plane →L[ℝ] ℝ)
local notation "Jet" => Dual × Hess
local notation "D" => fderiv ℝ
variable {u v t : Plane → ℝ} {x y w : Plane} {n : E3} {I : Plane →ₗᵢ[ℝ] E3}
  {H K B M r ρ R p γ s : ℝ} {T : E3 →L[ℝ] E3}

local notation "X" => (fun (I : Plane →ₗᵢ[ℝ] E3) (n : E3) (f : Plane → ℝ) z => I z + f z • n)
local notation "N" => (fun (I : Plane →ₗᵢ[ℝ] E3) (n : E3) (f : Plane → ℝ) z =>
  I (graphNormalHorizontal (D f z)) + graphNormalVertical (D f z) • n)
local notation "J" => (fun (f : Plane → ℝ) z => (D f z,D (D f) z))

private theorem nh_shape_lift (I : Plane →ₗᵢ[ℝ] E3) (n : E3)
    (hu : ContDiffAt ℝ 2 u x) (w : Plane) :
    D (X I n u) x w = I w + D u x w • n ∧
    D (N I n u) x w = D (X I n u) x (graphShape (D u x) (D (D u) x) w) := by
  have hx := I.toContinuousLinearMap.hasFDerivAt.fun_add
    ((hu.differentiableAt (by decide)).hasFDerivAt.smul_const n)
  have he (v) : D (X I n u) x v = I v + D u x v • n := by
    rw [show D (X I n u) x = _ from hx.fderiv]
    rfl
  have hd := hasFDerivAt_graphNormal hu
  have hn := (I.toContinuousLinearMap.hasFDerivAt.comp x hd.fst).fun_add (hd.snd.smul_const n)
  refine ⟨he _,?_⟩
  rw [he,show D (N I n u) x = _ from hn.fderiv]
  rfl

private theorem nh_shape_delta {a : ℝ} (hn : ‖n‖ = 1)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v y)
    (hw : ‖w‖ ≤ 1) (hv' : ‖D v y‖ ≤ H) (hT : ‖T‖ ≤ M)
    (hTv : ∀ z, T (D (X I n v) y z) = D (N I n v) y z)
    (hp : ‖D v y - D u x‖ ≤ a) (hs : ‖graphShape (D u x) (D (D u) x)‖ ≤ K*H)
    (hd : ‖graphShape (D v y) (D (D v) y) - graphShape (D u x) (D (D u) x)‖ ≤ K*a) :
    ‖T (D (X I n u) x w) - D (N I n u) x w‖ ≤ (M + K + 2*H*K)*a := by
  let S := graphShape (D u x) (D (D u) x)
  let U := graphShape (D v y) (D (D v) y)
  have ha := (norm_nonneg _).trans hp
  have hM := (norm_nonneg _).trans hT
  have hH := (norm_nonneg _).trans hv'
  have hK := (norm_nonneg _).trans hs
  have hU := (norm_nonneg _).trans hd
  have h₁ (z) : ‖D (X I n u) x z - D (X I n v) y z‖ ≤ a * ‖z‖ := by
    rw [norm_sub_rev,(nh_shape_lift I n hv z).1,(nh_shape_lift I n hu z).1,
      add_sub_add_left_eq_sub,← sub_smul,norm_smul,hn,mul_one]
    exact (D v y - D u x).le_of_opNorm_le hp z
  have h₂ (z) : ‖D (X I n v) y z‖ ≤ (1+H)*‖z‖ := by
    rw [(nh_shape_lift I n hv z).1,add_mul,one_mul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,hn,mul_one,I.norm_map]
    exact add_le_add le_rfl ((D v y).le_of_opNorm_le hv' z)
  have h₃ : ‖S w‖ ≤ K*H := (S.le_of_opNorm_le hs w).trans (mul_le_of_le_one_right hK hw)
  have h₄ : ‖U w - S w‖ ≤ K*a := ((U - S).le_of_opNorm_le hd w).trans
    (mul_le_of_le_one_right hU hw)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T (D (X I n v) y w)) _).trans ?_
  rw [← map_sub T,hTv,(nh_shape_lift I n hv w).2,(nh_shape_lift I n hu w).2]
  refine (add_le_add ((T.le_of_opNorm_le hT _).trans
    (mul_le_mul_of_nonneg_left ((h₁ w).trans (mul_le_of_le_one_right ha hw)) hM))
    ((norm_sub_le_norm_sub_add_norm_sub _ (D (X I n v) y (S w)) _).trans ?_)).trans
      (le_of_eq (show M*a + ((1+H)*(K*a) + a*(K*H)) = _ by ring))
  rw [← map_sub (D (X I n v) y),norm_sub_rev (D (X I n v) y (S w))]
  exact add_le_add ((h₂ _).trans (mul_le_mul_of_nonneg_left h₄ (by positivity)))
    ((h₁ _).trans (mul_le_mul_of_nonneg_left h₃ ha))

/-- The two scales tend to zero independently of the chosen graphs. -/
theorem nh_shape_modulus_tendsto (M K H C B : ℝ) :
    Tendsto (fun s : ℝ => (M + K + 2*H*K) *
      (H*(B*s)^((1:ℝ)/2) + C*s^((3:ℝ)⁻¹))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0) := tendsto_id
  have h' : Tendsto (fun s : ℝ => B*s) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul B
  have ha := h'.rpow_const_nhds_zero (by positivity : 0 < (1:ℝ)/2)
  simpa only [mul_zero,add_zero] using
    (((ha.const_mul H).add (dt_interp_tendsto C)).const_mul (M + K + 2*H*K)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- The shape error uses the base height at zero and the shifted
target parameter from the actual normal intersection. -/
theorem nh_shape_modulus (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hR : R < 1)
    (hB : 0 < B) (hH : 0 < H) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (u v t : Plane → ℝ) (s p γ : ℝ), 0 < s →
      (∀ z ∈ ball 0 R, ContDiffAt ℝ 2 u z) → (∀ z ∈ ball 0 R, ContDiffAt ℝ 2 v z) →
      nhBound (ball 0 R) (1/2) H (J u) → nhBound (ball 0 R) (1/2) H (J v) →
      nhControl u v t ρ R p γ B s →
      ∀ x ∈ ball 0 r,
        let y := x + t x • graphNormalHorizontal (D u x)
        ∀ (I : Plane →ₗᵢ[ℝ] E3) (n : E3) (T : E3 →L[ℝ] E3) (M : ℝ),
          ‖n‖ = 1 → ‖T‖ ≤ M → (∀ z, T (D (X I n v) y z) = D (N I n v) y z) →
          ∀ w : Plane, ‖w‖ ≤ 1 → ‖T (D (X I n u) x w) - D (N I n u) x w‖ ≤
            (M + K + 2*H*K)*(H*(B*s)^((1:ℝ)/2) + C*s^((3:ℝ)⁻¹)) := by
  obtain ⟨C,hC,hjet⟩ := dt_interp_jet hr hrρ (hρR.trans hR) hB hH
  obtain ⟨K,hK,hshape⟩ := dt_interp_shape H
  refine ⟨C,K,hC,hK,?_⟩
  intro u v t s p γ hs hu hv hju hjv hc x hx y I n T M hn hT hTv w hw
  have hsub : ball (0 : Plane) ρ ⊆ ball 0 R := ball_subset_ball hρR.le
  have hx' := ball_subset_ball hrρ.le hx
  have hu' := hsub hx'
  have hy : y ∈ ball 0 R := (hc.1 x hx').2.1
  have hg (z) (hz : z ∈ ball 0 ρ) := (hc.2.1.1 z hz).2
  have hess {f : Plane → ℝ} (hf : nhBound (ball 0 R) (1/2) H (J f))
      (z) (hz : z ∈ ball 0 ρ) (w) (hw : w ∈ ball 0 ρ) :
      ‖D (D f) z - D (D f) w‖ ≤ H * dist z w ^ ((1:ℝ)/2) := by
    have h := hf.2 z (hsub hz) w (hsub hw)
    rw [Prod.norm_def] at h
    exact (max_le_iff.mp h).2
  have hjas := hjet u v s hs (fun z hz => hu z (hsub hz)) (fun z hz => hv z (hsub hz))
    (fun z hz => hju.1 z (hsub hz)) (fun z hz => hjv.1 z (hsub hz))
    (hess hju) (hess hjv) hg x hx
  have hdist : dist y x ≤ B*s := by
    unfold y
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hc.2.2.2.2.2.1 x hx'
  have hsum := (norm_sub_le_norm_sub_add_norm_sub (J v y) (J v x) (J u x)).trans
    (add_le_add ((hjv.2 y hy x hu').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist (by positivity)) hH.le)) hjas)
  have h₁ := (hshape (J v y) (J u x) (hjv.1 y hy) (hju.1 x hu')).1
  have h₂ := (hshape (J u x) (0,0) (hju.1 x hu') (by
    rw [Prod.norm_mk,norm_zero]
    refine max_le hH.le (ContinuousLinearMap.opNorm_le_bound (0 : Hess) hH.le ?_)
    intro z
    rw [zero_apply,norm_zero]
    positivity)).1
  rw [show graphShape (0 : Dual) (0 : Hess) = 0 from ContinuousLinearMap.comp_zero _,
    sub_zero,Prod.mk_sub_mk,sub_zero,sub_zero] at h₂
  have h₃ := hjv.1 y hy
  have h₄ := hsum
  rw [Prod.norm_def] at h₃ h₄
  exact nh_shape_delta hn (hu x hu') (hv y hy) hw (max_le_iff.mp h₃).1 hT hTv
    (max_le_iff.mp h₄).1 (h₂.trans (mul_le_mul_of_nonneg_left (hju.1 x hu') hK.le))
    (h₁.trans (mul_le_mul_of_nonneg_left hsum hK.le))

/-- The sum of the interpolated shape error and the common third
derivative error is a modulus in the central height. -/
theorem nh_trace_modulus_tendsto {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    {M B : ℝ} (hM : 0 < M) (hB : 0 < B) (K H C : ℝ) :
    Tendsto (fun s : ℝ => nhTraceRemainder M (B*s)
      ((M + K + 2*H*K)*(H*(B*s)^((1:ℝ)/2) + C*s^((3:ℝ)⁻¹)))
      (w (16*M*(B*s)))) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun s : ℝ => 16*M*(B*s)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using (hs.const_mul B).const_mul (16*M)
    filter_upwards [self_mem_nhdsWithin] with s h
    exact mul_pos (by positivity) (mul_pos hB h)
  exact nh_trace_remainder_tendsto (nh_shape_modulus_tendsto M K H C B)
    (hw.comp ht) M B

end RemovableSingularityLean.OneSidedCurvature

/-!
## A common third derivative modulus on chords of graph normals

§2. The interiors of the chords need not consist
of unit normals. Work on the compact half-annulus, then contract the
three arguments of the original derivative by the position scaling.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature
open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "Pair" => E3 × E3
local notation "D₃" => iteratedFDeriv ℝ 3

private theorem nh_compact_osc {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {K : Set V} {A : V → W} (hK : IsCompact K) (hA : ContinuousOn A K) :
    ∃ B : ℝ, 0 < B ∧ ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧
      (∀ p ∈ K, ‖A p‖ ≤ B) ∧ ∀ p ∈ K, ∀ q ∈ K, ∀ s, ‖p-q‖ ≤ s → ‖A p-A q‖ ≤ w s := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hA
  let S := fun s => insert 0 {d : ℝ | ∃ p ∈ K, ∃ q ∈ K, ‖p-q‖ ≤ s ∧ d = ‖A p-A q‖}
  have hz (s) : (0 : ℝ) ∈ S s := mem_insert _ _
  have hb (s) : BddAbove (S s) := by
    refine ⟨max 0 (B+B),?_⟩
    rintro d (rfl|⟨p,hp,q,hq,_,rfl⟩)
    · exact le_max_left ..
    exact (norm_sub_le ..).trans ((add_le_add (hB p hp) (hB q hq)).trans (le_max_right ..))
  have hpos (s) := le_csSup (hb s) (hz s)
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),fun s => sSup (S s),hpos,?_,
    fun _ hp => (hB _ hp).trans (le_max_right ..),
    fun p hp q hq s hs => le_csSup (hb s) (Or.inr ⟨p,hp,q,hq,hs,rfl⟩)⟩
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun s => h.trans_le (hpos s),?_⟩
  intro ε hε
  obtain ⟨a,ha,ha'⟩ := exists_between hε
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hA) a ha
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hd)] with s hs
  refine lt_of_le_of_lt (csSup_le ⟨0,hz s⟩ ?_) ha'
  rintro r (rfl|⟨p,hp,q,hq,hpq,rfl⟩)
  · exact ha.le
  rw [← dist_eq_norm]
  exact (h p hp q hq (by rw [dist_eq_norm]; exact hpq.trans_lt hs)).le

private theorem nh_rescale_error {G : Pair → ℝ} {a : E3} {t : ℝ} {p q : Pair}
    (ht : t ∈ Icc (0:ℝ) 1) (hp : ContDiffAt ℝ 3 G (a+t • p.1,p.2))
    (hq : ContDiffAt ℝ 3 G (a+t • q.1,q.2)) :
    ‖D₃ (chartScale G a t) p - D₃ (chartScale G a t) q‖ ≤
      ‖D₃ G (a+t • p.1,p.2) - D₃ G (a+t • q.1,q.2)‖ := by
  have hc : ‖chartScaleLinear t‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul,chartScaleLinear_apply,Prod.norm_def,Prod.norm_def,norm_smul,
      Real.norm_of_nonneg ht.1]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) ht.2) le_rfl
  rw [iteratedFDeriv_chartScale hp le_rfl,iteratedFDeriv_chartScale hq le_rfl]
  let L := D₃ G (a+t • p.1,p.2) - D₃ G (a+t • q.1,q.2)
  change ‖L.compContinuousLinearMap (fun _ => chartScaleLinear t)‖ ≤ ‖L‖
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by simpa using pow_le_one₀ (n := 3) (norm_nonneg _) hc)

/-- The modulus is chosen before the center, the scale and the two
points of the normal graph. It includes the scale zero limit. -/
theorem nh_trace_chord {G : Pair → ℝ} {C : Set E3} (hC : IsCompact C) (hc : Convex ℝ C)
    (hG : ∀ x ∈ C, ∀ n : E3, n ≠ 0 → ContDiffAt ℝ 3 G (x,n)) :
    ∃ B : ℝ, 0 < B ∧ ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧
      ∀ a : E3, ∀ t ∈ Icc (0:ℝ) 1, ∀ x y n m : E3,
      a+t • x ∈ C → a+t • y ∈ C → ‖n‖ = 1 → ‖m‖ = 1 → 0 ≤ ⟪n,m⟫ →
      ∀ s : ℝ, ‖(y,m)-(x,n)‖ ≤ s → ∀ p ∈ segment ℝ (x,n) (y,m),
        let J := chartScale G a t
        ContDiffAt ℝ 3 J p ∧ ‖D₃ J p‖ ≤ B ∧ ‖D₃ J p - D₃ J (x,n)‖ ≤ w s := by
  let K := C ×ˢ (closedBall (0:E3) 1 ∩ {v : E3 | (1/2:ℝ) ≤ ‖v‖})
  have hK : IsCompact K := hC.prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hf (p) (hp : p ∈ K) : ContDiffAt ℝ 3 G p :=
    hG p.1 hp.1 p.2 (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hp.2.2))
  have hu : ContinuousOn (D₃ G) K := fun p hp =>
    ((hf p hp).continuousAt_iteratedFDeriv (by decide)).continuousWithinAt
  obtain ⟨B,hB,w,hw,ht,hb,hmod⟩ := nh_compact_osc hK hu
  refine ⟨B,hB,w,hw,ht,?_⟩
  intro a t hscale x y n m hx hy hn hm ha s hs p hp J
  let φ := fun z : Pair => (a+t • z.1,z.2)
  have he (z) (hz : z ∈ segment ℝ (x,n) (y,m)) : φ z ∈ K := by
    obtain ⟨u,v,hu,hv,huv,rfl⟩ := hz
    have hg := tube_chord hn hm ha
      (show u • n + v • m ∈ segment ℝ n m from ⟨u,v,hu,hv,huv,rfl⟩)
    refine ⟨?_,mem_closedBall_zero_iff.mpr hg.2,hg.1⟩
    change a + t • (u • x + v • y) ∈ C
    have h := hc hx hy hu hv huv
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,huv,one_smul,
      smul_comm u t,smul_comm v t,← smul_add] at h
    exact h
  have h₀ := he (x,n) (left_mem_segment ℝ _ _)
  have h₁ := he p hp
  have H := hf _ h₁
  refine ⟨contDiffAt_chartScale H,(norm_iteratedFDeriv_chartScale_le hscale H le_rfl).trans
    (hb _ h₁),(nh_rescale_error hscale H (hf _ h₀)).trans (hmod _ h₁ _ h₀ s ?_)⟩
  refine le_trans ?_ ((norm_sub_le_of_mem_segment hp).trans hs)
  change ‖(a+t • p.1-(a+t • x),p.2-n)‖ ≤ ‖(p.1-x,p.2-n)‖
  rw [add_sub_add_left_eq_sub,← smul_sub,Prod.norm_mk,Prod.norm_mk,norm_smul,
    Real.norm_of_nonneg hscale.1]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hscale.2) le_rfl

end RemovableSingularityLean.OneSidedCurvature
