/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFoot
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiating two heights over the same base

§6. Take a normal to the base as the vertical axis.
Differentiate the actual hit in the target graph using its projection.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Metric Set OneSidedCurvature
open scoped Topology RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem band_same_base_deriv {S : Set E3} {p n : E3 → E3} {x : E3} {a : ℝ}
    {j : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ} {h : E3 → ℝ}
    (ha : 0 < a) (hj : ∀ w, ⟪n x,w⟫ = 0 ↔ ∃ z, j z = w)
    (hv : tubeWallUnit S x (n x) a j v) (hp : DifferentiableAt ℝ p x)
    (hpx : p x = x) (ht : ∀ w, ⟪n x,D p x w⟫ = 0)
    (hn : DifferentiableAt ℝ n x) (hu : ∀ᶠ z in 𝓝 x, ‖n z‖ = 1)
    (hh : DifferentiableAt ℝ h x) (h0 : h x = a * v 0)
    (hm : ∀ᶠ z in 𝓝 x, p z + h z • n z ∈ S) (w : E3) :
    D h x w = D v 0 (j.toContinuousLinearMap.adjoint (D p x w + h x • D n x w)) := by
  let P := j.toContinuousLinearMap.adjoint
  have he : ‖n x‖ = 1 := hu.self_of_nhds
  have hP (z) : P (j z) = z := DFunLike.congr_fun j.adjoint_comp_self z
  have hPn : P (n x) = 0 := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_zero_left,ContinuousLinearMap.adjoint_inner_left]
    exact (hj _).mpr ⟨z,rfl⟩
  have hort : ⟪n x,D n x w⟫ = 0 := by
    have H := hn.hasFDerivAt.inner ℝ hn.hasFDerivAt
    have H' : (fun z => ⟪n z,n z⟫) =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
      hu.mono fun z hz => by simp only [real_inner_self_eq_norm_sq,hz,one_pow]
    have hb := DFunLike.congr_fun (H.unique
      ((hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq H')) w
    change ⟪n x,D n x w⟫ + ⟪D n x w,n x⟫ = 0 at hb
    rw [real_inner_comm (n x)] at hb
    linarith
  let g := fun z => p z + h z • n z
  let f := fun y => x + a • (j y + v y • n x)
  let q := fun z => a⁻¹ • P (g z - x)
  have hg := hp.hasFDerivAt.add (hh.hasFDerivAt.smul hn.hasFDerivAt)
  have hq := (P.hasFDerivAt.comp x (hg.sub_const x)).const_smul a⁻¹
  have hq0 : q x = 0 := by simp [q,g,hpx,hPn]
  have hz : (0:Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have heq : f 0 = g x := by simp [f,g,hpx,h0,smul_smul]
  have htend : Tendsto g (𝓝 x) (𝓝[S] (g x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt.tendsto,hm⟩
  have him : f '' ball 0 1 ∈ 𝓝[S] (g x) := heq ▸
    (show f '' ball 0 1 ∈ 𝓝[S] (f 0) from (hv.2.2 0 hz).2)
  have hi : (fun z => ⟪n x,g z - x⟫) =ᶠ[𝓝 x] fun z => a * v (q z) := by
    filter_upwards [htend him] with z hZ
    obtain ⟨y,_,hy⟩ := hZ
    have hqy : q z = y := by
      unfold q
      rw [← hy]
      simp only [f,add_sub_cancel_left,map_smul,map_add,hP,hPn,smul_zero,add_zero,
        inv_smul_smul₀ ha.ne']
    rw [hqy,← hy]
    simp only [f,add_sub_cancel_left,real_inner_smul_right,inner_add_right,
      (hj _).mpr ⟨y,rfl⟩,real_inner_self_eq_norm_sq,he,one_pow,mul_one,zero_add]
  have hV : HasFDerivAt v (D v 0) (q x) := by
    rw [hq0]
    exact ((hv.1 0 hz).differentiableAt (by decide)).hasFDerivAt
  have hD := ((innerSL ℝ (n x)).hasFDerivAt.comp x (hg.sub_const x)).unique
    (((hV.comp x hq).const_smul a).congr_of_eventuallyEq hi)
  have A := DFunLike.congr_fun hD w
  let W := D p x w + (h x • D n x w + D h x w • n x)
  change ⟪n x,W⟫ = a * D v 0 (a⁻¹ • P W) at A
  simp only [W,inner_add_right,real_inner_smul_right,ht,hort,real_inner_self_eq_norm_sq,
    he,one_pow,mul_one,mul_zero,zero_add,map_smul,map_add,hPn,smul_zero,add_zero,
    smul_eq_mul,mul_inv_cancel_left₀ ha.ne'] at A
  simpa only [map_add,map_smul,smul_eq_mul] using A

/-- The factor (v-u)/v controls the small logarithmic distance. -/
private theorem band_log_quotient {a u v A B L : ℝ} (ha : 0 < a) (hu : 0 < u)
    (huv : u < v) (hL : 0 ≤ L) (hA : |A| ≤ 2*L*u) (hB : |B-A| ≤ 3*L*(v-u)) :
    |(a*v)⁻¹*B - (a*u)⁻¹*A| ≤ 5*L/a * min 1 |Real.log (u/v)| := by
  have hv := hu.trans huv
  have hratio : (v-u)/v ≤ min 1 |Real.log (u/v)| := by
    refine le_min ((div_le_iff₀ hv).mpr (by linarith)) ?_
    have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [sub_div,div_self hv.ne']
    linarith only [h,neg_le_abs (Real.log (u/v))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 5*L/a))
  rw [show (a*v)⁻¹*B - (a*u)⁻¹*A = (B-A)/(a*v) - (v-u)*A/(a*u*v) by field_simp;ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_mul (v-u) A,abs_of_pos (sub_pos.mpr huv),abs_of_pos (mul_pos ha hv),
    abs_of_pos (mul_pos (mul_pos ha hu) hv)]
  refine (add_le_add (div_le_div_of_nonneg_right hB (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr huv.le))
      (by positivity))).trans_eq ?_
  field_simp
  ring

theorem band_same_base_log {S : Set E3} {p n : E3 → E3} {x : E3} {a C : ℝ}
    {j : Plane →ₗᵢ[ℝ] E3} {u v : Plane → ℝ} {g h : E3 → ℝ}
    (ha : 0 < a) (hj : ∀ w, ⟪n x,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu : tubeWallUnit S x (n x) a j u) (hv : tubeWallUnit S x (n x) a j v)
    (hp : DifferentiableAt ℝ p x) (hpx : p x = x) (ht : ∀ w, ⟪n x,D p x w⟫ = 0)
    (hn : DifferentiableAt ℝ n x) (hunit : ∀ᶠ z in 𝓝 x, ‖n z‖ = 1)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x = a * u 0)
    (hg' : ∀ᶠ z in 𝓝 x, p z + g z • n z ∈ S)
    (hh : DifferentiableAt ℝ h x) (hh0 : h x = a * v 0)
    (hh' : ∀ᶠ z in 𝓝 x, p z + h z • n z ∈ S)
    (hdp : ‖D p x‖ ≤ 1) (hdn : a * ‖D n x‖ ≤ 1)
    (hu0 : 0 < u 0) (ho : u 0 < v 0) (hv0 : v 0 ≤ 1)
    (hC : 0 ≤ C) (h₁ : ‖D u 0‖ ≤ C * u 0)
    (h₂ : ‖D v 0 - D u 0‖ ≤ C * (v 0-u 0)) :
    ‖D (fun z => Real.log (h z)) x - D (fun z => Real.log (g z)) x‖ ≤
      5*C/a * min 1 |Real.log (g x / h x)| := by
  have hpos := hu0.trans ho
  have h₃ : 0 < g x := hg0.symm ▸ mul_pos ha hu0
  have h₄ : 0 < h x := hh0.symm ▸ mul_pos ha hpos
  have hratio : g x / h x = u 0 / v 0 := by rw [hg0,hh0];field_simp
  rw [hratio,(hh.hasFDerivAt.log h₄.ne').fderiv,(hg.hasFDerivAt.log h₃.ne').fderiv,hh0,hg0]
  have hmin : 0 ≤ min 1 |Real.log (u 0 / v 0)| := le_min zero_le_one (abs_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let P := j.toContinuousLinearMap.adjoint
  have hP (z : E3) : ‖P z‖ ≤ ‖z‖ := by
    refine (P.le_of_opNorm_le ?_ z).trans (one_mul _).le
    unfold P
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact j.norm_toContinuousLinearMap_le
  let G := fun r : ℝ => P (D p x w + (a*r) • D n x w)
  have he (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : ‖G r‖ ≤ 2*‖w‖ := by
    refine (hP _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg ha.le hr)]
    have hd := (D p x).le_of_opNorm_le hdp w
    have H := mul_le_mul_of_nonneg_right hdn (norm_nonneg w)
    have H' := mul_le_mul_of_nonneg_left ((D n x).le_opNorm w) ha.le
    have H'' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le hr') (norm_nonneg (D n x w))
    linarith only [hd,H,H',H'']
  have hu' := band_same_base_deriv ha hj hu hp hpx ht hn hunit hg hg0 hg' w
  have hv' := band_same_base_deriv ha hj hv hp hpx ht hn hunit hh hh0 hh' w
  rw [hg0] at hu'
  rw [hh0] at hv'
  rw [sub_apply,smul_apply,smul_apply,Real.norm_eq_abs]
  change |(a*v 0)⁻¹ * D h x w - (a*u 0)⁻¹ * D g x w| ≤ _
  rw [hu',hv',show 5*C/a * min 1 |Real.log (u 0 / v 0)| * ‖w‖ =
    5*(C*‖w‖)/a * min 1 |Real.log (u 0 / v 0)| by ring]
  apply band_log_quotient ha hu0 ho (by positivity)
  · exact ((D u 0).le_of_opNorm_le h₁ _).trans
      ((mul_le_mul_of_nonneg_left (he _ hu0.le (ho.le.trans hv0)) (by positivity)).trans_eq (by ring))
  have hsub : ‖G (v 0) - G (u 0)‖ ≤ (v 0-u 0)*‖w‖ := by
    unfold G
    rw [← map_sub,add_sub_add_left_eq_sub,← sub_smul,← mul_sub]
    refine (hP _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ho.le))]
    have h := mul_le_mul_of_nonneg_right hdn (norm_nonneg w)
    have H := mul_le_mul_of_nonneg_left ((D n x).le_opNorm w) ha.le
    rw [mul_comm a,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h,H]) (sub_nonneg.mpr ho.le)
  change |D v 0 (G (v 0)) - D u 0 (G (u 0))| ≤ _
  have H := ((D v 0 - D u 0).le_of_opNorm_le h₂ (G (v 0))).trans
    (mul_le_mul_of_nonneg_left (he _ hpos.le hv0) (mul_nonneg hC (sub_nonneg.mpr ho.le)))
  have H' := ((D u 0).le_of_opNorm_le h₁ _).trans
    (mul_le_mul_of_nonneg_left hsub (mul_nonneg hC hu0.le))
  rw [sub_apply,Real.norm_eq_abs] at H
  rw [map_sub,Real.norm_eq_abs] at H'
  have H'' := mul_le_mul_of_nonneg_right (ho.le.trans hv0)
    (mul_nonneg (mul_nonneg hC (sub_nonneg.mpr ho.le)) (norm_nonneg w))
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp H).1,(abs_le.mp H).2,(abs_le.mp H').1,
    (abs_le.mp H').2,H'']

end RemovableSingularityLean.Weights
