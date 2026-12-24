/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlProduct
public import RemovableSingularityLean.Weights.BandCurlOrientation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Rotating the tensor field in a normal chart

§7. The rotation is extended by a cutoff in a single chart.
Its curl gives the divergence of the original tangent field with
the sign required by the scaled weak equation.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature MeasureTheory Topology
open InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {N Y : E3 → E3} {L : Fin 3 → E3 → E3}

theorem band_moment_rotate
    (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hc : ContDiff ℝ 1 N) (hk : IsCompact (S ∩ tsupport N))
    (hL : ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (Y y i))) ∧
      Tendsto (fun n => eLpNorm (ψ n - fun y => Y y i) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let A := fun (i j : Fin 3) x => ⟪e i,bandCurlFlux N (fun _ => e j) x⟫
    let W := bandCurlFlux N Y
    let G := fun i x => ∑ j : Fin 3,
      (Y x j • gradient (A i j) x + A i j x • L j x)
    ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (G i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - G i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (W y i))) ∧
      Tendsto (fun n => eLpNorm (ψ n - fun y => W y i) 2 ((μ).restrict S)) atTop (𝓝 0) := by
  intro A W G i
  have ha (j) : ContDiff ℝ 1 (A i j) :=
    (toDual ℝ E3 (e i)).contDiff.comp
      (((tubeCrossL.contDiff.comp hc).clm_apply (contDiff_const (c := e j))).neg)
  have hk' (j) : IsCompact (S ∩ tsupport (A i j)) := by
    have ht : tsupport (A i j) ⊆ tsupport N := by
      refine closure_mono fun x hx => ?_
      intro hz
      apply hx
      simp [A,bandCurlFlux,hz,← tubeCrossL_apply]
    rw [← inter_eq_self_of_subset_right ht,← inter_assoc]
    exact hk.inter_right (isClosed_tsupport _)
  have hw : (fun y => W y i) = ∑ j, A i j * (fun y => Y y j) := by
    funext y
    have hy : ∑ j : Fin 3, Y y j • e j = Y y := by
      simpa only [EuclideanSpace.basisFun_repr] using (e).sum_repr (Y y)
    rw [← EuclideanSpace.basisFun_repr, (e).repr_apply_apply]
    change ⟪e i,(-tubeCrossL (N y)) (Y y)⟫ = _
    conv_lhs => rw [← hy,map_sum,inner_sum]
    simp only [Finset.sum_apply,Pi.mul_apply,A,bandCurlFlux,← tubeCrossL_apply,
      map_smul,real_inner_smul_right,neg_apply,mul_comm]
  choose ψ hψ _ hl hd hp hv using hL
  have ht (j) := band_curl_product hs' hm (ha j) (hk' j) (hψ j) (hl j) (hd j) (hp j) (hv j)
  let u := fun j n => A i j * ψ j n
  let v := fun n x => ∑ j, u j n x
  let Z := fun j x => Y x j • gradient (A i j) x + A i j x • L j x
  have hc' (j n) : ContDiff ℝ 1 (u j n) := (ht j).1 n
  have he (n) : gradient (v n) = ∑ j, gradient (u j n) := by
    funext x
    have hu : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (u j n) x :=
      fun j _ => (hc' j n).differentiable one_ne_zero x
    simp only [v,gradient,Finset.sum_apply,fderiv_fun_sum hu,map_sum]
  refine ⟨v,fun n => ContDiff.sum (f := fun j => u j n) (fun j _ => hc' j n),
    ?_,memLp_finsetSum _ (fun j _ => (ht j).2.2.2.1),?_,?_,?_⟩
  · intro n
    rw [he]
    exact memLp_finsetSum' _ (fun j _ => (ht j).2.2.1 n)
  · have H := tendsto_finsetSum Finset.univ (fun j _ => (ht j).2.2.2.2.1)
    simp only [Finset.sum_const_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) ?_
    intro n
    have hG : G i = ∑ j, Z j := by ext x; simp [G,Z,Finset.sum_apply]
    dsimp only
    rw [he,hG,← Finset.sum_sub_distrib]
    exact eLpNorm_sum_le (by norm_num)
  · intro y hy
    rw [show W y i = _ from congrFun hw y,Finset.sum_apply]
    exact tendsto_finsetSum _ (fun j _ => (ht j).2.2.2.2.2.1 y hy)
  · have H := tendsto_finsetSum Finset.univ (fun j _ => (ht j).2.2.2.2.2.2)
    simp only [Finset.sum_const_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) ?_
    intro n
    have hv' : v n = ∑ j, u j n := by funext x; rw [Finset.sum_apply]
    dsimp only
    rw [hv',hw,← Finset.sum_sub_distrib]
    exact eLpNorm_sum_le (by norm_num)

end RemovableSingularityLean.Weights
