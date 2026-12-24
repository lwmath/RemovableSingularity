/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlMeeting
public import RemovableSingularityLean.Weights.BandCurlWedge
public import RemovableSingularityLean.Weights.BandHeightSurface
public import RemovableSingularityLean.OneSidedCurvature.TubeCrossIdentity
import RemovableSingularityLean.LocalGeometry.TangentInverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Oriented chart formula for one weighted height

§7. The chosen unit normal is local. Its sign relative to
the chart multiplies both the test and the weak derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry Filter Topology
open InnerProductSpace Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {S : Set E3} {X : Plane → E3} {x : Plane} {h w : E3 → ℝ} {ν : E3}
  {σ : ℝ} {n : E3 → E3}

@[expose] noncomputable def bandCurlDensity (S : Set E3) (n : E3 → E3)
    (h w : E3 → ℝ) (z : E3) : ℝ :=
  let ν := gapBaseNormal S z z
  bandCurlPair (n z) (bandTangent ν (fun x => Real.log (h x)) z) (bandTangent ν w z)

/-- The test density adds the flux against the gradient of the test.
With this sign the scalar density represents minus div(n × V). -/
@[expose] noncomputable def bandCurlFlux (n V : E3 → E3) (z : E3) : E3 :=
  -tubeCross (n z) (V z)

theorem band_curl_height (S : Set E3) {z : E3} (hh : DifferentiableAt ℝ h z)
    (hp : 0 < h z) (w : E3 → ℝ) :
    bandHeightField S h w z =
      w z • bandTangent (gapBaseNormal S z z) (fun x => Real.log (h x)) z := by
  rw [bandHeightField,bandTangent,bandTangent,(hh.hasFDerivAt.log hp.ne').fderiv,
    map_smul,map_smul,smul_smul,div_eq_mul_inv]

private theorem band_curl_triple (n v w : E3) :
    bandCurlPair n w v = ⟪n,tubeCross v w⟫ := by
  rw [band_curl_pair,inner_neg_left,real_inner_comm (tubeCross v w)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,tubeCross]
  rw [triple_product_permutation,← cross_anticomm (WithLp.ofLp v) (WithLp.ofLp w),
    dotProduct_neg,neg_neg]

theorem band_curl_area {f g : Plane → ℝ} {u v : E3}
    (ho : tubeCross (D X x (b 0)) (D X x (b 1)) = (σ * joArea X x) • ν)
    (hu : ∀ i, D f x (b i) = ⟪u,D X x (b i)⟫)
    (hv : ∀ i, D g x (b i) = ⟪v,D X x (b i)⟫) :
    σ * joArea X x * bandCurlPair ν v u = bandCurlWedge f g x := by
  have H := tube_cross_pair u v (D X x (b 0)) (D X x (b 1))
  rw [ho,real_inner_smul_left] at H
  rw [band_curl_triple,H,bandCurlWedge,hu,hu,hv,hv]

theorem band_curl_tangent (hs : embedded_surface S) (hc : DifferentiableAt ℝ X x)
    (hm : ∀ᶠ z in 𝓝 x, X z ∈ S) (hh : DifferentiableAt ℝ h (X x)) (i : Fin 2) :
    D (h ∘ X) x (b i) = ⟪bandTangent (gapBaseNormal S (X x) (X x)) h (X x),D X x (b i)⟫ := by
  obtain ⟨f,hf,hn⟩ := exists_tangent_equation hs hm.self_of_nhds
  have ht := tangent_normal_deriv_zero hf hc hm (b i)
  rw [fderiv_comp x hh hc,ContinuousLinearMap.comp_apply,bandTangent,tube_proj_inner,
    toDual_symm_apply,hn]
  change _ = D h (X x) (D X x (b i) - ⟪_,D X x (b i)⟫ • _)
  rw [ht,zero_smul,sub_zero]

end RemovableSingularityLean.Weights
