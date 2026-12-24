/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleGlobal
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.LocalGeometry.SVArea
import Mathlib.Tactic.Choose

/-!
# The fields used on all radial intervals

§7. A radial segment with active terminal weight can
leave the counting domain. Extend the field by one cutoff that is
identically one on a neighborhood of the test support. This operation
commutes with the actual tensor and its area normalization.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal Manifold


local notation "μ" => surfaceMeasure E3

variable {S U K V : Set E3} {w ζ : E3 → ℝ}

local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem band_curl_scale_extension (hp : proper_in S V) (ho : IsOpen V) (hk : IsCompact K)
    (hku : K ⊆ U) (hu : U ⊆ S) (hopen : ∀ x ∈ U, U ∈ 𝓝[S] x)
    (hs : S ⊆ closedBall (0:E3) 1) (hS : MeasurableSet S) (hm : μ S < ⊤)
    (J : E3 → E3 → ℝ) (Y : E3 → E3) :
    let Z := fun y => svAreaFactor • fluxIntrinsicTensor J S y (Y y)
    ContinuousOn Y U → ContinuousOn Z U →
    (∀ c ∈ U, ∀ B : E3 → E3, B = Y ∨ B = Z → ∀ v : E3,
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        ∃ (ψ : ℕ → E3 → ℝ) (G : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
          TendstoUniformlyOn ψ (fun z => ⟪B z,v⟫) atTop (U ∩ O) ∧
          MemLp G 2 ((μ).restrict (U ∩ O)) ∧
          Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict (U ∩ O))) atTop (𝓝 0)) →
    ∃ ζ : E3 → ℝ, ContDiff ℝ 1 ζ ∧ (∀ x ∈ K, ζ =ᶠ[𝓝 x] fun _ => 1) ∧
      IsCompact (S ∩ tsupport ζ) ∧ S ∩ tsupport ζ ⊆ U ∧
      let Y' := fun y => ζ y • Y y
      let Z' := fun y => svAreaFactor • fluxIntrinsicTensor J S y (Y' y)
      (∀ y, Z' y = ζ y • Z y) ∧ ∀ B : E3 → E3, B = Y' ∨ B = Z' →
      ∃ L : Fin 3 → E3 → E3, ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
        Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
        (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (B y i))) ∧
        Tendsto (fun n => eLpNorm (ψ n - fun y => B y i) 2 ((μ).restrict S)) atTop (𝓝 0) := by
  intro Z hY hZ ha
  obtain ⟨ζ,O,hζ,hO,hχ,hk',ht,hsub⟩ := band_curl_scale_cutoff hp ho hk hku hu hopen
  refine ⟨ζ,hζ,hχ,hk',fun _ h => hsub ⟨h.1,ht h.2⟩,?_⟩
  intro Y' Z'
  have he (y) : Z' y = ζ y • Z y := by
    simp only [Z',Z,Y',fluxIntrinsicTensor,fluxTensor,map_smul]
    exact smul_comm _ _ _
  refine ⟨he,?_⟩
  intro B hB
  obtain ⟨A,hA,hAB⟩ : ∃ A : E3 → E3, (A = Y ∨ A = Z) ∧ ∀ y, B y = ζ y • A y := by
    rcases hB with h | h
    · exact ⟨Y,Or.inl rfl,fun _ => congrFun h _⟩
    exact ⟨Z,Or.inr rfl,fun y => (congrFun h y).trans (he y)⟩
  have hc : ContinuousOn A U := by
    rcases hA with rfl | rfl
    · exact hY
    exact hZ
  have h (i : Fin 3) := band_curl_scale_global hs hS hm hζ hk' hO ht hsub
    (w := fun z => ⟪A z,e i⟫) (hc.inner (𝕜 := ℝ) continuousOn_const)
    (fun x hx => ha x hx A hA (e i))
  refine ⟨fun i => (h i).choose,?_⟩
  intro i
  obtain ⟨ψ,hψ,hψ',hl,hd,hv,hv₂⟩ := (h i).choose_spec
  have hv' (y) : ⟪A y,e i⟫ * ζ y = B y i := by
    rw [real_inner_comm,← (e).repr_apply_apply,EuclideanSpace.basisFun_repr,hAB,mul_comm]
    rfl
  refine ⟨ψ,hψ,hψ',hl,hd,fun y hy => (hv' y) ▸ hv y hy,?_⟩
  rwa [show (fun y => B y i) = (fun y => ⟪A y,e i⟫) * ζ from (funext hv').symm]

end RemovableSingularityLean.Weights
