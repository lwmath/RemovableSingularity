/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
public import RemovableSingularityLean.IntrinsicFlux.FluxGeometric
public import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
import RemovableSingularityLean.IntrinsicFlux.FluxCeiling
import Mathlib.Tactic.Linarith

/-!
# Jacobi defect estimate on an actual shifted fan

§5. Fix the ceiling before the surface and the fan.
The same pair that computes the polar metric works for every segment
inside the comparison window, including its terminal endpoint.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

open scoped NNReal
local notation "B" => Metric.ball (0 : E3) 1

theorem flux_ray {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ {S U : Set E3} {p a b : E3} {d δ : ℝ} {A : Q → E3 × E3},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      ‖p‖ < 1 / 4 → 0 < δ → 0 < d → d ≤ 1 / 8 → H * (2*d)^2 ≤ 1 / 8 →
      MassFlowOn S A (Ioo (-δ) (2*d)) →
      (∀ θ, A (0,θ) = (p,rayDirection a b θ)) →
      ‖a‖ = 1 → ‖b‖ = 1 → ⟪a,b⟫ = 0 →
      ∃ j₀ m₀ : Q → ℝ, ∀ θ : ℝ,
        let γ := fun t => (A (t,θ)).1
        let K := fun t => massGauss S (γ t)
        let j := fun t => j₀ (t,θ)
        let m := fun t => m₀ (t,θ)
        j 0 = 0 ∧ m 0 = 1 ∧ ContinuousOn K (Ico 0 (2*d)) ∧
        (∀ t ∈ Ico 0 (2*d), K t ≤ H) ∧
        (∀ t ∈ Ico 0 (2*d),
          let L := fderiv ℝ (fun y => (A y).1) (t,θ)
          ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
          ⟪L (0,1), L (0,1)⟫ = j t ^ 2 ∧
          HasDerivAt j (m t) t ∧ HasDerivAt m (-K t * j t) t ∧
          t/2 ≤ j t ∧ 0 < m t) ∧
        ∀ {l T : ℝ} {f : ℝ → ℝ} {L : ℝ≥0}, 0 < l → l ≤ T → T < 2*d →
          (∀ t ∈ Icc l T, l + t ≤ 5 / 4 * cappedRadius S d (γ t)) →
          LipschitzOnWith L f (Icc l T) →
          let u := fluxDefect j m l
          (∫ t in l..T, j t * (f t ^ 2 * (|u t| / (l+t) + u t ^ 2))) ≤
            64 * (f l ^ 2 * (j l / l)) +
            ∫ t in l..T, j t * (256 * (deriv f t)^2 + (16 * |K t| + 136 * H) * (f t)^2) := by
  obtain ⟨H,hH,hceil⟩ := flux_ceiling hl hb hh hf hell
  refine ⟨H,hH,?_⟩
  intro S U p a b d δ A hs hp ho hstat hpos hδ hd hd' hsmall hA h0 ha hb hab
  have hc := hceil hs hstat hpos hδ hd' hA (fun θ => congrArg Prod.fst (h0 θ))
  obtain ⟨j₀,m₀,he⟩ := hA.jacobi hδ (by positivity) hs hp ho h0 ha hb hab
  refine ⟨j₀,m₀,?_⟩
  intro θ γ K j m
  obtain ⟨hj,hm,hKc,hjac⟩ := he θ
  have hj' (t) (h : t ∈ Ico 0 (2*d)) : HasDerivAt j (m t) t := (hjac t h).1
  have hm' (t) (h : t ∈ Ico 0 (2*d)) : HasDerivAt m (-K t * j t) t := (hjac t h).2.1
  have hK (t) (h : t ∈ Ico 0 (2*d)) : K t ≤ H := hc t h θ
  refine ⟨hj,hm,hKc,hK,?_,?_⟩
  · intro t h
    obtain ⟨h₁,h₂,h₃⟩ := (hjac t h).2.2
    have hi : Icc (0 : ℝ) t ⊆ Ico 0 (2*d) := fun _ hu => ⟨hu.1,hu.2.trans_lt h.2⟩
    have hT := right_mem_Icc.mpr h.1
    have hs' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2.le 2) hH).trans hsmall
    refine ⟨h₁,h₂,h₃,hj' t h,hm' t h,?_,?_⟩
    · exact mass_jacobi_lower hj hm (fun r hr => hj' r (hi hr)) (fun r hr => hm' r (hi hr))
        hH (fun r hr => hK r (hi hr)) hs' t hT
    exact polar_jacobi_deriv_pos hj hm (fun r hr => hj' r (hi hr)) (fun r hr => hm' r (hi hr))
      hH (fun r hr => hK r (hi hr)) hT (by linarith only [hs'])
  intro l T f L hl hlt ht hcomp hf
  refine flux_geometric_absorb (V := fun t => (A (t,θ)).2) hs ?_ hl hlt hcomp hf
    K (fun _ => rfl) ht hH hsmall hj hm hK hKc hj' hm'
  exact fun t h => (hA t ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt ht⟩ θ).1

end RemovableSingularityLean.IntrinsicFlux
