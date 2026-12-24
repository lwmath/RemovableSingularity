/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarPatch
public import RemovableSingularityLean.IntrinsicFlux.FluxWedgePull
public import RemovableSingularityLean.IntrinsicFlux.FluxFormJump
import Mathlib.Tactic.Ring

/-!
# Weak identity on the polar branch with positive density

§5. The sign of the angular column is constant
on the disk. Divide out that sign so that the left side has the
positive area density. On the right the sign occurs only in the
term containing the angular derivative of the test.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

local notation "Q" => ℝ × ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

open MeasureTheory

theorem flux_polar_pullback {A : Q → E3 × E3} {G : E3 → Q} {g : E3 → ℝ}
    {B : Data → Cov} {q : Q} {S : Set E3} {I : Set ℝ} {j : Q → ℝ}
    (hs : embedded_surface S) (hA : MassFlowOn S A I) (ho : IsOpen I) (ht : q.1 ∈ I)
    (hG : ContDiffAt ℝ 1 G (A q).1) (hi : ∀ᶠ p in 𝓝 q, G (A p).1 = p)
    (hg : defines_surface_at 2 g S (A q).1) (hB : ContDiff ℝ ∞ B)
    (hj : ∀ p : Q, p.1 ∈ I →
      let L := D (fun y => (A y).1) p
      0 < j p ∧ ⟪L (1,0),L (0,1)⟫ = 0 ∧ ⟪L (0,1),L (0,1)⟫ = j p ^ 2) :
    let X := fluxPolarParam A q
    let N := gapLocalNormal g
    let E := fluxPolarFrame A G g
    let α := fun u => fluxOneForm B g (X u) (E 0 (X u))
    let J := fun u => j (fluxPolarShift q u)
    ∃ ε R : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < R ∧
      (∀ u ∈ ball (0 : Plane) R, (fluxPolarShift q u).1 ∈ I ∧
        G (X u) = fluxPolarShift q u ∧ defines_surface_at 2 g S (X u) ∧
        D X u (b 0) = E 0 (X u) ∧ D X u (b 1) = (ε * J u) • E 1 (X u)) ∧
      ∀ {r : ℝ} {ψ : Plane → ℝ}, 0 < r → r < R →
        ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball (0 : Plane) r →
        (∫ u in ball (0 : Plane) r, ψ u * (J u * fluxWedge B N E (X u))) =
          -(∫ u in ball (0 : Plane) r, D ψ u (b 0) * J u * α u (E 1 (X u)) -
            ε * D ψ u (b 1) * α u (E 0 (X u))) := by
  intro X N E α J
  obtain ⟨ε,R,hε,hR,h⟩ := flux_polar_patch hs hA ho ht hG hi hg hB hj
  refine ⟨ε,R,hε,hR,?_,?_⟩
  · intro u hu
    obtain ⟨h₁,h₂,h₃,_,_,_,ha,hb⟩ := h u hu
    exact ⟨h₁,h₂,h₃,ha,hb⟩
  intro r ψ hr hrR hψ hc ht'
  have hw := flux_wedge_pull (X := X) (J := fun u => ε * J u) (B := B) (N := N) (E := E)
    hr hrR (fun u hu => (h u hu).2.2.2) hψ hc ht'
  have hne : ε ≠ 0 := by rcases hε with rfl|rfl <;> simp
  apply mul_left_cancel₀ hne
  rw [← integral_const_mul,mul_neg,← integral_const_mul]
  refine Eq.trans ?_ (hw.trans ?_)
  · refine setIntegral_congr_fun measurableSet_ball fun u _ => ?_
    ring
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun u _ => ?_
  change D ψ u (b 0) * (ε * J u) * α u (E 1 (X u)) - D ψ u (b 1) * α u (E 0 (X u)) = _
  rcases hε with rfl|rfl <;> ring


end RemovableSingularityLean.IntrinsicFlux
