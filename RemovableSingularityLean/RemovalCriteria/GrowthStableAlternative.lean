/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthFromStab
public import RemovableSingularityLean.RemovalCriteria.GrowthStability
public import RemovableSingularityLean.RemovalCriteria.WhiteStableRemoval

/-!
# Reduction of stable removal to strictly positive dyadic growth

§1 and §3 and §6. In every sufficiently small
rescaling, zero upper rate gives the disk on the original manifold
and preserves stability on every admissible open set. The other
case has strictly positive lower rate and upper rate below one.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N}

theorem growth_stable_alternative
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    (hG : elliptic_integrand G) (ho : IsOpen Ω) (hΩ : p ∈ Ω)
    (hs : embedded_surface S) (hp : proper_in S (Ω \ {p}))
    (hstat : stationary G S (Ω \ {p})) (ha : p ∈ closure S)
    (hstable : ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧ stable G S (W \ {p})) :
    let e := chartAt E3 p
    ∃ (r l : ℝ), 0 < r ∧ 0 < l ∧ l ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      let α := fun y : E3 => e p + t • y
      let M := (α ⁻¹' (e '' (S ∩ e.source))) ∩ B
      let F := fun y v => chartScale (chartIntegrand e G) (e p) t (y, v)
      embedded_surface M ∧ proper_in M P₀ ∧ stationary F M P₀ ∧ stable F M P₀ ∧
      (0 : E3) ∈ closure M ∧
      (∀ y ∈ K,
        (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
        (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
        ∀ n : E3, ‖n‖ = 1 →
          (l ≤ F y n ∧ F y n ≤ l⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n l⁻¹ ∧
          ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) ∧
      let a := growthArea M
      IsBoundedUnder (· ≤ ·) atTop (dyadicRate a) ∧
      limsup (dyadicRate a) atTop < 1 ∧
      ((limsup (dyadicRate a) atTop = 0 ∧
        embedded_surface (closure S ∩ Ω) ∧ stationary G (closure S ∩ Ω) Ω ∧
        (∃ (O : Set N) (s : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (n : E3) (u : Plane → ℝ),
          let D := ball (0 : Plane) s
          IsOpen O ∧ p ∈ O ∧ O ⊆ Ω ∩ e.source ∧ 0 < s ∧
          ‖n‖ = 1 ∧ (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
          e '' ((closure S ∩ Ω) ∩ O) = (fun y => e p + i y + u y • n) '' D ∧
          (∀ y ∈ D, ContDiffAt ℝ 2 u y) ∧
          ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
            ∀ y ∈ D, ∀ z ∈ D,
              ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ) ∧
        ∀ V : Set N, IsOpen V → V ⊆ Ω → stable G S (V \ {p}) →
          stable G (closure S ∩ Ω) V) ∨
        (0 < liminf (dyadicRate a) atTop ∧
          liminf (dyadicRate a) atTop ≤ limsup (dyadicRate a) atTop)) := by
  intro e
  obtain ⟨r,l,hr,hl,hl',h⟩ :=
    white_stable_removal hdir hext hsch hG ho hΩ hs hp hstat ha hstable
  refine ⟨r,l,hr,hl,hl',?_⟩
  intro t ht ht' α M F
  obtain ⟨hM,hpM,hstatM,hstM,hcl,hF,hrem⟩ := h t ht ht'
  refine ⟨hM,hpM,hstatM,hstM,hcl,hF,?_⟩
  intro a
  have hf (y) (hy : y ∈ K) := (hF y hy).1
  have hh (y) (hy : y ∈ K) := (hF y hy).2.1
  have hb (y) (hy : y ∈ K) n hn := ((hF y hy).2.2 n hn).1.1
  have hell (y) (hy : y ∈ K) n hn := ((hF y hy).2.2 n hn).2.2
  obtain ⟨C,hC,hstab⟩ := growth_stability hl hf hh hb hell hM hpM hstatM hstM
  obtain ⟨s₀,hs₀,_,hgap⟩ := growth_from_stab hC
  obtain ⟨hub,horder,hα,hcases⟩ := hgap hl hf hh hb hell hM hpM hstatM
    (isOpen_ball.sdiff isClosed_singleton) zero_lt_one (Subset.refl P₀) hstab
  refine ⟨hub,hα,?_⟩
  rcases hcases with ⟨hz,ρ,hρ,hi⟩ | hpos
  · exact Or.inl ⟨hz,hrem ρ hρ hi⟩
  · exact Or.inr ⟨hs₀.trans hpos,horder⟩

end RemovableSingularityLean.RemovalCriteria
