/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogDensity
import RemovableSingularityLean.OneSidedCurvature.TubeLogShape
import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import RemovableSingularityLean.OneSidedCurvature.TubeTiltLip

/-!
# Logarithmic test density on an oriented window

§4. Match a defining equation with the given normal
near a single point. Only the product rule for the outer test is
needed almost everywhere.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_at {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ {ξ : ℝ}, 0 < ξ →
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U W : Set E3} {N : E3 → E3} {e x : E3} {w : E3 → ℝ} {η τ : ℝ},
      let h := graphHeight e w
      let N₀ := leafNormal h
      let d := tubeDefect S N₀ (tubeReference e w) x
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      S ⊆ U → x ∈ S ∩ W → x + (-h x) • e ∈ U → η ∈ Ioo (0 : ℝ) 1 →
      0 ≤ h x → 0 < τ → h x + τ ≤ 1 →
      IsOpen W → ContinuousOn N (S ∩ W) → (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      ∀ (E : E3 → Fin 2 → E3) (ψ : E3 → ℝ),
        let M := S ∩ W
        let P := joP F (x,N x)
        let s := tubeLogSquare F e w N τ
        let a := (2 * s x)⁻¹ • gapBaseGradient S s x
        let m := fun i y => tubeLogComponent F e (b₃ i) w N y / s y
        let f := tubeTilt S e w x
        let R := fun i => tubeAffFields F e (b₃ i) w x (N x) (svShape M N x)
        let V := (svJet M N ψ x).2
        let J := fun i => tubeAffTest F e (b₃ i) w M N E x (svJet M N (ψ * m i) x)
        Orthonormal ℝ (E x) → 0 ≤ ψ x →
        (∀ i, ‖(R i).1‖ ≤ C₀ * (f + |h x|) ∧ |(R i).2| ≤ C₀ * (d + f + |h x|)) →
        (∀ i, (svJet M N (ψ * m i) x).2 = ψ x • (svJet M N (m i) x).2 + m i x • V) →
        η * P a V - B₁ * η * ‖V‖ - ψ x * (ξ * η ^ 2 * ‖a‖ ^ 2 + C * (1 + d ^ 2)) ≤
          η * ∑ i, J i := by
  obtain ⟨B₁,hB,h⟩ := tube_log_density hl hL hJ₀ hC₀
  refine ⟨B₁,hB,?_⟩
  intro ξ hξ
  obtain ⟨C,hC,hden⟩ := h hξ
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hell hchord
    S U W N e x w η τ h N₀ d ho hu he hw hd hm href hs hstat hsu hx hyU hη h₀ hτ hH
    hW hN hn E ψ M P s a m f R V J hE hψ hR hprod
  obtain ⟨g,hg,hgN⟩ := tube_tilt_orient hs hW hN hn x hx
  have heq := hgN.self_of_nhdsWithin hx.1
  let s' := tubeLogSquare F e w (leafNormal g) τ
  let m' := fun i y => tubeLogComponent F e (b₃ i) w (leafNormal g) y / s' y
  let v' := fun i => tubeComponent e (b₃ i) w (leafNormal g)
  have heS : s =ᶠ[𝓝[S] x] s' := by
    filter_upwards [hgN] with y hy
    simp only [s,s',tubeLogSquare,hy]
  have heM (i) : m i =ᶠ[𝓝[S] x] m' i := by
    filter_upwards [hgN,heS] with y hy hz
    simp only [m,m',tubeLogComponent,hy,hz]
  have heV (i) : tubeComponent e (b₃ i) w N =ᶠ[𝓝[S] x] v' i := by
    filter_upwards [hgN] with y hy
    simp only [v',tubeComponent,hy]
  have hc {u v : E3 → ℝ} (h : u =ᶠ[𝓝[S] x] v) :
      gapBaseGradient S u x = gapBaseGradient S v x := by
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,h.fderivWithin_eq_of_mem hx.1]
  have hj {u v : E3 → ℝ} (h : u =ᶠ[𝓝[S] x] v) :
      (svJet M N u x).2 = gapBaseGradient S v x :=
    (congrArg Prod.snd (higher_lip_jet hs hW hx (hn x hx) u).symm).trans (hc h)
  let A := (D (leafNormal g) x).comp (svProj (leafNormal g x))
  let q := joQ F (x,leafNormal g x) (E x) (fun i => A (E x i))
  let T := fun i => ψ x • gapBaseGradient S (m' i) x + m' i x • V
  have hj' (i) : J i = joP F (x,leafNormal g x) (gapBaseGradient S (v' i) x) (T i) -
      q * v' i x * (ψ x * m' i x) - (R i).1 (T i) + (R i).2 * (ψ x * m' i x) := by
    have hT : (svJet M N (ψ * m i) x).2 = T i := by
      rw [hprod i,hj (heM i),(heM i).self_of_nhdsWithin hx.1]
    unfold J
    rw [tube_aff_test_apply]
    rw [hT,hj (heV i)]
    change P _ _ - joQ F (x,N x) _ (fun j => svShape (S ∩ W) N x (E x j)) *
      tubeComponent e (b₃ i) w N x * (ψ x * m i x) - (R i).1 _ + (R i).2 * (ψ x * m i x) = _
    unfold P
    rw [tube_log_shape hW hx hg hgN,heq,(heV i).self_of_nhdsWithin hx.1,
      (heM i).self_of_nhdsWithin hx.1]
  have hp : P = joP F (x,leafNormal g x) := by unfold P; rw [heq]
  have ha : a = (2 * s' x)⁻¹ • gapBaseGradient S s' x := by
    unfold a
    rw [heS.self_of_nhdsWithin hx.1,hc heS]
  rw [hp,ha]
  simp only [hj']
  exact hden hb hh hf hell hchord ho hu he hw hd hm href hs hstat hsu hx.1 hyU hη h₀ hτ hH g hg
    (R := fun i => (R i).1) (r := fun i => (R i).2) hE hR hψ V

end RemovableSingularityLean.OneSidedCurvature
