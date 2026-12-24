/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionClassical
public import RemovableSingularityLean.FiniteGenus.DirectionFamily
import RemovableSingularityLean.RemovalCriteria.ComparisonLift
import RemovableSingularityLean.RemovalCriteria.SlideDisksFill
import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# Local representatives of the direction family

§3. The planar solution has the required constant
boundary values in the moving frame. Uniqueness identifies its lift with
the selected family throughout a neighborhood at fixed scale.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set RemovalCriteria NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Q" => E3 × ℝ × ℝ
local notation "P" => (E3 × E3) × ℝ
local notation "O" => ball (0 : E3) (1 / 4)
local notation "J" => Ioo (-1 : ℝ) 1

private theorem directionSheet.representative {F : E3 → E3 → ℝ} {d : E3}
    {j : Plane →ₗᵢ[ℝ] E3} {h δ : ℝ} {u : ℝ → C(K,ℝ)} {g : ℝ → C(K,Plane)}
    (hs : directionSheet F (normalize d) j h (min δ 1) u g) (hd : d ≠ 0)
    (hj : ∀ w, ⟪normalize d,w⟫ = 0 ↔ ∃ z, j z = w)
    {V : P → ℝ} (hV : directionFamily (fun x => F (h • x)) δ V)
    {x : E3} {t : ℝ} (hx : x ∈ O) (ht : t ∈ J) :
    V ((x,d),t) = diskValue (u t) (j.toContinuousLinearMap.adjoint x) := by
  let v := fun s y => diskValue (u s) (j.toContinuousLinearMap.adjoint y)
  have hb (s : ℝ) (hs' : s ∈ J) (y : E3) (hy : ⟪normalize d,y⟫ = 0) (hy' : ‖y‖ = 1) :
      v s y = s := by
    obtain ⟨z, rfl⟩ := (hj _).mp hy
    rw [j.norm_map] at hy'
    have hz : z ∈ K := mem_closedBall_zero_iff.mpr hy'.le
    unfold v
    rw [comparison_left_inverse, diskValue, dite_eq_left hz]
    exact (hs.2 s hs').1 ⟨z,hz⟩ hy'
  have he := hV.2 d hd v (hs.1.mono (min_le_left _ _)) hb t (Ioo_subset_Icc_self ht) x hx
  unfold v diskBase at he
  rw [← white_projection_split (norm_normalize hd) hj, comparison_left_inverse] at he
  exact he

/-- At fixed scale, a single local formula holds for all nearby points, directions and labels. -/
theorem direction_representative {F : E3 → E3 → ℝ} {δ : ℝ}
    {i : E3 → (Plane →L[ℝ] E3)} {u : Q → C(K,ℝ)} {g : Q → C(K,Plane)} {n : E3}
    (hs : ∀ᶠ q : E3 × ℝ in 𝓝 (n,(0 : ℝ)), q.1 ≠ 0 ∧ |q.2| < 1 / 8 ∧
      ∃ j : Plane →ₗᵢ[ℝ] E3, i q.1 = j.toContinuousLinearMap ∧
        (∀ w, ⟪normalize q.1,w⟫ = 0 ↔ ∃ z, j z = w) ∧
        directionSheet F (normalize q.1) j q.2 (min δ 1)
          (fun t => u (q.1,q.2,t)) (fun t => g (q.1,q.2,t)))
    {x : E3} {t : ℝ} (ht : t ∈ J) :
    ∀ᶠ z : ℝ × P in 𝓝 (0,((x,n),t)), z.2.1.1 ∈ O →
      ∀ V, directionFamily (fun x => F (z.1^2 • x)) δ V →
        V =ᶠ[𝓝 z.2] fun p : P => diskValue (u (p.1.2,z.1^2,p.2)) ((i p.1.2).adjoint p.1.1) := by
  have hc : Tendsto (fun z : ℝ × P => (z.2.1.2,z.1^2)) (𝓝 (0,((x,n),t))) (𝓝 (n,0)) := by
    have hc : Continuous (fun z : ℝ × P => (z.2.1.2,z.1^2)) :=
      continuous_snd.fst.snd.prodMk (continuous_fst.pow 2)
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hc.tendsto (0,((x,n),t))
  have ht' : ∀ᶠ z : ℝ × P in 𝓝 (0,((x,n),t)), z.2.2 ∈ J :=
    continuous_snd.snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [(hc.eventually hs).eventually_nhds, ht'.eventually_nhds] with z hz ht₀
  intro hx V hV
  have hp : ContinuousAt (fun p : P => (z.1,p)) z.2 := continuousAt_const.prodMk continuousAt_id
  have hx' : ∀ᶠ p : P in 𝓝 z.2, p.1.1 ∈ O :=
    continuous_fst.fst.continuousAt.eventually (isOpen_ball.mem_nhds hx)
  filter_upwards [hp.eventually hz, hp.eventually ht₀, hx'] with p hs' ht' hx₀
  obtain ⟨hd, _, j, hij, hj, hj'⟩ := hs'
  change i p.1.2 = _ at hij
  rw [hij]
  exact hj'.representative hd hj hV hx₀ ht'

end RemovableSingularityLean.FiniteGenus
