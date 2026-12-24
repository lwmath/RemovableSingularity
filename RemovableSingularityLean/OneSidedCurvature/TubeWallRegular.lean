/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallGraph
public import RemovableSingularityLean.OneSidedCurvature.TubeWallMatched
public import RemovableSingularityLean.OneSidedCurvature.TubeWallConvergence
import RemovableSingularityLean.OneSidedCurvature.TubeWallCurvature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Regularity and convergence at a low point of a stable surface

§4. For common bounds and normalized
windows take the graph radius, height and curvature constants and
convergence thresholds before the integrand, tube and surface. Both scalar graphs use
the same center, horizontal coordinates and fixed length unit.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "B" => ball (0 : E3) 1

theorem tube_wall_regular (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {b H r Δ : ℝ} (hb₀ : 0 < b) (hH : 0 < H) (hr : 0 < r) (hΔ : 0 < Δ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ δ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) →
    ∀ {U K : Set E3} {i : Plane →ₗᵢ[ℝ] E3} {q : Plane},
      let P := i.toContinuousLinearMap.adjoint
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → IsCompact K →
      cthickening ξ K ⊆ U ∩ ball 0 (1 / 4) →
    ∀ {S : Set E3} {e : E3} {w : E3 → ℝ}
      {τ Z : ℝ},
      let h := graphHeight e w
      ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      tubeWallStage F S U e h → 1 ≤ Z → (∀ y ∈ U, h y < Z) →
      (∀ y ∈ S, h y + τ ≤ 1) → (∀ y ∈ S, P y ∈ ball q (r + Δ) → h y ≤ H → y ∈ K) →
      τ ∈ Ioc (0 : ℝ) t → μ S ≤ E (τ ^ (-b)) →
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ →
      let S₀ := {z ∈ U | h z = 0}
      let a := i (P x)
      ∃ v v₀ : Plane → ℝ,
        let g := fun y => a + d • (i y + v y • e)
        tubeWallUnit S a e d i v ∧ tubeWallUnit S₀ a e d i v₀ ∧ g 0 = x ∧
        (∀ y ∈ ball 0 1, d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) ∧
        ∀ (s γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
          τ ≤ (δ s γ ε).val → tubeWallSmall (v - v₀) s.val γ.val ε.val := by
  have hJ₀ : 0 < 16 * L := by positivity
  obtain ⟨t,ht,R,hR,hgraph⟩ := tube_wall_graph hN hW hΛ hl hL hJ₀
    hb₀ hH hr hΔ hξ
  obtain ⟨M,hM,hcompare⟩ := tube_wall_compare hN hl hL
  let d := R / 5
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hR.1 (by norm_num),by unfold d; linarith [hR.2]⟩
  have h₄ : 4 * d < R := by unfold d; linarith [hR.1]
  obtain ⟨A,hA,hbound⟩ := tube_wall_interior hl hL
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
  let C := max M (2 * A / d)
  have hC : 0 < C := (zero_lt_one.trans_le hM).trans_le (le_max_left _ _)
  have hc (s γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)) :=
    tube_wall_convergence hl hL hd hC s.2 γ.2 ε.2
  choose δ hδ hconv using hc
  refine ⟨t,ht,d,hd,C,hC,fun s γ ε => ⟨δ s γ ε,hδ s γ ε⟩,?_⟩
  intro F hb hh hf hell hu₃
    U K i q P ho hu hk hku S e w τ Z h he hi hw hd' hm hstage hZ htop hH' hcover hτ hμ x hx hpx hhx S₀ a
  have hu' (x) (hx : x ∈ B) n hn := (hu₃ x hx n hn).2
  have hjoint := tube_chord_bounds hh hf hu₃
  obtain ⟨u,hux,hg⟩ := hgraph hb hh hf hell hu' hjoint
    ho hu hk hku he hi hw hd' hm hstage hZ htop hH' hcover hτ hμ x hx hpx hhx
  obtain ⟨href,hs,hp₀,hmiss,hstat₀,hstable₀,_,hfoot⟩ := hstage
  have hcont : ContinuousOn h U := fun z hz =>
    (graphHeight_jet_bounds he (hw z hz) (hd' z hz) (hm z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨hp,hstat,_⟩ := weight_lower_face ho hcont hp₀ hmiss hstat₀ hstable₀
  have huB := hu.trans (closedBall_subset_ball (by norm_num : (1:ℝ) / 2 < 1))
  have hlb (y) (hy : y ∈ B) n hn := (hb y hy n hn).1
  have hpos (y) (hy : y ∈ S) : 0 < h y := (hp₀.1 hy).2
  have hcmp := hcompare hlb hh hf hu' hell he hi ho huB hs hp.1 hstat href hw hd' hfoot
    isOpen_ball hg hpos hd (closedBall_subset_ball (x := P x) h₄)
  rw [hux] at hcmp
  have hsub : ball (P x) d ⊆ ball (P x) R := ball_subset_ball (by linarith [hd.1])
  have hg' (y) (hy : y ∈ ball (P x) d) : u y ∈ S ∧ P (u y) = y ∧
      u '' ball (P x) d ∈ 𝓝[S] (u y) ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 := by
    obtain ⟨hyS,hpy,hopen,hreg⟩ := hg y (hsub hy)
    refine ⟨hyS,hpy,?_,hreg⟩
    have hpy' : P (u y) ∈ ball (P x) d := hpy.symm ▸ hy
    filter_upwards [hopen,mem_nhdsWithin_of_mem_nhds
      (P.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hpy'))] with z hz hpz
    obtain ⟨v,hv,rfl⟩ := hz
    exact ⟨v,(hg v hv).2.1 ▸ (show P (u v) ∈ ball (P x) d from hpz),rfl⟩
  obtain ⟨hs₀,v,v₀,hv,hv₀,heq⟩ := tube_wall_matched ho he hi hw hd' hfoot hd.1 hg'
  refine ⟨v,v₀,?_⟩
  intro g
  have hgap (y) (hy : y ∈ ball (0 : Plane) 1) :
      d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ) := by
    obtain ⟨hy',hyu,heq'⟩ := heq y hy
    change g y = _ at hyu
    rw [hyu]
    refine ⟨heq',hpos _ (hg' _ hy').1,(hcmp _ hy').1.trans ?_⟩
    exact mul_le_mul (le_max_left _ _) hhx (hpos _ hx).le hC.le
  have hi' (z) := (hi _).mpr ⟨z,rfl⟩
  refine ⟨hv,hv₀,?_,hgap,?_,?_⟩
  · have hh₀ := (heq 0 (mem_ball_self zero_lt_one)).2.1
    rw [smul_zero,add_zero,hux] at hh₀
    exact hh₀
  · have hess := (hbound F hlb hh hf hu₃ hell S hs U ho huB hp.1 hstat a e d i v
      hd.1 hd.2 he hi' hv).1
    intro y hy
    refine (tube_wall_curvature hs he hi hd.1 hv.1 hv.2.2 y
      (ball_subset_ball (by norm_num : (1:ℝ) / 2 ≤ 1) hy)).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hess y hy) zero_le_two)
      hd.1.le).trans (le_max_right _ _)
  · intro s γ ε hτ'
    exact hconv s γ ε F hlb hh hf hu₃ hell ho huB hs hp.1 hstat hs₀
      (fun _ hz => hz.1) href he hi' hv hv₀ (fun y hy => (hgap y hy).1.symm ▸ (hgap y hy).2) hτ'


end RemovableSingularityLean.OneSidedCurvature
