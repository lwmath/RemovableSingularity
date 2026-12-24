/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallRun
public import RemovableSingularityLean.OneSidedCurvature.TubeWallSteps
import RemovableSingularityLean.OneSidedCurvature.TubeUniformTerminal
import RemovableSingularityLean.OneSidedCurvature.TubeWallWindows
import RemovableSingularityLean.OneSidedCurvature.TubeWallScales
import RemovableSingularityLean.OneSidedCurvature.TubeWallIterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A graph of fixed radius at every sufficiently low point

§4. First choose the moment exponent, then the number
of restrictions and a common width before the nested windows. Apply the inverse moment
on the last remainder, where its own capped radius is used. Every
low point over the target disk was therefore removed on a complete
graph of the initial surface.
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

theorem tube_wall_graph (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {b H r Δ : ℝ} (hb₀ : 0 < b) (hH : 0 < H) (hr : 0 < r) (hΔ : 0 < Δ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ d ∈ Ioc (0 : ℝ) 1,
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) →
      tubeChordBounds F J₀ →
    ∀ {U K : Set E3} {i : Plane →ₗᵢ[ℝ] E3} {q : Plane},
      let P := i.toContinuousLinearMap.adjoint
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → IsCompact K →
      cthickening δ K ⊆ U ∩ ball 0 (1 / 4) →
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
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ → tubeWallGraph S P x d := by
  obtain ⟨η,hη,hterm⟩ := tube_uniform_terminal_uniform hl hJ₀
  obtain ⟨p,hp'⟩ := exists_gt (2 * (2 * max 1 (b / η) + b))
  have hp : 0 < p := by linarith only [hp',hb₀,le_max_left (1:ℝ) (b / η)]
  have hp₁ : 2 * max 1 (b / η) < p / 2 - b := by linarith only [hp']
  obtain ⟨γ,M,hγ,hM,hsteps⟩ := tube_wall_steps hN hW hΛ hl hL hJ₀ hp
  obtain ⟨k,hk'⟩ := exists_nat_gt (p / γ)
  have hkγ := (div_lt_iff₀ hγ).mp hk'
  obtain ⟨d,hd,hwindow⟩ := tube_wall_windows hr hΔ hδ k
  obtain ⟨C,hC,ε,hε,hstep⟩ := hsteps hd.1 (8 * b) (2 * (r + Δ))
  obtain ⟨A,hA,hiter⟩ := tube_wall_iterate hγ hp hb₀ hC hkγ
  obtain ⟨ε₁,hε₁,hex⟩ := hterm hb₀ hA hp₁ hd
  obtain ⟨ε₂,hε₂,hscale⟩ := tube_wall_scales hM hH (lt_min hε.1 hd.1) hb₀
  refine ⟨min ε₁ ε₂,⟨lt_min hε₁.1 hε₂.1,(min_le_left _ _).trans hε₁.2⟩,d,hd,?_⟩
  intro F hb hh hf hell hu₃ hjoint
    U K i q P ho hu hk hku
  obtain ⟨V,J,a,D,h₀,hV,hwin,hend⟩ := hwindow (p := q) ho hk hku (white_projection_lipschitz i)
  have hwin' (j) (hj : j ≤ k) : IsOpen (V j) ∧ V j ⊆ closedBall 0 (1 / 2) ∧
      IsCompact (J j) ∧ cthickening d (J j) ⊆ V j ∩ ball 0 (1 / 4) :=
    ⟨(hV j hj).1,(hV j hj).2.1.trans hu,(hV j hj).2.2⟩
  obtain ⟨ho',hu',_,hku'⟩ := hwin' k le_rfl
  intro S e w τ Z h he hi hw hd' hm hs hZ htop hheight hcover hτ hμ
  have hτ' : τ ∈ Ioc (0 : ℝ) ε₂ := ⟨hτ.1,hτ.2.trans (min_le_right _ _)⟩
  obtain ⟨ρ,hρ,heq,hb',hM',hτH⟩ := hscale hτ'
  obtain ⟨hρε,hρd⟩ := le_min_iff.mp hρ.2
  have hρZ : ρ ^ 2 ≤ Z := (pow_le_one₀ hρ.1.le (hρε.trans hε.2)).trans hZ
  have hg (z) (hz : z ∈ U) : DifferentiableAt ℝ h z ∧ ‖fderiv ℝ h z‖ ≤ 2 := by
    have hj := graphHeight_jet_bounds he (hw z hz) (hd' z hz) (hm z hz)
    exact ⟨hj.1.differentiableAt (by decide),hj.2.1⟩
  have hcont : ContinuousOn h U := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
  obtain ⟨T,hT₀,hT,hstage,hlost⟩ := tube_wall_run (p := q) (a := a) he hi hr hd.1
    (zero_lt_one.trans_le hZ) hcont htop (hμ.trans_lt ENNReal.ofReal_lt_top) hs h₀
    (fun j hj => ⟨(hV j hj).1,(hV j hj).2.1⟩)
    (fun j hj => ⟨(hwin j hj).1,(hwin j hj).2.2.1⟩)
  let m := fun j => ∫⁻ y in T j, E ((h y + τ) ^ (-p)) ∂μ
  have hpos (x) (hx : x ∈ S) : 0 < h x := (hs.2.2.1.1 hx).2
  have hstart : m 0 ≤ E (τ ^ (-p)) * E (τ ^ (-b)) := by
    unfold m
    rw [hT₀]
    exact tube_wall_initial hτ.1 hp hpos hμ
  have hlast := hiter ⟨hτ.1,hτ'.2.trans hε₂.2⟩ hρ.1 heq m hstart
  have hrec (j) (hj : j < k) : m (j+1) ≤ E (C * (ρ ^ 4) ^ γ) * m j +
      E ((ρ ^ 4) ^ (-p)) * E (τ ^ (-b)) := by
    obtain ⟨hsub,hst⟩ := hstage j hj.le
    obtain ⟨_,ha,_,hop,hball,hth,hk''⟩ := hwin j hj
    have hv := (hV j hj.le).2.1
    unfold m
    rw [hT j hj]
    refine hstep hb hh hf hell hu₃ hjoint hwin' j hj.le hi he (fun z hz => hw z (hv hz)) (fun z hz => hd' z (hv hz))
      (fun z hz => hm z (hv hz)) hst ⟨hρ.1,hρε⟩ hτ.1 (fun _ hz => hheight _ (hsub hz)) hρZ
      ?_ ((measure_mono hsub).trans hμ) hb' hop isOpen_ball (convex_ball _ _) hball ?_
    · intro y hy hyD hyh
      have hyD' := cthickening_mono hρd (D j) hyD
      exact hk'' y (hcover y (hsub hy) (hth hyD') (hyh.trans hM')) hyD'
    · intro y hy z hz
      linarith only [dist_triangle y q z,mem_ball.mp hy,mem_ball.mp hz,dist_comm q z,ha]
  obtain ⟨hsub,_,hs',hp₀,hmiss,hstat₀,hstable₀,hor,_⟩ := hstage k le_rfl
  have hv := (hV k le_rfl).2.1
  obtain ⟨hproper,hstat,hstable⟩ := weight_lower_face ho' (hcont.mono hv)
    hp₀ hmiss hstat₀ hstable₀
  have hfinal := hex (fun y hy n hn => (hb y hy n hn).1) hh hf hell hjoint
    ho' hu' hs' hstat hproper hstable hor (fun z hz => hg z (hv hz))
    (fun _ hy => hpos _ (hsub hy)) ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩
    ((measure_mono hsub).trans hμ) (hlast hrec)
  intro x hx hpx hhx
  apply hlost x hx hpx
  intro hxk
  have hxK := hcover x hx (closedBall_subset_ball (lt_add_of_pos_right r hΔ) hpx) (hhx.trans hτH)
  exact hhx.not_gt (hfinal x hxk ((hend x hxK hpx).trans ((self_subset_cthickening _).trans hku')))


end RemovableSingularityLean.OneSidedCurvature
