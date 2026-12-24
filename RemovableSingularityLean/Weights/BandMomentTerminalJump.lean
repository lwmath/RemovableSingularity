/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentTie
public import RemovableSingularityLean.Weights.BandMomentExchange
public import RemovableSingularityLean.IntrinsicFlux.FluxStopSeam
import RemovableSingularityLean.IntrinsicFlux.FluxTieTrace
import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import Mathlib.Tactic.Ring

/-!
# The angular jump in the discontinuous scalar test

§7. The derivative of the actual terminal curve gives
the two oriented fluxes. The uniform angular seam and the vertices
are removed only after passing to almost every angle.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "Θ" => Ioc (-π) π

private theorem band_moment_tie_deriv {S : Set E3} {s : E3 → ℝ} {ν : E3 → E3}
    {X : Q → E3} {τ : ℝ → ℝ} {θ ε j : ℝ} {b c : E3}
    (hs : embedded_surface S)
    (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hε : ε = 1 ∨ ε = -1) (ht : DifferentiableAt ℝ τ θ) :
    let q := (τ θ,θ)
    let y := fun φ => X (τ φ,φ)
    let x := y θ
    DifferentiableAt ℝ X q → x ∈ S →
    b ∈ fluxIncoming S s x → c ∈ fluxIncoming S s x → b ≠ c →
    D X q (1,0) = b → D X q (0,1) = (ε*j) • tubeCross (ν x) b →
    ⟪c,deriv y θ⟫ = deriv τ θ →
      ε • deriv y θ = j • fluxTieTangent (ν x) b c := by
  intro q y x hX hx hb hc hne h₁ h₂ hd
  have hy : HasDerivAt y (D X q (deriv τ θ,1)) θ :=
    hX.hasFDerivAt.comp_hasDerivAt_of_eq θ (ht.hasDerivAt.prodMk (hasDerivAt_id' _)) rfl
  have hv : deriv y θ = deriv τ θ • b + (ε*j) • tubeCross (ν x) b := by
    have hu : (deriv τ θ,1) = deriv τ θ • ((1,0) : Q) + (0,1) := by simp
    rw [hy.deriv,hu,map_add,map_smul,h₁,h₂]
  obtain ⟨g,hg,hνg⟩ := flux_normal_chart hs hx (hν x hx).1 (hν x hx).2
  obtain ⟨hb',htb⟩ := flux_incoming_frame hs hg hb
  obtain ⟨hc',htc⟩ := flux_incoming_frame hs hg hc
  rw [hνg.self_of_nhdsWithin hx] at hv ⊢
  exact flux_tie_tangent (gap_local_normal_eventually hg).self_of_nhds.2.1
    hb' hc' htb htc hne hε hv hd

theorem band_moment_terminal_jump {S W V K P : Set E3} {H d k : ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ} {ν : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (F : E3 → E3 → ℝ) (Y : E3 → E3) {ψ : ℝ → ℝ} (hψ : ∀ t, 0 < ψ t) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let r := fun x v => s x * exp (fluxCoreWeight S P d k x * fluxIntrinsicRatio F S x v)
    ∀ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) →
    (∀ p : Z, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let X := fun z => (A p z).1
      D X q (1,0) = (A p q).2 ∧
      D X q (0,1) = (ε p * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2) →
    let y := fun (p : Z) θ => (A p (fluxClosedStop (T p) θ,θ)).1
    let v := fun (p : Z) θ => (A p (fluxClosedStop (T p) θ,θ)).2
    let g := fun p θ => ε p * (f (y p θ)^2 * (ψ (r (y p θ) (v p θ))/ψ (s (y p θ))-1) *
      ⟪tubeCross (ν (y p θ)) (Y (y p θ)),deriv (y p) θ⟫)
    (∀ p, IntervalIntegrable (g p) volume (-π) π) →
      E |∑' p : Z, ∫ θ in -π..π, g p θ| ≤
        fluxTraceSum Z A T (fun x => f x^2 * ‖Y x‖ * bandMomentJump F S P d k ψ x) := by
  intro Z s r ε hε hor y v g hg
  obtain ⟨u,hz,hu⟩ := band_moment_tie (P := P) hs hν F Y f d k hψ
  let L := fluxEndpoint A T
  let w := fun q => u (L q).1 (L q).2
  refine band_moment_exchange hs hp ho hd hk hsel hf hbuf w _ g hg ?_ ?_ ?_
  · intro p
    obtain ⟨hA,_,_,ht⟩ := flux_turn_continuous hs hp ho hd hk hsel p.property
    obtain ⟨_,_,he,_,_,_,hn,hreg⟩ := flux_turn_lipschitz hs hp ho hd hk hsel p.property
    have heq : Ioo (-π) π =ᵐ[volume] Θ := Ioo_ae_eq_Ioc
    rw [← Measure.restrict_congr_set heq]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hn] with θ hθ h
    have hθ' := Ioo_subset_Ioc_self hθ
    have hnv := h hθ'
    obtain ⟨hτ,_,_,_,_,hb,c,hc,hne,_⟩ := hreg θ hθ hnv
    have hi := (ht θ (Ioo_subset_Icc_self hθ)).2.1
    have hx : y p θ ∈ S := (ht θ (Ioo_subset_Icc_self hθ)).2.2.2.1.1.1
    obtain ⟨hr,ha⟩ := hor p (fluxClosedStop (T p) θ,θ) hi
    have hd' := band_moment_tie_deriv (X := fun z => (A p z).1)
      hs hν (hε p) (hτ.differentiableAt one_ne_zero)
      ((hA _ hi θ).2.fst.differentiableAt one_ne_zero) hx hb hc hne hr ha
      (flux_tie_speed hs hp ho hd hk hsel p.property θ hθ hnv c hc)
    have hval := (hu _ hx hnv _ hb _ hc hne).2
    have he' := congrArg (fun z => ⟪tubeCross (ν (y p θ)) (Y (y p θ)),z⟫) hd'
    dsimp only at he'
    rw [real_inner_smul_right,real_inner_smul_right] at he'
    change ε p * ⟪tubeCross (ν (y p θ)) (Y (y p θ)),deriv (y p) θ⟫ =
      fluxPolarDensity (A p) (fluxClosedStop (T p) θ,θ) *
        ⟪tubeCross (ν (y p θ)) (Y (y p θ)),fluxTieTangent (ν (y p θ)) (v p θ) c⟫ at he'
    unfold w L fluxEndpoint
    rw [← he hθ']
    change g p θ = u (y p θ) (v p θ) * _
    change u (y p θ) (v p θ) = f (y p θ)^2 * (ψ (r (y p θ) (v p θ))/ψ (s (y p θ))-1) *
      ⟪tubeCross (ν (y p θ)) (Y (y p θ)),fluxTieTangent (ν (y p θ)) (v p θ) c⟫ at hval
    rw [hval]
    unfold g
    rw [mul_left_comm,he']
    ring
  · intro q _ h
    exact ⟨hz _ _ h,by simp [h]⟩
  intro q hq q' hq' hne heq hn _
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨hinj,hinc,_⟩,hfan,_⟩ := hsel
  have hd' : (L q).2 ≠ (L q').2 := fun h => hne (hinj hq hq' (Prod.ext heq h))
  change (L q).1 = (L q').1 at heq
  have hb : (L q').2 ∈ fluxIncoming S s (L q).1 := by rw [heq];exact hinc _ hq'
  have hx : (L q).1 ∈ S := ((hfan q.1 hq.1).2.2.2.2 q.2 hq.2).2.2.1.1
  unfold w
  rw [← heq]
  exact (hu _ hx hn _ (hinc q hq) _ hb hd').1

end RemovableSingularityLean.Weights
