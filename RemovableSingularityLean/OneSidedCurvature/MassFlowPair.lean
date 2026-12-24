/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
public import RemovableSingularityLean.LocalGeometry.PolarRestart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

/-!
# Covariant angular data in overlapping graph charts

§4. Project the ambient derivative of the velocity onto
the tangent plane. Symmetry of the Hessian identifies the result
with the second component of the graph Jacobi system.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane
local notation "State" => E3 × E3
local notation "Q" => ℝ × ℝ

variable {S U : Set E3} {F : Q → State} {I : Set ℝ} {t θ : ℝ}

/-- Tangent part specified by its pairings with velocities of curves in S. -/
@[expose] noncomputable def massTangentPart (S : Set E3) (x v : E3) : E3 :=
  Classical.epsilon fun w => MassTangent S x w ∧
    ∀ u, MassTangent S x u → ⟪w,u⟫ = ⟪v,u⟫

namespace MassChart

variable (c : MassChart S) {x y w : E3}

theorem part_eq (hx : x ∈ c.X '' c.D) (hw : MassTangent S x w)
    (hp : ∀ u, MassTangent S x u → ⟪w,u⟫ = ⟪y,u⟫) :
    massTangentPart S x y = w := by
  let v := massTangentPart S x y
  have hv : MassTangent S x v ∧ ∀ u, MassTangent S x u → ⟪v,u⟫ = ⟪y,u⟫ :=
    Classical.epsilon_spec (p := fun v => MassTangent S x v ∧
      ∀ u, MassTangent S x u → ⟪v,u⟫ = ⟪y,u⟫) ⟨w, hw, hp⟩
  have ht := c.tangent (c.coord_mem hx).1 (c.P v - c.P w)
  rw [(c.coord_mem hx).2, map_sub, c.velocity hx hv.1, c.velocity hx hw] at ht
  change v = w
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  rw [inner_sub_left, hv.2 _ ht, hp _ ht, sub_self]

@[expose] noncomputable def phase (F : Q → State) (p : Q) : Phase :=
  (c.coord (F p).1, c.P (F p).2)

theorem phase_regular (hF : ContDiffAt ℝ 1 F (t, θ)) :
    ContDiffAt ℝ 1 (c.phase F) (t, θ) :=
  (((c.P.contDiff.contDiffAt.comp _ hF.fst).sub contDiffAt_const)).prodMk
    (c.P.contDiff.contDiffAt.comp _ hF.snd)

theorem lift_phase (hI : IsOpen I) (hF : MassFlowOn S F I)
    (ht : t ∈ I) (hx : (F (t,θ)).1 ∈ c.X '' c.D) :
    fderiv ℝ c.X (c.phase F (t,θ)).1 (c.phase F (t,θ)).2 = (F (t,θ)).2 :=
  c.velocity hx ⟨_, t, rfl, (hF t ht θ).1.2.2.1, (hI.eventually_mem ht).mono
    fun _ h => (hF _ h θ).1.1⟩

theorem phase_near (hI : IsOpen I) (hF : MassFlowOn S F I)
    (ht : t ∈ I) (hx : (F (t,θ)).1 ∈ c.X '' c.D) :
    ∀ᶠ q in 𝓝 (t,θ), q.1 ∈ I ∧ (F q).1 ∈ c.X '' c.D := by
  have hr : ∀ᶠ q in 𝓝 (t,θ), q.1 ∈ I :=
    continuousAt_fst.eventually (hI.eventually_mem ht)
  have hc : Tendsto (fun q => (F q).1) (𝓝 (t,θ)) (𝓝[S] (F (t,θ)).1) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hF t ht θ).2.fst.continuousAt,
      hr.mono fun q h => (hF q.1 h q.2).1.1⟩
  exact hr.and (hc.eventually (c.near hx))

/-- The angular derivative of the position and the tangential component
of the angular derivative of the velocity in the same graph frame. -/
theorem angular_pair (hI : IsOpen I) (hF : MassFlowOn S F I)
    (ht : t ∈ I) (hx : (F (t,θ)).1 ∈ c.X '' c.D) :
    let z := c.phase F (t,θ)
    let w := deriv (fun φ => c.phase F (t,φ)) θ
    let V := polarCovariantPair c.u z w
    let W := fderiv ℝ F (t,θ) (0,1)
    fderiv ℝ c.X z.1 V.1 = W.1 ∧
      fderiv ℝ c.X z.1 V.2 = massTangentPart S (F (t,θ)).1 W.2 := by
  intro z w V W
  let Z := fun φ => c.phase F (t,φ)
  have hθ : HasDerivAt (fun φ => (t,φ)) (0,1) θ :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hW : HasDerivAt (fun φ => F (t,φ)) W θ :=
    ((hF t ht θ).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ hθ
  have hw : HasDerivAt Z (c.P W.1, c.P W.2) θ :=
    ((c.P.hasFDerivAt.comp_hasDerivAt θ hW.fst).sub_const _).prodMk
      (c.P.hasFDerivAt.comp_hasDerivAt θ hW.snd)
  have hz : z.1 ∈ c.D := (c.coord_mem hx).1
  have hn := hθ.continuousAt.eventually (c.phase_near hI hF ht hx)
  have hwt : MassTangent S (F (t,θ)).1 W.1 :=
    ⟨_, θ, rfl, hW.fst, Eventually.of_forall fun φ => (hF t ht φ).1.1⟩
  rw [show V = polarCovariantPair c.u z (c.P W.1, c.P W.2) by
    rw [show V = polarCovariantPair c.u z w from rfl, show w = _ from hw.deriv]]
  refine ⟨c.velocity hx hwt, ?_⟩
  obtain ⟨A,hA,hp⟩ := c.lift_deriv hz hw
  have he : A = W.2 := hA.unique (HasDerivAt.congr_of_eventuallyEq
    (show HasDerivAt (fun φ => (F (t,φ)).2) W.2 θ from hW.snd)
    (hn.mono fun φ h => c.lift_phase hI hF ht h.2))
  have hs : graphGamma c.u (z.1, c.P W.1) z.2 = graphGamma c.u z (c.P W.1) := by
    simp only [graphGamma, graphConnection, ContinuousLinearMap.smulRight_apply,
      (c.graph.2.1.contDiffAt (c.graph.1.mem_nhds hz)).isSymmSndFDerivAt
        (by norm_num) (c.P W.1) z.2]
  symm
  apply c.part_eq hx
  · have h := c.tangent hz (polarCovariantPair c.u z (c.P W.1, c.P W.2)).2
    rwa [show c.X z.1 = (F (t,θ)).1 from (c.coord_mem hx).2] at h
  intro u hu
  rw [← c.velocity hx hu]
  specialize hp (c.P u)
  rw [he, show Z θ = z from rfl, hs] at hp
  exact (c.graph.2.2.2.2.2 _ hz _ _).trans hp.symm

end MassChart

end RemovableSingularityLean.OneSidedCurvature
