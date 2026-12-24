/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# First variation density as a function of two jets

§4. Use the first two joint derivatives at the reference
normal for the field and its differential. Only the first derivative
at the surface normal enters the remaining factors.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology NormedSpace InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "W" => E3 × E3
local notation "G₁" => W →L[ℝ] ℝ
local notation "Jet" => E3 × G₁ × (W →L[ℝ] G₁)
local notation "Point" => E3 × ℝ × G₁
local notation "Data" => (E3 × (E3 →L[ℝ] E3)) × Jet × Jet
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)

@[expose] noncomputable def tubeGenValue (p : Point) : E3 :=
  (‖p.1‖ / p.2.1) • (toDual ℝ E3).symm
    (p.2.2.comp (ContinuousLinearMap.inr ℝ E3 E3))

theorem tube_gen_value_smooth {p : Point} (hv : p.1 ≠ 0) (hp : p.2.1 ≠ 0) :
    ContDiffAt ℝ 2 tubeGenValue p := by
  have h : ContDiffAt ℝ 2 (fun z : Point => z.2.2.comp (ContinuousLinearMap.inr ℝ E3 E3)) p :=
    contDiffAt_snd.snd.clm_comp contDiffAt_const
  exact ((contDiffAt_fst.norm ℝ hv).div contDiffAt_snd.fst hp).smul
    ((toDual ℝ E3).symm.contDiff.contDiffAt.comp p h)

@[expose] noncomputable def tubeJetModel (q : Data) : ℝ :=
  let v := q.1.1
  let L := q.1.2
  let N := q.2.1.1
  let g := q.2.1.2.1
  let A := q.2.1.2.2
  let n := q.2.2.1
  let f := q.2.2.2.1
  let p := (v,g (0,N),g)
  let Z := fun a => (a,D (normalize : E3 → E3) v (L a))
  let Y := fun a => D tubeGenValue p (L a,g (Z a),A (Z a))
  f (tubeGenValue p,0) + ∑ i, (f (0,n) * ⟪b₃ i,Y (b₃ i)⟫ -
    ⟪n,Y (b₃ i)⟫ * f (0,b₃ i))

theorem tube_jet_model_smooth {q : Data} (hv : q.1.1 ≠ 0)
    (hp : q.2.1.2.1 (0,q.2.1.1) ≠ 0) : ContDiffAt ℝ 1 tubeJetModel q := by
  let P := fun t : Data => (t.1.1,t.2.1.2.1 (0,t.2.1.1),t.2.1.2.1)
  have hc : ContDiffAt ℝ 2 tubeGenValue (P q) := tube_gen_value_smooth hv hp
  have h₁ : ContDiffAt ℝ 1 (fun t : Data => t.1.1) q := contDiffAt_fst.fst
  have h₂ : ContDiffAt ℝ 1 (fun t : Data => t.1.2) q := contDiffAt_fst.snd
  have hN : ContDiffAt ℝ 1 (fun t : Data => t.2.1.1) q := contDiffAt_snd.fst.fst
  have hg : ContDiffAt ℝ 1 (fun t : Data => t.2.1.2.1) q := contDiffAt_snd.fst.snd.fst
  have hA : ContDiffAt ℝ 1 (fun t : Data => t.2.1.2.2) q := contDiffAt_snd.fst.snd.snd
  have hn : ContDiffAt ℝ 1 (fun t : Data => t.2.2.1) q := contDiffAt_snd.snd.fst
  have hf : ContDiffAt ℝ 1 (fun t : Data => t.2.2.2.1) q := contDiffAt_snd.snd.snd.fst
  have hP : ContDiffAt ℝ 1 P q :=
    h₁.prodMk ((hg.clm_apply (contDiffAt_const.prodMk hN)).prodMk hg)
  have hnorm : ContDiffAt ℝ 2 (normalize : E3 → E3) q.1.1 :=
    ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
  have hY (a : E3) : ContDiffAt ℝ 1 (fun t : Data =>
      let Z := (a,D (normalize : E3 → E3) t.1.1 (t.1.2 a))
      D tubeGenValue (P t) (t.1.2 a,t.2.1.2.1 Z,t.2.1.2.2 Z)) q := by
    have ha := h₂.clm_apply (contDiffAt_const (c := a))
    have hz := (contDiffAt_const (c := a)).prodMk
      (((hnorm.fderiv_right (m := 1) (by decide)).comp q h₁).clm_apply ha)
    exact ((hc.fderiv_right (m := 1) (by decide)).comp q hP).clm_apply
      (ha.prodMk ((hg.clm_apply hz).prodMk (hA.clm_apply hz)))
  refine (hf.clm_apply (((hc.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp q hP).prodMk
    contDiffAt_const)).add (ContDiffAt.sum fun i _ => ?_)
  exact ((hf.clm_apply (contDiffAt_const.prodMk hn)).mul
    (contDiffAt_const.inner ℝ (hY (b₃ i)))).sub
      ((hn.inner ℝ (hY (b₃ i))).mul (hf.clm_apply contDiffAt_const))

end RemovableSingularityLean.OneSidedCurvature
