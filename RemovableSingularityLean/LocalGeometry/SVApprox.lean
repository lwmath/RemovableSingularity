/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
import RemovableSingularityLean.LocalGeometry.SVJetSum
import RemovableSingularityLean.LocalGeometry.SVApproxLocal
import RemovableSingularityLean.LocalGeometry.LogGapSurfacePartition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compact normal approximation across surface patches

§2. Use a smooth partition on the compact relative support
before approximating the summands in their charts. Sum the lifted
fields before applying stability, retaining every cross term.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {M W : Set E3} {N : E3 → E3} {u : E3 → ℝ}

private theorem sv_jet_sum_smooth {ι : Type*} [Fintype ι] {v : ι → E3 → ℝ}
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hv : ∀ j, ContDiff ℝ 1 (v j)) (y : E3) (hy : y ∈ M) :
    svJet M N (fun z => ∑ j, v j z) y = ∑ j, svJet M N (v j) y := by
  obtain ⟨p,hp⟩ := hcov y hy
  obtain ⟨x, hx, rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,hp⟩
  have hd j : DifferentiableAt ℝ (v j ∘ p.X) x :=
    ((hv j).differentiable one_ne_zero _).comp x
      ((p.hc x (ball_subset_closedBall hx)).differentiableAt (by decide))
  have hd' : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (v j ∘ p.X) x := fun j _ => hd j
  have hu : DifferentiableAt ℝ ((fun z => ∑ j, v j z) ∘ p.X) x :=
    DifferentiableAt.fun_sum hd'
  simp_rw [sv_jet_chart p hx hu, fun j => sv_jet_chart p hx (hd j)]
  refine Prod.ext (by simp only [Prod.fst_sum]) ?_
  have he : (fun z => ∑ j, v j z) ∘ p.X = fun z => ∑ j, (v j ∘ p.X) z := rfl
  simp only [Prod.snd_sum, svGrad, he, fderiv_fun_sum hd', sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem sv_tsupport_sum {ι : Type*} [Fintype ι] {Y : ι → E3 → E3}
    (hY : ∀ j, tsupport (Y j) ⊆ W) : tsupport (fun y => ∑ j, Y j y) ⊆ W := by
  refine Subset.trans (closure_minimal (s := Function.support (fun y => ∑ j, Y j y))
    ?_ (isClosed_iUnion_of_finite fun j => isClosed_tsupport (Y j))) (iUnion_subset hY)
  intro x hx
  by_contra hn
  exact hx (Finset.sum_eq_zero fun j _ =>
    image_eq_zero_of_notMem_tsupport (fun hj => hn (mem_iUnion.mpr ⟨j,hj⟩)))

/-- Approximate compactly supported Lipschitz speeds on an oriented surface
by C¹ ambient speeds and compactly localized normal extensions. -/
theorem sv_approx (hM : MeasurableSet M) (ho : IsOpen W) (hm : M ⊆ W)
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hu : HasCompactSupport (M.domRestrict u)) (hl : ∃ C, LipschitzOnWith C u M) :
    ∃ (v : ℕ → E3 → ℝ) (Y : ℕ → E3 → E3) (k : Set E3) (C : ℝ),
      IsCompact k ∧ k ⊆ M ∧
      (∀ n, ContDiff ℝ 1 (v n) ∧ ContDiff ℝ 1 (Y n) ∧ tsupport (Y n) ⊆ W ∧
        (∀ y ∈ M, Y n y = v n y • N y) ∧ (∀ y ∈ M, v n y ≠ 0 → y ∈ k) ∧
        ∀ y ∈ M, ‖svJet M N (v n) y‖ ≤ C) ∧
      (∀ᵐ y ∂(surfaceMeasure E3).restrict M,
        Tendsto (fun n => svJet M N (v n) y) atTop (𝓝 (svJet M N u y))) := by
  classical
  obtain ⟨_,hL⟩ := hl
  obtain ⟨I, η, hsum, hη⟩ := exists_gap_surface_partition
    (O := fun p : SVPatch M N => p.O) (fun p => p.ho)
    (fun y hy => mem_iUnion.mpr (hcov y hy)) hL hu
  choose v Y k C h using fun j : I => (hη j).2.elim fun _ h =>
    sv_approx_local hM ho hm j.val h.1 h.2.1 h.2.2 (hη j).1
  let V := fun n y => ∑ j, v j n y
  let Z := fun n y => ∑ j, Y j n y
  have hd j n := (h j).2.2.1 n
  have he n y (hy : y ∈ M) : svJet M N (V n) y = ∑ j, svJet M N (v j n) y :=
    sv_jet_sum_smooth (v := fun j => v j n) hcov (fun j => (hd j n).1) y hy
  refine ⟨V,Z,⋃ j, k j,∑ j, C j,isCompact_iUnion (fun j => (h j).1),
    iUnion_subset (fun j => (h j).2.1), ?_, ?_⟩
  · intro n
    refine ⟨ContDiff.sum (f := fun j => v j n) fun j _ => (hd j n).1,
      ContDiff.sum (f := fun j => Y j n) fun j _ => (hd j n).2.1,
      sv_tsupport_sum (Y := fun j => Y j n) (fun j => (hd j n).2.2.1), ?_, ?_, ?_⟩
    · intro y hy
      simp only [V,Z,fun j => (hd j n).2.2.2.1 y hy,Finset.sum_smul]
    · intro y hy hn
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact mem_iUnion.mpr ⟨j,(hd j n).2.2.2.2.1 y hy hj⟩
    · intro y hy
      rw [he n y hy]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hd j n).2.2.2.2.2 y hy)
  · filter_upwards [ae_restrict_mem hM, sv_jet_sum hcov (fun j => (hη j).1) hsum,
      ae_all_iff.mpr (fun j => (h j).2.2.2)] with y hy hs hlim
    simp only [fun n => he n y hy, hs]
    exact tendsto_finsetSum _ fun j _ => hlim j

end RemovableSingularityLean.LocalGeometry
