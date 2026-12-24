/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Homotopy.Equiv

/-!
# The Euler characteristic used on a cut surface

§3. Use the first three rational singular Betti numbers.
Their alternating sum is unchanged when we round corners and attach
the collar, since the maps in the construction are homotopy equivalences.
The interpretation as Euler characteristic is needed only for compact
surfaces, which may have boundary and need not be connected.
-/

public section

open CategoryTheory AlgebraicTopology ContinuousMap

namespace RemovableSingularityLean.FiniteGenus

local notation "RatHom" => (fun n => Functor.obj
  (singularHomologyFunctor (ModuleCat ℚ) n) (ModuleCat.of ℚ ℚ))

/-- The rational Betti number of the cut or its collared model. -/
@[expose] noncomputable def cutBetti (X : Type) [TopologicalSpace X] (n : ℕ) : ℕ :=
  Module.finrank ℚ ((RatHom n).obj (TopCat.of X))

/-- The alternating sum through degree two, used only for surfaces. -/
@[expose] noncomputable def surfaceEuler (X : Type) [TopologicalSpace X] : ℤ :=
  (cutBetti X 0 : ℤ) - cutBetti X 1 + cutBetti X 2

private theorem cut_homology_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (ContinuousMap.id X)) (n : ℕ) :
    (RatHom n).map (TopCat.ofHom f) ≫ (RatHom n).map (TopCat.ofHom g) = 𝟙 _ := by
  obtain ⟨H⟩ := h
  have hh : TopCat.Homotopy (TopCat.ofHom f ≫ TopCat.ofHom g) (𝟙 (TopCat.of X)) := H
  rw [← Functor.map_comp, ← (RatHom n).map_id (TopCat.of X)]
  exact hh.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) n

theorem surfaceEuler_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : surfaceEuler X = surfaceEuler Y := by
  have hb (n : ℕ) : cutBetti X n = cutBetti Y n := by
    let i : (RatHom n).obj (TopCat.of X) ≅ (RatHom n).obj (TopCat.of Y) :=
      ⟨(RatHom n).map (TopCat.ofHom e.toFun), (RatHom n).map (TopCat.ofHom e.invFun),
        cut_homology_comp e.left_inv n, cut_homology_comp e.right_inv n⟩
    exact i.toLinearEquiv.finrank_eq
  rw [surfaceEuler, surfaceEuler, hb, hb, hb]

end RemovableSingularityLean.FiniteGenus
