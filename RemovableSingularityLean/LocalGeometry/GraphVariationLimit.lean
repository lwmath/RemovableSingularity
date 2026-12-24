/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphDataLimit
public import RemovableSingularityLean.LocalGeometry.GraphVariation


/-!
# Convergence of graph Jacobi maps in operator norm

§2. Compare every initial variation of norm one. The initial data
come from the graph frame, including the connection term. Both time directions
use the same bound.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

open Metric

local notation "Phase" => E × E
variable {ι : Type*} {l : Filter ι} {U K L : Set E} {u : E → ℝ} {f : ι → E → ℝ}
  {S : Set (E × E)} {T C : ℝ} {a : ι → (E × E) → ℝ → E × E} {b : (E × E) → ℝ → E × E}
  {P : ι → (E × E) → ℝ → E →L[ℝ] E} {Q : (E × E) → ℝ → E →L[ℝ] E}
  {Z : ι → (E × E) → ℝ → (E × E) →L[ℝ] (E × E)}
  {J : (E × E) → ℝ → (E × E) →L[ℝ] (E × E)}
local notation "I" => Icc (-T) T

private theorem graph_uniform_unit_vectors {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set F} {A : ι → F → F →L[ℝ] F} {G : F → F →L[ℝ] F}
    (h : TendstoUniformlyOn A G l D) :
    TendstoUniformlyOn (fun i p => A i p.1 p.2) (fun p => G p.1 p.2) l
      (D ×ˢ sphere (0 : F) 1) := by
  refine tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [tendstoUniformlyOn_iff.mp h ε hε] with i hi p hp
  have h1 : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  rw [dist_eq_norm, ← sub_apply]
  refine ((G p.1 - A i p.1).le_opNorm p.2).trans_lt ?_
  rw [h1, mul_one, ← dist_eq_norm]
  exact hi _ hp.1

private theorem frame_norm_of_curve {g : E → ℝ} {c : ℝ → Phase} {R : ℝ → E →L[ℝ] E}
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 g U) (hsub : K ⊆ U)
    (hz : IsIntegralCurveOn c (fun _ => graphSpray g) I) (hm : MapsTo c I (K ×ˢ L))
    (hP : IsGraphParallel g c R T) (t : ℝ) (ht : t ∈ I) : ‖R t‖ ≤ 1 :=
  norm_graphFrame_le_one (hP.isometry ho hu (fun _ h => hsub (hm h).1)
    (fun s hs => (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s
      (hz s hs)) ht)

/-- For uniformly converging trajectories, the actual constructed Jacobi
maps converge uniformly, with no hypothesis about flow differentiability. -/
theorem tendstoUniformlyOn_graphVariation
    (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U) (hL : IsCompact L)
    (hu : ContDiffOn ℝ 2 u U)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) l K)
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) U)
    (hC : 1 ≤ C) (hB : GraphBounds C K L u) (hBi : ∀ i, GraphBounds C K L (f i))
    (hT : 0 ≤ T)
    (ha : ∀ i, MapsTo (Function.uncurry (a i)) (S ×ˢ I) (K ×ˢ L))
    (hb : MapsTo (Function.uncurry b) (S ×ˢ I) (K ×ˢ L))
    (hz : TendstoUniformlyOn (fun i => Function.uncurry (a i)) (Function.uncurry b) l (S ×ˢ I))
    (hP : ∀ i, ∀ x ∈ S, IsGraphParallel (f i) (a i x) (P i x) T)
    (hQ : ∀ x ∈ S, IsGraphParallel u (b x) (Q x) T)
    (hza : ∀ i, ∀ x ∈ S, IsIntegralCurveOn (a i x) (fun _ => graphSpray (f i)) I)
    (hzb : ∀ x ∈ S, IsIntegralCurveOn (b x) (fun _ => graphSpray u) I)
    (hZ : ∀ i, ∀ x ∈ S, IsGraphJacobi (f i) (a i x) (P i x) (Z i x) T)
    (hJ : ∀ x ∈ S, IsGraphJacobi u (b x) (Q x) (J x) T) :
    TendstoUniformlyOn
      (fun i p => graphVariation (f i) (a i p.2) (P i p.2) (Z i p.2) p.1)
      (fun p => graphVariation u (b p.2) (Q p.2) (J p.2) p.1) l (I ×ˢ S) := by
  obtain ⟨hA, hi, hout⟩ :=
    tendstoUniformlyOn_graphFrameData ho hk hsub hL hu h1 h2 hT ha hb hz hP hQ
      (fun x hx t ht => (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
        (hzb x hx t ht))
  have hC₀ := zero_le_one.trans hC
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hT, hT⟩
  have hi₀ : TendstoUniformlyOn (fun i x => Z i x 0) (fun x => J x 0) l S := by
    have h := (hi.comp (fun x => (x, (0 : ℝ)))).mono
      (show S ⊆ _ from fun _ hx => ⟨hx, h0⟩)
    exact (h.congr_right (fun x hx => (hJ x hx).1.symm)).congr
      (Eventually.of_forall fun i x hx => (hZ i x hx).1.symm)
  have hBi' (i : ι) (x : Phase) (hx : x ∈ S) (t : ℝ) (ht : t ∈ I) :=
    let hm : MapsTo (a i x) I (K ×ˢ L) := fun s hs => ha i (x := (x, s)) ⟨hx, hs⟩
    graph_variation_bounds hC (hBi i) hm
      (frame_norm_of_curve ho (hf i) hsub (hza i x hx) hm (hP i x hx)) (hZ i x hx) ht
  have hB' (x : Phase) (hx : x ∈ S) (t : ℝ) (ht : t ∈ I) :=
    let hm : MapsTo (b x) I (K ×ˢ L) := fun s hs => hb (x := (x, s)) ⟨hx, hs⟩
    graph_variation_bounds hC hB hm
      (frame_norm_of_curve ho hu hsub (hzb x hx) hm (hQ x hx)) (hJ x hx) ht
  refine tendstoUniformlyOn_of_jacobi_coordinates
    (Z := fun i p t => Z i p.1 t p.2) (J := fun p t => J p.1 t p.2)
    (D := fun i t x => graphVariation (f i) (a i x) (P i x) (Z i x) t)
    (L := fun t x => graphVariation u (b x) (Q x) (J x) t)
    (Q := fun i t x => graphFromFrame (f i) (a i x t) (P i x t))
    (R := fun t x => graphFromFrame u (b x t) (Q x t))
    (mul_nonneg hC₀ (Real.exp_pos (C * T)).le) hC₀
    (fun i t ht x hx => (hBi' i x hx t ht).2.1)
    (fun t ht x hx => (hB' x hx t ht).2.2.2.1)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    ((hout.comp Prod.swap).mono (fun _ h => ⟨h.2, h.1⟩)) ?_
  refine tendstoUniformlyOn_jacobi_pair (P := Phase × Phase) (S := S ×ˢ sphere (0 : Phase) 1) (T := T)
    (A := fun i p t => graphCurvatureMatrix (f i) (a i p.1 t) (P i p.1 t))
    (B := fun p t => graphCurvatureMatrix u (b p.1 t) (Q p.1 t))
    (X := fun i p t => (Z i p.1 t p.2).1) (Y := fun i p t => (Z i p.1 t p.2).2)
    (U := fun p t => (J p.1 t p.2).1) (V := fun p t => (J p.1 t p.2).2) hC hC₀
    (fun i p hp t ht => (hBi' i p.1 hp.1 t ht).1)
    (fun p hp t ht => (hB' p.1 hp.1 t ht).1)
    (fun i p hp => (hZ i p.1 hp.1).2.1 p.2) (fun i p hp => (hZ i p.1 hp.1).2.2 p.2)
    (fun p hp => (hJ p.1 hp.1).2.1 p.2) (fun p hp => (hJ p.1 hp.1).2.2 p.2) ?_
    (graph_uniform_unit_vectors hi₀) ?_
  · intro p hp
    exact (hB' p.1 hp.1 0 h0).2.2.1 p.2
      (by simpa only [mem_sphere, dist_zero_right] using hp.2)
  · exact (hA.comp (fun q : (Phase × Phase) × ℝ => (q.1.1, q.2))).mono fun _ h => ⟨h.1.1, h.2⟩

end RemovableSingularityLean.LocalGeometry
