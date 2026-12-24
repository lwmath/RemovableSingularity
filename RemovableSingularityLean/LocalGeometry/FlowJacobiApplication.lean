/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowJoint
public import RemovableSingularityLean.LocalGeometry.FlowFrame

/-!
# Flow regularity from Jacobi systems in parallel frames

§2. Given the approximating flows and their representation
in parallel coordinates, derive the spatial derivative bound and its
uniform limit from the curvature operators, initial data and frame maps.
Use the larger controlled set for the derivative bound and the smaller
open set for convergence. All frame and ODE hypotheses are explicit.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} [l.NeBot]
  {V : E → E} {W : ι → E → E} {Φ : ι → ℝ → E → E} {K U : Set E} {T b C m : ℝ}

local notation "I" => Icc (-T) T

/-- A common compact region, smooth local flows and convergence of the
geometric data suffice. The limiting differential maps each initial
variation to its Jacobi pair in terminal coordinates. -/
theorem exists_flow_of_jacobi_systems
    (hC : 0 ≤ C) (hT : 0 < T) (hK : IsCompact K) (hV : ContinuousOn V K)
    (hlim : TendstoUniformlyOn W V l K)
    (h0 : ∀ i, ∀ x ∈ K, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ K, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ I, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ I, ∀ x ∈ K,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hU : IsOpen U) (hsub : U ⊆ K)
    (hz : ∀ i, ∀ x ∈ U, IsIntegralCurveOn (fun s => Φ i s x) (fun _ => W i) I)
    (hk : ∀ i, ∀ x ∈ U, MapsTo (fun s => Φ i s x) I K)
    (hs : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (Φ i)) (Ioo (-T) T ×ˢ U))
    {A : ι → E → ℝ → F →L[ℝ] F} {B : E → ℝ → F →L[ℝ] F}
    {X Y : ι → E → ℝ → E →L[ℝ] F} {P R : E → ℝ → E →L[ℝ] F}
    {Q : ι → ℝ → E → (F × F) →L[ℝ] E} {L : ℝ → E → (F × F) →L[ℝ] E}
    (hm : 1 ≤ m) (hb : 0 ≤ b)
    (hA : ∀ i, ∀ x ∈ K, ∀ s ∈ I, ‖A i x s‖ ≤ m)
    (hB : ∀ x ∈ U, ∀ s ∈ I, ‖B x s‖ ≤ m)
    (hQ : ∀ i, ∀ s ∈ I, ∀ x ∈ K, ‖Q i s x‖ ≤ C)
    (hx : ∀ i, ∀ x ∈ K, ∀ v : E, ‖v‖ = 1 → ∀ s ∈ I,
      HasDerivAt (fun r => X i x r v) (Y i x s v) s)
    (hy : ∀ i, ∀ x ∈ K, ∀ v : E, ‖v‖ = 1 → ∀ s ∈ I,
      HasDerivAt (fun r => Y i x r v) (-(A i x s) (X i x s v)) s)
    (hp : ∀ x ∈ U, ∀ v : E, ‖v‖ = 1 → ∀ s ∈ I,
      HasDerivAt (fun r => P x r v) (R x s v) s)
    (hr : ∀ x ∈ U, ∀ v : E, ‖v‖ = 1 → ∀ s ∈ I,
      HasDerivAt (fun r => R x r v) (-(B x s) (P x s v)) s)
    (hi : ∀ i, ∀ x ∈ K, ∀ v : E, ‖v‖ = 1 → ‖(X i x 0 v, Y i x 0 v)‖ ≤ b)
    (hj : ∀ x ∈ U, ∀ v : E, ‖v‖ = 1 → ‖(P x 0 v, R x 0 v)‖ ≤ b)
    (hrep : ∀ i, ∀ t ∈ I, ∀ x ∈ K, ∀ v : E, ‖v‖ = 1 →
      fderiv ℝ (Φ i t) x v = Q i t x (X i x t v, Y i x t v))
    (hinit : TendstoUniformlyOn (fun i (p : E × E) => (X i p.1 0 p.2, Y i p.1 0 p.2))
      (fun p => (P p.1 0 p.2, R p.1 0 p.2)) l (U ×ˢ sphere (0 : E) 1))
    (hcurv : TendstoUniformlyOn (fun i (q : E × ℝ) => A i q.1 q.2)
      (fun q => B q.1 q.2) l (U ×ˢ I))
    (hframe : TendstoUniformlyOn (fun i => Function.uncurry (Q i)) (Function.uncurry L) l
      (I ×ˢ U)) :
    let D := fun t x => (L t x).comp ((P x t).prod (R x t))
    ∃ Ψ : ℝ → E → E, (∀ x ∈ U, Ψ 0 x = x) ∧
      (∀ x ∈ U, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) I) ∧
      (∀ x ∈ U, MapsTo (fun s => Ψ s x) I K) ∧
      TendstoUniformlyOn (fun i => Function.uncurry (Φ i)) (Function.uncurry Ψ) l
        (I ×ˢ U) ∧
      (∀ t ∈ Ioo (-T) T, ∀ x ∈ U, HasFDerivAt (Ψ t) (D t x) x) ∧
      ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ioo (-T) T ×ˢ U) := by
  intro D
  let M := b * Real.exp (m * T)
  have hM : 0 ≤ M := mul_nonneg hb (Real.exp_pos _).le
  have hbound (i : ι) (t : ℝ) (ht : t ∈ I) (x : E) (hxK : x ∈ K) :
      ‖fderiv ℝ (Φ i t) x‖ ≤ C * M := by
    refine norm_le_of_jacobi_coordinates hm hb hC ht (hQ i t ht x hxK) (hA i x hxK) ?_
    intro v hv
    exact ⟨_, _, hx i x hxK v hv, hy i x hxK v hv, hi i x hxK v hv, hrep i t ht x hxK v hv⟩
  refine exists_contDiffOn_flow_of_uniform_approximation (D := D) (mul_nonneg hC hM) hT hK hV
    hlim h0 hW hlaw hd hbound hU hsub hz hk hs ?_
  let Z := fun i (p : E × E) t => (X i p.1 t p.2, Y i p.1 t p.2)
  let J := fun (p : E × E) t => (P p.1 t p.2, R p.1 t p.2)
  have hunit {v : E} (hv : v ∈ sphere (0 : E) 1) : ‖v‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hv
  refine tendstoUniformlyOn_of_jacobi_coordinates (Z := Z) (J := J)
    (D := fun i t => fderiv ℝ (Φ i t)) (L := D) hM hC
    (fun i t ht x hxU => hQ i t ht x (hsub hxU)) ?_
    (fun i t ht x hxU => hrep i t ht x (hsub hxU)) (fun _ _ _ _ _ _ => rfl) hframe ?_
  · intro t ht x hxU v hv
    exact (norm_jacobi_pair_le hm (hB x hxU) (hp x hxU v hv) (hr x hxU v hv)
      (hj x hxU v hv) ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (zero_le_one.trans hm))) hb)
  · refine tendstoUniformlyOn_jacobi_pair (P := E × E) (S := U ×ˢ sphere (0 : E) 1) (l := l) (T := T)
      (A := fun i p => A i p.1) (B := fun p => B p.1)
      (X := fun i p t => X i p.1 t p.2) (Y := fun i p t => Y i p.1 t p.2)
      (U := fun p t => P p.1 t p.2) (V := fun p t => R p.1 t p.2) hm hb
      (fun i p h => hA i p.1 (hsub h.1)) (fun p h => hB p.1 h.1)
      (fun i p h => hx i p.1 (hsub h.1) p.2 (hunit h.2))
      (fun i p h => hy i p.1 (hsub h.1) p.2 (hunit h.2))
      (fun p h => hp p.1 h.1 p.2 (hunit h.2))
      (fun p h => hr p.1 h.1 p.2 (hunit h.2))
      (fun p h => hj p.1 h.1 p.2 (hunit h.2)) hinit ?_
    exact (hcurv.comp (fun q : (E × E) × ℝ => (q.1.1, q.2))).mono fun _ h => ⟨h.1.1, h.2⟩

end RemovableSingularityLean.LocalGeometry
