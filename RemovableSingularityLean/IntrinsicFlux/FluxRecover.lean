/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxProfiles
import RemovableSingularityLean.IntrinsicFlux.FluxFiber
import RemovableSingularityLean.IntrinsicFlux.FluxSeam
import RemovableSingularityLean.IntrinsicFlux.FluxLabel
import Mathlib.Tactic.Linarith

/-!
# Recovering radial time near a single incoming direction

§5. At a fixed time with a single arriving velocity
the endpoint determines the angle up to the seam. Compactness then
recovers the chosen inverse time for all nearby rays whose length
is given by a continuous local branch.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real
local notation "Q" => ℝ × ℝ

theorem flux_recover {S U : Set E3} {p a b : E3} {d δ t θ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ φ, A (0,φ) = (p,rayDirection a b φ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (ht : t ∈ Ioo 0 (2*d)) (hθ : θ ∈ Ioc (-π) π)
    {u : E3 → ℝ} {l : ℝ} (hu : ContinuousAt u (A (t,θ)).1)
    (he : u (A (t,θ)).1 = l + t)
    (hvel : ∀ φ, (A (t,φ)).1 = (A (t,θ)).1 → (A (t,φ)).2 = (A (t,θ)).2)
    (hreg : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
        (∀ᶠ w in 𝓝 q, G (A w).1 = w) ∧ ContDiffAt ℝ 2 (fun y => (G y).1) (A q).1 ∧
        ∀ᶠ y in 𝓝[S] (A q).1, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y ∧
          gapBaseGradient S (fun z => (G z).1) y = (A (G y)).2) :
    let x := (A (t,θ)).1
    ∃ G : E3 → Q, G x = (t,θ) ∧ ContDiffAt ℝ 1 G x ∧
      (∀ᶠ w in 𝓝 (t,θ), G (A w).1 = w) ∧ ContDiffAt ℝ 2 (fun y => (G y).1) x ∧
      (∀ᶠ y in 𝓝[S] x, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y ∧
        gapBaseGradient S (fun z => (G z).1) y = (A (G y)).2) ∧
      ∀ᶠ y in 𝓝 x, ∀ w ∈ Icc 0 (3*d/2) ×ˢ Icc (-π) π,
        (A w).1 = y → u y = l + w.1 → (G y).1 = w.1 := by
  intro x
  choose! G hg using hreg
  obtain ⟨hg₀,hc,hi,hr,hy⟩ := hg (t,θ) ht
  refine ⟨G (t,θ),hg₀,hc,hi,hr,hy,?_⟩
  let L := Icc 0 (3*d/2) ×ˢ Icc (-π) π
  let X := fun w => (A w).1
  let N := {w : Q | u (X w) = l + w.1 → (G (t,θ) (X w)).1 = w.1}
  have hd : 0 < d := by linarith only [ht.1,ht.2]
  have hc' (w) (h : w ∈ L) : ContinuousAt X w :=
    (hA w.1 ⟨(neg_lt_zero.mpr hδ).trans_le h.1.1,by linarith only [hd,h.1.2]⟩
      w.2).2.fst.continuousAt
  have hn (w) (h : w ∈ L) (hx : X w = x) : N ∈ 𝓝 w := by
    by_cases hw : w.1 = t
    · have hwt : w.1 ∈ Ioo 0 (2*d) := hw.symm ▸ ht
      obtain ⟨hrep,hnear⟩ := flux_seam (G := G) (q := w) hs hp ho hδ hA h0 hwt
        (hg (fluxRep w) hwt).2.2.1
      have hw' : w = (t,w.2) := Prod.ext hw rfl
      have hv : A w = A (t,θ) := by
        change (A w).1 = (A (t,θ)).1 at hx
        rw [hw'] at hx ⊢
        exact Prod.ext hx (hvel _ hx)
      have hl := flux_label (q := fluxRep w) (w := (t,θ)) hs hp ho hδ hA h0 hinj
        (flux_rep_angle h.2) hθ hwt hw (hrep.trans hv)
      rw [hl] at hnear
      exact hnear.mono fun _ hw _ => hw
    have hu' : ContinuousAt u (X w) := by rw [hx]; exact hu
    have hne : u (X w) ≠ l + w.1 := by rw [hx]; exact fun h => hw (add_left_cancel (h.symm.trans he))
    have hcont : ContinuousAt (fun z : Q => u (X z) - (l + z.1)) w :=
      (hu'.comp (hc' w h)).sub (continuousAt_const.add continuousAt_fst)
    exact (hcont.eventually_ne (sub_ne_zero.mpr hne)).mono fun _ hn h =>
      (hn (sub_eq_zero.mpr h)).elim
  obtain ⟨C,_,_,hcov⟩ := flux_fiber (B := fun _ => N) (isCompact_Icc.prod isCompact_Icc)
    (fun w h => (hc' w h).continuousWithinAt) hn
  filter_upwards [hcov] with y h w hw he hu
  obtain ⟨_,_,hn⟩ := h w hw he
  subst y
  exact hn hu

end RemovableSingularityLean.IntrinsicFlux
