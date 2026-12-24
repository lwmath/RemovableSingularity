/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.SlotDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multilinearity of the nine H2 terms

§1. In a chart the connection correction transports each
direction by the same linear map. Differentiate the multilinear identities
along this transport and use linearity in the new differentiation direction.
-/

public section

open Bundle Filter Function Set
open scoped Bundle ContDiff Topology Manifold

namespace RemovableSingularityLean

open LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃
local notation "W" => (Fin 3 → E3)
local notation "Args" => (E3 × E3 × W)

private structure Slots (s : Finset (Fin 3)) (F : W → ℝ) : Prop where
  congr : ∀ w w', (∀ i ∈ s, w i = w' i) → F w = F w'
  linear : ∀ i ∈ s, ∀ w (a b : ℝ) (u v : E3),
    F (update w i (a • u + b • v)) = a • F (update w i u) + b • F (update w i v)

variable {s : Finset (Fin 3)} {F : W → ℝ}

private theorem Slots.comp (h : Slots s F) (L : E3 →L[ℝ] E3) :
    Slots s (fun w => F (L ∘ w)) := by
  refine ⟨fun w w' hw => h.congr _ _ fun i hi => congrArg L (hw i hi), ?_⟩
  intro i hi w a b u v
  simp only [comp_update, map_add, map_smul]
  exact h.linear i hi _ a b _ _

private theorem Slots.derivative {f : ℝ → W → ℝ}
    (h : ∀ᶠ t in 𝓝 0, Slots s (f t))
    (hd : ∀ w, HasDerivAt (fun t => f t w) (F w) 0) : Slots s F := by
  constructor
  · intro w w' hw
    exact (hd w).unique ((hd w').congr_of_eventuallyEq (h.mono fun _ ht => ht.congr w w' hw))
  · intro i hi w a b u v
    exact (hd _).unique (((hd (update w i u)).const_smul a |>.add
      ((hd (update w i v)).const_smul b)).congr_of_eventuallyEq
        (h.mono fun _ ht => ht.linear i hi w a b u v))

private theorem Slots.add_direction {D : E3 → W → ℝ} {i : Fin 3} (hi : i ∉ s)
    (h : ∀ v, Slots s (D v))
    (hl : ∀ w (a b : ℝ) (u v : E3), D (a • u + b • v) w = a • D u w + b • D v w) :
    Slots (insert i s) (fun w => D (w i) w) := by
  constructor
  · intro w w' hw
    rw [hw i (Finset.mem_insert_self _ _)]
    exact (h _).congr _ _ fun j hj => hw j (Finset.mem_insert_of_mem hj)
  · intro j hj w a b u v
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      have he (z u : E3) : D z (update w i u) = D z w :=
        (h z).congr _ _ fun k hk => update_of_ne (show k ≠ i from fun he => hi (he ▸ hk)) _ _
      simp only [update_self, he]
      exact hl w a b u v
    · have hij : i ≠ j := fun he => hi (he ▸ hj)
      simp only [update_of_ne hij]
      exact (h _).linear j hj w a b u v

private theorem Slots.package (h : Slots s F) (hc : Continuous F)
    {r : ℕ} (j : Fin r → Fin 3) (hj : Injective j)
    (hs : ∀ i, i ∈ s ↔ ∃ k, j k = i) :
    ∃ L : ContinuousMultilinearMap ℝ (fun _ : Fin r => E3) ℝ, ∀ w, F w = L (w ∘ j) := by
  have he : Continuous (fun w : Fin r → E3 => extend j w (0 : W)) := by
    refine continuous_pi fun i => ?_
    by_cases hi : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := hi
      simp only [hj.extend_apply]
      exact continuous_apply _
    · simp only [extend_apply' _ _ _ hi]
      exact continuous_const
  have hj' (k : Fin r) : j k ∈ s := (hs _).mpr ⟨k, rfl⟩
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin r => E3) ℝ := {
    toFun := fun w => F (extend j w 0)
    map_update_add' := by
      intro _ w i u v
      simp only [hj.extend_update]
      simpa only [one_smul] using h.linear _ (hj' i) (extend j w 0) 1 1 u v
    map_update_smul' := by
      intro _ w i a u
      simp only [hj.extend_update]
      simpa only [zero_smul, add_zero, RingHom.id_apply] using
        h.linear _ (hj' i) (extend j w 0) a 0 u u
    cont := hc.comp he }
  refine ⟨L, fun w => h.congr _ (extend j (w ∘ j) 0) ?_⟩
  intro i hi
  obtain ⟨k, rfl⟩ := (hs _).mp hi
  exact (hj.extend_apply (w ∘ j) 0 k).symm

variable {N : Type*} [EMetricSpace N] {e : OpenPartialHomeomorph N E3} {k : ℕ}

private theorem Slots.step {g : Args → ℝ} {i : Fin 3} (hi : i ∉ s)
    (hg : ContDiffOn ℝ (k + 1 : ℕ) g (slotChartDomain e))
    (hf : ∀ y ∈ e.target, ∀ n : E3, n ≠ 0 → Slots s (fun w => g (y, n, w)))
    {y n : E3} (hy : y ∈ e.target) (hn : n ≠ 0)
    (A B : E3 →L[ℝ] E3) (C : E3 →L[ℝ] E3 →L[ℝ] E3) :
    Slots (insert i s) (fun w => fderiv ℝ g (y, n, w)
      (A (w i), B (w i), fun j => C (w i) (w j))) := by
  let d (v : E3) (w : W) : Args := (A v, B v, fun j => C v (w j))
  refine Slots.add_direction (D := fun v w => fderiv ℝ g (y, n, w) (d v w)) hi ?_ ?_
  · intro v
    let P (t : ℝ) (w : W) := g ((y, n, w) + t • d v w)
    apply Slots.derivative (f := P)
    · have h₁ : ∀ᶠ t : ℝ in 𝓝 0, y + t • A v ∈ e.target :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (e.open_target.mem_nhds (by simpa using hy))
      have h₂ : ∀ᶠ t : ℝ in 𝓝 0, n + t • B v ≠ 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (isOpen_compl_singleton.mem_nhds (by simpa using hn))
      filter_upwards [h₁, h₂] with t ht ht'
      exact (hf _ ht _ ht').comp (ContinuousLinearMap.id ℝ E3 + t • C v)
    · intro w
      have hp : (y, n, w) ∈ slotChartDomain e := ⟨hy, hn, mem_univ _⟩
      have h := (hg.contDiffAt ((slotChartDomain_open e).mem_nhds hp)).differentiableAt
        (by simp)
      have hd : HasDerivAt (fun t : ℝ => (y, n, w) + t • d v w) (d v w) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (d v w)).const_add (y, n, w)
      exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  · intro w a b u v
    have he : d (a • u + b • v) w = a • d u w + b • d v w := by
      simp only [d, map_add, map_smul, Prod.smul_mk, Prod.mk_add_mk,
        add_apply, smul_apply]
      rfl
    rw [he, map_add, map_smul, map_smul]

variable [ChartedSpace E3 N] {g : SlotFunction N}

private structure SlotData (e : OpenPartialHomeomorph N E3) (k : ℕ)
    (s : Finset (Fin 3)) (g : SlotFunction N) : Prop where
  smooth : ContDiffOn ℝ k (slotChart e g) (slotChartDomain e)
  slots : ∀ y ∈ e.target, ∀ n : E3, n ≠ 0 → Slots s (fun w => slotChart e g (y, n, w))

variable {G : (x : N) → T x → ℝ} {x : N} {ν : T x}

private theorem SlotData.package (h : SlotData e k s g)
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hx : x ∈ e.source) (hν : ν ≠ 0)
    {r : ℕ} (j : Fin r → Fin 3) (hj : Injective j)
    (hs : ∀ i, i ∈ s ↔ ∃ k, j k = i) :
    ∃ L : ContinuousMultilinearMap ℝ (fun _ : Fin r => T x) ℝ,
      ∀ w : Fin 3 → T x, g x ν w = L (w ∘ j) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  let A : E3 ≃L[ℝ] T (e.symm y) := hd.symm.mfderiv hy
  have hn : A.symm ν ≠ 0 := fun h => hν (A.symm.injective (h.trans (map_zero _).symm))
  have hc : Continuous (fun w : W => slotChart e g (y, A.symm ν, w)) :=
    h.smooth.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨hy, hn, mem_univ _⟩)
  obtain ⟨L, hL⟩ := (h.slots y hy _ hn).package hc j hj hs
  refine ⟨L.compContinuousLinearMap (fun _ => A.symm.toContinuousLinearMap), fun w => ?_⟩
  refine Eq.trans ?_ (hL (A.symm ∘ w))
  exact congrArg₂ (g _) (A.apply_symm_apply ν).symm
    (funext fun i => (A.apply_symm_apply (w i)).symm)

variable [RiemannianBundle (fun x : N => T x)]

private theorem SlotData.vert (h : SlotData e (k + 1) s g)
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) {i : Fin 3} (hi : i ∉ s) :
    SlotData e k (insert i s) (vertical i g) := by
  refine ⟨slotChart_contDiff_vertical he i h.smooth, ?_⟩
  intro y hy n hn
  have hp (w : W) : (y, n, w) ∈ slotChartDomain e := ⟨hy, hn, mem_univ _⟩
  simp_rw [fun w => slotChart_vertical he i h.smooth (hp w)]
  exact Slots.step hi h.smooth h.slots hy hn 0 (ContinuousLinearMap.id ℝ E3) 0

variable [IsManifold I₃ ∞ N]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]

private theorem SlotData.horiz (h : SlotData e (k + 1) s g)
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hk : k ≤ 3) {i : Fin 3} (hi : i ∉ s) :
    SlotData e k (insert i s) (horizontal i g) := by
  refine ⟨slotChart_contDiff_horizontal he i hk h.smooth, ?_⟩
  intro y hy n hn
  have hp (w : W) : (y, n, w) ∈ slotChartDomain e := ⟨hy, hn, mem_univ _⟩
  simp_rw [fun w => slotChart_horizontal he i h.smooth (hp w)]
  exact Slots.step hi h.smooth h.slots hy hn
    (ContinuousLinearMap.id ℝ E3) (-(chartConnection e y).flip n) (-chartConnection e y)

/-- The nine terms in H2 factor through continuous multilinear maps on
exactly their first one, two or three directions, in manuscript order. -/
theorem mixed_slots_multilinear
    (h : ∀ (x : N) (v : T x), v ≠ 0 → ContMDiffAt (I₃).tangent I₁ 3
      (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨x, v⟩)
    (hν : ν ≠ 0) :
    let f : SlotFunction N := fun y v _ => G y v
    let P := fun (k : ℕ) (g : SlotFunction N) =>
      ∃ L : ContinuousMultilinearMap ℝ (fun _ : Fin k => T x) ℝ,
        ∀ w : Fin 3 → T x, g x ν w = L (fun i => w (Fin.ofNat 3 i.val))
    P 1 (horizontal 0 f) ∧ P 1 (vertical 0 f) ∧
    P 2 (horizontal 0 (horizontal 1 f)) ∧ P 2 (horizontal 0 (vertical 1 f)) ∧
    P 2 (vertical 0 (vertical 1 f)) ∧
    P 3 (horizontal 0 (horizontal 1 (horizontal 2 f))) ∧
    P 3 (horizontal 0 (horizontal 1 (vertical 2 f))) ∧
    P 3 (horizontal 0 (vertical 1 (vertical 2 f))) ∧
    P 3 (vertical 0 (vertical 1 (vertical 2 f))) := by
  intro f P
  let e := chartAt E3 x
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source E3 x
  have hf : SlotData e 3 ∅ f := by
    refine ⟨slotChart_base he h, fun y _ n _ => ⟨fun _ _ _ => rfl, ?_⟩⟩
    simp
  have H {k : ℕ} {s : Finset (Fin 3)} {g : SlotFunction N} (i : Fin 3)
      (hg : SlotData e (k + 1) s g) (hi : i ∉ s := by decide) (hk : k ≤ 3 := by decide) :=
    hg.horiz he hk hi
  have V {k : ℕ} {s : Finset (Fin 3)} {g : SlotFunction N} (i : Fin 3)
      (hg : SlotData e (k + 1) s g) (hi : i ∉ s := by decide) :=
    hg.vert he hi
  have first {g : SlotFunction N} (hg : SlotData e 2 (insert 0 ∅) g) : P 1 g :=
    hg.package he hx hν (fun i : Fin 1 => Fin.ofNat 3 i.val) (by decide) (by decide)
  have second {g : SlotFunction N} (hg : SlotData e 1 (insert 0 (insert 1 ∅)) g) : P 2 g :=
    hg.package he hx hν (fun i : Fin 2 => Fin.ofNat 3 i.val) (by decide) (by decide)
  have third {g : SlotFunction N} (hg : SlotData e 0 (insert 0 (insert 1 (insert 2 ∅))) g) :
      P 3 g :=
    hg.package he hx hν (fun i : Fin 3 => Fin.ofNat 3 i.val) (by decide) (by decide)
  exact ⟨first (H 0 hf), first (V 0 hf),
    second (H 0 (H 1 hf)), second (H 0 (V 1 hf)), second (V 0 (V 1 hf)),
    third (H 0 (H 1 (H 2 hf))), third (H 0 (H 1 (V 2 hf))),
    third (H 0 (V 1 (V 2 hf))), third (V 0 (V 1 (V 2 hf)))⟩

end RemovableSingularityLean
