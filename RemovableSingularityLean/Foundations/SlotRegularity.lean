/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.SlotDerivative

/-!
# Joint regularity at every differentiation in H2

§1. Each of the six horizontal terms can be evaluated with
arbitrary differentiable extensions of the four fiber arguments. The
three purely vertical terms already use derivatives in a fixed fiber.
-/

public section

open Bundle FiberBundle CovariantDerivative
open scoped Bundle ContDiff Topology Manifold

namespace RemovableSingularityLean

open LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => T x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]
    {G : (x : N) → T x → ℝ} {x : N} {ν : T x}

local notation "A" => (T x × (Fin 3 → T x))

/-- In the trivialization used by `horizontal`, the inputs to all nine H2
derivatives have the joint regularity remaining after the inner derivatives. -/
theorem mixed_inputs_contMDiffAt
    (h : ∀ (x : N) (v : T x), v ≠ 0 → ContMDiffAt (I₃).tangent I₁ 3
      (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨x, v⟩)
    (hν : ν ≠ 0)
    (w : Fin 3 → T x) :
    let f : SlotFunction N := fun y v _ => G y v
    let C := fun (k : ℕ) (g : SlotFunction N) =>
      ContMDiffAt ((I₃).prod 𝓘(ℝ, A)) I₁ k
        (fun p : N × A => g p.1 (extend E3 p.2.1 p.1) (fun j => extend E3 (p.2.2 j) p.1))
        (x, (ν, w))
    C 3 f ∧
      (∀ i, C 2 (horizontal i f) ∧ C 2 (vertical i f)) ∧
      (∀ i j, C 1 (horizontal i (horizontal j f)) ∧
        C 1 (horizontal i (vertical j f)) ∧ C 1 (vertical i (vertical j f))) := by
  intro f C
  let e := chartAt E3 x
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source E3 x
  have joint {k : ℕ} {g : SlotFunction N}
      (hg : ContDiffOn ℝ k (slotChart e g) (slotChartDomain e)) : C k g :=
    slotChart_joint he hg hx hν w
  have hf : ContDiffOn ℝ (3 : ℕ) (slotChart e f) (slotChartDomain e) :=
    slotChart_base he h
  have hH (i : Fin 3) := slotChart_contDiff_horizontal (k := 2) he i (by decide) hf
  have hV (i : Fin 3) := slotChart_contDiff_vertical (k := 2) he i hf
  exact ⟨joint hf, fun i => ⟨joint (hH i), joint (hV i)⟩, fun i j =>
    ⟨joint (slotChart_contDiff_horizontal (k := 1) he i (by decide) (hH j)),
      joint (slotChart_contDiff_horizontal (k := 1) he i (by decide) (hV j)),
      joint (slotChart_contDiff_vertical (k := 1) he i (hV j))⟩⟩

/-- At any nonzero normal, one can replace the prescribed extensions at
every horizontal differentiation in H2. The directions are arbitrary. -/
theorem mixed_horizontal_apply_of_extensions
    (h : ∀ (x : N) (v : T x), v ≠ 0 → ContMDiffAt (I₃).tangent I₁ 3
      (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨x, v⟩)
    (hν : ν ≠ 0)
    {w : Fin 3 → T x} {V : (y : N) → T y} {W : Fin 3 → (y : N) → T y}
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) x) (hV₀ : V x = ν)
    (hW : ∀ j, MDifferentiableAt I₃ (I₃).tangent (T% (W j)) x) (hw : ∀ j, W j x = w j)
    (i : Fin 3) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    let f : SlotFunction N := fun y v _ => G y v
    let P := fun g : SlotFunction N => horizontal i g x ν w =
      mvfderiv I₃ (fun y => g y (V y) (fun j => W j y)) x (w i) -
        fderiv ℝ (fun q : A => g x q.1 q.2) (ν, w)
          (leviCivitaConnection I₃ N V x (w i), fun j => leviCivitaConnection I₃ N (W j) x (w i))
    P f ∧ (∀ j, P (horizontal j f) ∧ P (vertical j f)) ∧
      (∀ j k, P (horizontal j (horizontal k f)) ∧
        P (horizontal j (vertical k f)) ∧ P (vertical j (vertical k f))) := by
  intro f P
  have hext {g : SlotFunction N} {k : ℕ} (hk : k ≠ 0)
      (hg : ContMDiffAt ((I₃).prod 𝓘(ℝ, A)) I₁ k
        (fun p : N × A => g p.1 (extend E3 p.2.1 p.1) (fun j => extend E3 (p.2.2 j) p.1))
        (x, (ν, w))) : P g :=
    horizontal_apply_of_extensions i hV hV₀ hW hw (hg.mdifferentiableAt (by exact_mod_cast hk))
  obtain ⟨hf, h₁, h₂⟩ := mixed_inputs_contMDiffAt h hν w
  exact ⟨hext (by decide) hf,
    fun j => ⟨hext (by decide) (h₁ j).1, hext (by decide) (h₁ j).2⟩,
    fun j k => ⟨hext (by decide) (h₂ j k).1, hext (by decide) (h₂ j k).2.1,
      hext (by decide) (h₂ j k).2.2⟩⟩

end RemovableSingularityLean
