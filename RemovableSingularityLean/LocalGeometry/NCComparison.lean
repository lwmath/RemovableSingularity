/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteFlowEnergy

/-!
# Comparing two initial velocities

§2. Use differences of actual localized energy functions.
The second derivative is witnessed by first derivatives near zero.
Equal normal components are expressed without choosing an orientation,
using the kernel of a regular local equation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle RemovalCriteria
open scoped Bundle Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W U : Set N}
  {X Y : (x : N) → TangentSpace I₃ x} {a b : ℝ → ℝ}

/-- Genuine second derivative of an energy germ. -/
@[expose] def ncSecond (a : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt a (d t) t) ∧ HasDerivAt d q 0

/-- Equality in the normal line at every surface point in a window. -/
@[expose] def ncSameNormal (S W : Set N) (X Y : (x : N) → TangentSpace I₃ x) : Prop :=
  ∀ x ∈ S ∩ W, ∃ f : N → ℝ, defines_surface_at 2 f S x ∧
    mfderiv I₃ I₁ f x (Y x - X x) = 0

/-- A comparison in a fixed window for arbitrary compactly supported C¹ fields.
Tangentiality of the difference is needed only for the vanishing conclusion. -/
@[expose] def ncComparison (G : (x : N) → TangentSpace I₃ x → ℝ) (S W : Set N) : Prop :=
  ∀ X Y : (x : N) → TangentSpace I₃ x,
    ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)) →
    ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)) →
    closure {x | X x ≠ 0} ⊆ W → closure {x | Y x ≠ 0} ⊆ W →
    ∀ a b : ℝ → ℝ, whiteFlowEnergy G S W X a → whiteFlowEnergy G S W Y b →
      ∃ q, ncSecond (a - b) q ∧ (ncSameNormal S W X Y → q = 0)

theorem ncSecond.congr {q : ℝ} (h : ncSecond a q) (he : b =ᶠ[𝓝 0] a) : ncSecond b q := by
  obtain ⟨d,hd,hd'⟩ := h
  refine ⟨d,?_,hd'⟩
  filter_upwards [hd,he.eventuallyEq_nhds] with _ ht he' using ht.congr_of_eventuallyEq he'

theorem ncSecond.add {q r : ℝ} (h : ncSecond a q) (k : ncSecond b r) :
    ncSecond (a + b) (q + r) := by
  obtain ⟨d,hd,hd'⟩ := h
  obtain ⟨e,he,he'⟩ := k
  refine ⟨d + e,?_,hd'.add he'⟩
  filter_upwards [hd,he] with _ ht hu using ht.add hu

theorem ncSecond.sub {q r : ℝ} (h : ncSecond a q) (k : ncSecond b r) :
    ncSecond (a - b) (q - r) := by
  obtain ⟨d,hd,hd'⟩ := h
  obtain ⟨e,he,he'⟩ := k
  refine ⟨d - e,?_,hd'.sub he'⟩
  filter_upwards [hd,he] with _ ht hu using ht.sub hu

end RemovableSingularityLean.LocalGeometry
