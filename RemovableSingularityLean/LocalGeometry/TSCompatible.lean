/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSSection
public import RemovableSingularityLean.LocalGeometry.TSCore
import RemovableSingularityLean.LocalGeometry.TSDomain

/-!
# Compatible signs in the punctured three-ball

§2. Choose a point in the fiber over the overlap of the two
slit balls. The lift with that initial value is a continuous global
section. In local coordinates this is the desired choice of signs.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

/-- Every locally constant two-valued transition system on the
punctured ball admits compatible signs. -/
theorem ts_compatible (V : P₀ → Set P₀) (ho : ∀ i, IsOpen (V i))
    (hm : ∀ x, x ∈ V x) (τ : P₀ → P₀ → P₀ → Bool)
    (hself : ∀ i x, x ∈ V i → τ i i x = false)
    (hloc : ∀ i j x, x ∈ V i → x ∈ V j → ∀ᶠ y in 𝓝 x, τ i j y = τ i j x)
    (htri : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k →
      τ i k x = (τ i j x ^^ τ j k x)) :
    ∃ d : P₀ → Bool, ∀ x, ∀ᶠ y in 𝓝 x, (d y ^^ τ y x y) = d x := by
  let Z := tsCore V ho hm τ hself hloc htri
  have hp : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := Bool) (E := Z.Fiber)
  have he : Function.Surjective Z.proj := fun x => ⟨⟨x,false⟩, rfl⟩
  obtain ⟨V₁,V₂,a,b,h₁,h₂,_,_,hs₁,hs₂,hc,hu⟩ := ts_domain
  obtain ⟨s,hs,h⟩ := ts_section hp he h₁ h₂ hs₁ hs₂ hc hu
  exact ts_section_bits (τ := τ) Z (fun _ => rfl) (fun _ _ _ _ => rfl) s hs h

end RemovableSingularityLean.LocalGeometry
