/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.Covering.Basic

/-!
# Two local sides as the fiber of a covering

§2. A change of regular equation either preserves or exchanges
the two sides. Locally constant transition bits satisfying the overlap
law define a covering over the ambient domain. A section makes the
choice of signs locally compatible in every preferred chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology


variable {B : Type*} [TopologicalSpace B]

/-- Package the transition bits in the standard bundle construction. -/
@[expose] noncomputable def tsCore (V : B → Set B) (ho : ∀ i, IsOpen (V i))
    (hm : ∀ x, x ∈ V x) (τ : B → B → B → Bool)
    (hself : ∀ i x, x ∈ V i → τ i i x = false)
    (hloc : ∀ i j x, x ∈ V i → x ∈ V j → ∀ᶠ y in 𝓝 x, τ i j y = τ i j x)
    (htri : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k →
      τ i k x = (τ i j x ^^ τ j k x)) :
    FiberBundleCore B B Bool where
  baseSet := V
  isOpen_baseSet := ho
  indexAt := id
  mem_baseSet_at := hm
  coordChange i j x s := s ^^ τ i j x
  coordChange_self i x hx s := by rw [hself _ _ hx, Bool.xor_false]
  continuousOn_coordChange i j := by
    rintro ⟨x,s⟩ hx
    have hc : ContinuousAt (fun z : B × Bool => z.2 ^^ τ i j x) (x,s) :=
      (continuous_of_discreteTopology (f := fun b : Bool => b ^^ τ i j x)).continuousAt.comp
        continuousAt_snd
    apply ContinuousAt.continuousWithinAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (hloc i j x hx.1.1 hx.1.2)] with z hz
    exact congrArg (fun t => z.2 ^^ t) hz
  coordChange_comp i j k x hx s := by
    rw [Bool.xor_assoc, ← htri i j k x hx.1.1 hx.1.2 hx.2]

/-- A section of a two-sheeted covering encodes compatible signs.
In each local trivialization its second coordinate is locally constant. -/
theorem ts_section_bits {τ : B → B → B → Bool}
    (Z : FiberBundleCore B B Bool) (hind : ∀ x, Z.indexAt x = x)
    (hchange : ∀ i j x s, Z.coordChange i j x s = (s ^^ τ i j x))
    (s : B → Z.TotalSpace) (hs : Continuous s) (hp : ∀ x, Z.proj (s x) = x) :
    ∃ d : B → Bool, ∀ x, ∀ᶠ y in 𝓝 x, (d y ^^ τ y x y) = d x := by
  let d : B → Bool := fun x => (s x).2
  refine ⟨d, fun x => ?_⟩
  have hx : s x ∈ (Z.localTriv x).source := by
    rw [Z.mem_localTriv_source, ← Z.baseSet_at]
    change Z.proj (s x) ∈ Z.baseSet x
    rw [hp]
    simpa only [hind] using Z.mem_baseSet_at x
  have hc : ContinuousAt (fun y => (Z.localTriv x (s y)).2) x :=
    ((Z.localTriv x).toOpenPartialHomeomorph.continuousAt hx).comp hs.continuousAt |>.snd
  have he (y) : (Z.localTriv x (s y)).2 = (d y ^^ τ y x y) := by
    change Z.coordChange (Z.indexAt (Z.proj (s y))) x (Z.proj (s y)) (d y) = _
    rw [hp, hind, hchange]
  have hid : (Z.localTriv x (s x)).2 = d x := by
    change Z.coordChange (Z.indexAt (Z.proj (s x))) x (Z.proj (s x)) (d x) = _
    rw [hp, hind]
    exact Z.coordChange_self _ _ (by simpa only [hind] using Z.mem_baseSet_at x) _
  have hn := hc (isOpen_discrete {d x} |>.mem_nhds (show (Z.localTriv x (s x)).2 ∈ {d x} from hid))
  exact Eventually.mono hn fun y hy => (he y).symm.trans hy

end RemovableSingularityLean.LocalGeometry
