/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLocalFields
import RemovableSingularityLean.Weights.BandTailLimit
import RemovableSingularityLean.Weights.BandJumpLimit

/-!
# Continuity of the interior and boundary terms at fixed bias

§6. No differentiability or continuity is needed for
the central label in the logarithmic height field.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] {x : X} {r m : ℝ → X → ℝ} {V D : ℝ → X → E}

theorem band_field_limit [CompleteSpace E] (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z)
    (hx : i ∈ s) (hr : ∀ᶠ z in 𝓝 x, r i z = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y x) (hc : ∀ y ∈ s, ContinuousAt (r y) x)
    (hinj : Set.InjOn (fun y => r y x) s) (hT : ∀ y ∈ s, r y x ≠ T)
    (hmc : ∀ y ∈ s, ContinuousAt (m y) x) (hv : ∀ y ∈ s, ContinuousAt (V y) x)
    (hd : ∀ y ∈ s, y ≠ i → ContinuousAt (D y) x) :
    ContinuousAt (fun z =>
      bandInterior k θ s (fun y => r y z) (fun y => m y z) T (fun y => V y z)) x ∧
    ContinuousAt (fun z =>
      bandBoundary k θ s i (fun y => r y z) (fun y => m y z) T (fun y => D y z)) x := by
  let A := s.filter fun y => y ≠ i ∧ r y x < T
  let P := fun y => s.filter fun a => r a x < r y x
  let F := fun y z => bandTailField k θ (insert y (P y)) m (r y) T V z -
    bandTailField k θ (P y) m (r y) T V z
  let G := fun y z => bandJump k θ (∑ b ∈ P y, m b z) (m y z) (r y z) • D y z
  have he (y) (hy : y ∈ A) : ContinuousAt (F y) x ∧ ContinuousAt (G y) x := by
    obtain ⟨hy',hne,hlt⟩ := mem_filter.mp hy
    have hr' := hp y hy' hne
    have hmem : i ∈ P y := mem_filter.mpr ⟨hx,hr.self_of_nhds.trans_lt hr'⟩
    have hsub : P y ⊆ s := filter_subset _ _
    have ht' (U : Finset ℝ) (hu : U ⊆ s) (h : i ∈ U) :
        ContinuousAt (bandTailField k θ U m (r y) T V) x :=
      band_tail_limit hk hint ht hθ (hc y hy') hr' hlt (m := m) (V := V)
        (fun b hb => hm.self_of_nhds b (hu hb)) (fun b hb => hmc b (hu hb))
        (fun b hb => hv b (hu hb)) ⟨i,h⟩
    exact ⟨(ht' _ (insert_subset hy' hsub) (mem_insert_of_mem hmem)).sub (ht' _ hsub hmem),
      band_jump_limit hint hθ (hc y hy') hr' (hmc y hy') (hm.self_of_nhds y hy') (m := m)
        (fun b hb => hm.self_of_nhds b (hsub hb)) (fun b hb => hmc b (hsub hb))
        (hd y hy' hne) ⟨i,hmem⟩⟩
  have hF : ContinuousAt (fun z => ∑ y ∈ A, F y z) x :=
    tendsto_finsetSum (f := F) (a := fun y => F y x) A (fun y h => (he y h).1)
  have hG : ContinuousAt (fun z => ∑ y ∈ A, G y z) x :=
    tendsto_finsetSum (f := G) (a := fun y => G y x) A (fun y h => (he y h).2)
  have h := band_local_fields hk hint hs hone hθ ht hm hx hr hp hc hinj hT V D
  have h₀ := band_center_limit (θ := θ) hint ht hm.self_of_nhds hmc hv hx
  exact ⟨(h₀.add hF).congr (h.mono fun _ hz => hz.1.symm),
    hG.congr (h.mono fun _ hz => hz.2.symm)⟩

end RemovableSingularityLean.Weights
