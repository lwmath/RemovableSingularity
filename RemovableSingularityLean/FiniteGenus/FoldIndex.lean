/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FoldField
public import RemovableSingularityLean.FiniteGenus.IndexWinding
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local winding of an ambient tangent field

§3. Use a regular complex-plane parametrization through
a zero. The same differential carries the entire coordinate field
to the given tangent field in a neighborhood of the zero.
-/

public section

open Set Metric Filter Topology

namespace RemovableSingularityLean.FiniteGenus

/-- Winding in a regular two-dimensional parametrization. The center
and the pushed-forward field are prescribed. The two real directions
of the parameter plane are changed simultaneously in the domain and
the fiber. -/
@[expose] def field_winding (A : Set (E3 × ℝ)) (W : E3 × ℝ → E3 × ℝ)
    (z : E3 × ℝ) (i : ℤ) : Prop :=
  ∃ (θ : ℂ → E3 × ℝ) (P : ℂ → ℂ),
    θ 0 = z ∧ ContDiffAt ℝ 1 θ 0 ∧ Function.Injective (fderiv ℝ θ 0) ∧
    P 0 = 0 ∧ winds_at_zero P i ∧
    ∀ᶠ p in 𝓝 0, θ p ∈ A ∧ fderiv ℝ θ p (P p) = W (θ p)

variable {A : Set (E3 × ℝ)} {W : E3 × ℝ → E3 × ℝ} {i : ℤ}

theorem field_winding_of_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → E3 × ℝ} {P : E → E} {x : E} (b : ℂ ≃L[ℝ] E)
    (hc : ContDiffAt ℝ 1 θ x) (hi : Function.Injective (fderiv ℝ θ x))
    (hz : W (θ x) = 0)
    (hp : ∀ᶠ p in 𝓝 x, θ p ∈ A ∧ fderiv ℝ θ p (P p) = W (θ p))
    (hw : winds_at_zero (fun z => b.symm (P (x + b z))) i) :
    field_winding A W (θ x) i := by
  let T := fun z => x + b z
  have ht : T 0 = x := by simp [T]
  have hd (z) : HasFDerivAt T b.toContinuousLinearMap z :=
    b.toContinuousLinearMap.hasFDerivAt.const_add x
  have he (z) (h : ContDiffAt ℝ 1 θ (T z)) :
      fderiv ℝ (θ ∘ T) z = (fderiv ℝ θ (T z)).comp b.toContinuousLinearMap :=
    (((h.differentiableAt one_ne_zero).hasFDerivAt).comp z (hd z)).fderiv
  have ht' : ContDiff ℝ 1 T := contDiff_const.add b.contDiff
  have hh : ContDiffAt ℝ 1 θ (T 0) := ht.symm ▸ hc
  refine ⟨θ ∘ T, fun z => b.symm (P (x + b z)), congrArg θ ht, hh.comp 0 ht'.contDiffAt,
    ?_, ?_, hw, ?_⟩
  · rw [he 0 hh, ht]
    exact hi.comp b.injective
  · have hzero : P x = 0 := hi (hp.self_of_nhds.2.trans (hz.trans (map_zero _).symm))
    simp [hzero]
  · have hT : Tendsto T (𝓝 0) (𝓝 x) := ht ▸ ht'.continuous.tendsto 0
    filter_upwards [hT.eventually hp, hT.eventually (hc.eventually (by norm_num))] with z h h'
    refine ⟨h.1, ?_⟩
    rw [he z h', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact h.2

theorem field_winding_strip {γ : ℝ → E3} {s a : ℝ} {P : ℝ × ℝ → ℝ × ℝ}
    (hc : ContDiffAt ℝ 2 γ s) (hv : deriv γ s ≠ 0)
    (hz : W (γ s, a) = 0)
    (hp : let θ := fun p : ℝ × ℝ => (γ p.1, p.2)
          ∀ᶠ p in 𝓝 (s, a), θ p ∈ A ∧ fderiv ℝ θ p (P p) = W (θ p))
    (hw : ∀ b : ℂ ≃L[ℝ] (ℝ × ℝ),
      winds_at_zero (fun z => b.symm (P ((s, a) + b z))) i) :
    field_winding A W (γ s, a) i := by
  let b := (LinearEquiv.ofFinrankEq ℂ (ℝ × ℝ)
    (R := ℝ) (by simp [Module.finrank_prod, Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hγ : ContDiffAt ℝ 1 γ s := hc.of_le (by norm_num)
  refine field_winding_of_chart (θ := fun p : ℝ × ℝ => (γ p.1, p.2)) (x := (s, a))
    b ((hγ.comp (s, a) contDiffAt_fst).prodMk contDiffAt_snd) ?_ hz hp (hw b)
  have he := ((hγ.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.comp (s, a)
    (f := Prod.fst) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [show fderiv ℝ (fun p : ℝ × ℝ => (γ p.1, p.2)) (s, a) = _ from he.fderiv]
  intro v w h
  have hd : v.1 • deriv γ s = w.1 • deriv γ s := congrArg Prod.fst h
  have hs : v.2 = w.2 := congrArg (Prod.snd : E3 × ℝ → ℝ) h
  exact Prod.ext (smul_left_injective ℝ hv hd) hs

/-- Reindex over the actual zero set of the tangent field, including
the possibility of empty cuts. -/
theorem foldedField_sum {S : Set E3} (hs : embedded_surface S)
    {g u : E3 → ℝ} {ε c : ℝ}
    (hn : ∀ x ∈ {x ∈ S | g x = 0}, surfaceProjection hs x (gradient g x) ≠ 0)
    (hcut : ∀ x ∈ {x ∈ S | g x = 0}, c < ‖cutField hs u ε x‖) :
    let M := collaredCut {x ∈ S | g x ≤ 0} {x ∈ S | g x = 0}
    let V := gluedField (cutField hs u ε) (outerNormal hs g) c
    let W := foldedField hs g u ε c
    ∀ h : {z ∈ M | V z = 0}.Finite, ∃ h' : {z ∈ foldedCut S g | W z = 0}.Finite,
      ∀ I : E3 × ℝ → ℤ, ∑ z ∈ h'.toFinset, I (foldBack z) = ∑ z ∈ h.toFinset, I z := by
  intro M V W h
  let L := fun z : E3 × ℝ => (z.1, z.2 - √(-g z.1))
  have hm : MapsTo foldBack {z ∈ foldedCut S g | W z = 0} {z ∈ M | V z = 0} :=
    fun _ hz => ⟨foldBack_mem hz.1, (foldedField_zero hz.1 hn hcut).mp hz.2⟩
  have hl : LeftInvOn L foldBack {z ∈ foldedCut S g | W z = 0} :=
    fun _ hz => foldLift_foldBack hz.1
  have hf : {z ∈ foldedCut S g | W z = 0}.Finite :=
    (h.image L).subset fun z hz => ⟨foldBack z, hm hz, hl hz⟩
  refine ⟨hf, fun I => Finset.sum_bij (fun z _ => foldBack z) ?_ ?_ ?_ (fun _ _ => rfl)⟩
  · exact fun _ hz => h.mem_toFinset.mpr (hm (hf.mem_toFinset.mp hz))
  · exact fun _ hz _ hw => hl.injOn (hf.mem_toFinset.mp hz) (hf.mem_toFinset.mp hw)
  · intro z hz
    obtain ⟨hmz, hvz⟩ := h.mem_toFinset.mp hz
    have he : foldBack (L z) = z := foldBack_foldLift hmz
    have hlz : L z ∈ foldedCut S g := foldLift_mem hmz
    refine ⟨L z, hf.mem_toFinset.mpr ⟨hlz, ?_⟩, he⟩
    exact (foldedField_zero hlz hn hcut).mpr (he.symm ▸ hvz)

end RemovableSingularityLean.FiniteGenus
