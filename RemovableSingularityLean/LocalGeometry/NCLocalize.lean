/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCComparison
import RemovableSingularityLean.LocalGeometry.NCPatchFields
import RemovableSingularityLean.LocalGeometry.NCPatchEnergy
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.NormNum

/-!
# Comparing variations on a finite cover

§2. Cover the two supports by smaller windows. At each
step replace the first field by an interpolation that agrees with
the second field near the center of the selected window. This
removes one set from the cover of the disagreement locus. The energy
differences telescope as germs, so the argument also gives existence
of the second derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Bundle RemovalCriteria
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W U A : Set N}
  {X Y P Q : (x : N) → TangentSpace I₃ x}

private def ncOn (G : (x : N) → TangentSpace I₃ x → ℝ) (S W A : Set N) : Prop :=
  ∀ X Y : (x : N) → TangentSpace I₃ x,
    ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)) →
    ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)) →
    closure {x | X x ≠ 0} ⊆ W → closure {x | Y x ≠ 0} ⊆ W →
    {x | X x ≠ Y x} ⊆ A →
    ∀ a b : ℝ → ℝ, whiteFlowEnergy G S W X a → whiteFlowEnergy G S W Y b →
      ∃ q, ncSecond (a - b) q ∧ (ncSameNormal S W X Y → q = 0)

omit [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [MeasurableSpace N] [BorelSpace N] in
private theorem nc_on_smul (h : ncSameNormal S W X Y) (hu : U ⊆ W)
    (hd : ∀ x, ∃ t : ℝ, Q x - P x = t • (Y x - X x)) :
    ncSameNormal S U P Q := by
  intro x hx
  obtain ⟨f,hf,ht⟩ := h x ⟨hx.1,hu hx.2⟩
  obtain ⟨t,he⟩ := hd x
  exact ⟨f,hf,by rw [he,map_smul,ht,smul_zero]⟩

private theorem nc_on_energy (hstat : stationary G S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hs : closure {x | X x ≠ 0} ⊆ W) :
    ∃ a : ℝ → ℝ, whiteFlowEnergy G S W X a := by
  obtain ⟨δ,Φ,a,hδ,hΦ,hf,he,_⟩ := hstat X hX W ho hk hw hs
  exact ⟨a,δ,Φ,hδ,hΦ,hf,he⟩

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

private theorem nc_on_empty (hG : elliptic_integrand G) : ncOn G S W ∅ := by
  intro X Y hX _ _ _ hd a b ha hb
  have he : X = Y := funext fun x => by
    by_contra h
    exact hd (show x ∈ {y | X y ≠ Y y} from h)
  subst Y
  obtain ⟨r,Φ,hr,hΦ,hf,he⟩ := ha
  obtain ⟨s,Ψ,hs,hΨ,hg,he'⟩ := hb
  have h := lt_min hr hs
  have hz : ncSecond 0 0 :=
    ⟨0,Eventually.of_forall fun t => hasDerivAt_const t (0 : ℝ),hasDerivAt_const _ _⟩
  refine ⟨0,hz.congr ?_,fun _ => rfl⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos h) h] with t ht
  have ht' := he t (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) ht)
  rw [variation_flow_eq hX hr hs hΦ hΨ hf hg ht] at ht'
  exact sub_eq_zero.mpr (ht'.unique (he' t
    (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht)) hG)

private theorem nc_on_step {ψ : N → ℝ}
    (hG : elliptic_integrand G) (hstat : stationary G S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hu : IsOpen U) (hc : IsCompact (closure U)) (huW : U ⊆ W)
    (hψ : ContMDiff I₃ I₁ 1 ψ) (hψU : tsupport ψ ⊆ U)
    (hcomp : ncComparison G S U) (ih : ncOn G S W A) :
    ncOn G S W ({x | 15 / 16 < ψ x} ∪ A) := by
  intro X Y hX hY hXW hYW hcov a b ha hb
  obtain ⟨Z,P,Q,hZ,hP,hQ,hZW,hPU,hQU,hn,hf,hz,he,hd⟩ :=
    nc_patch_fields hX hY hXW hYW hψ hψU
  have hsub : {x | Z x ≠ Y x} ⊆ A := by
    intro x hx
    rcases hcov (show x ∈ {y | X y ≠ Y y} from fun h => hx (he x h)) with hi | hi
    · exact (hx (hz x (le_of_lt hi))).elim
    · exact hi
  obtain ⟨e,he⟩ := nc_on_energy hstat ho hk hw hZ hZW
  have hUV := (closure_mono huW).trans hw
  obtain ⟨c,hc'⟩ := nc_on_energy hstat hu hc hUV hP hPU
  obtain ⟨d,hd'⟩ := nc_on_energy hstat hu hc hUV hQ hQU
  have hpos : {x | 0 < ψ x} ⊆ U :=
    fun _ hx => hψU (subset_closure (show ψ _ ≠ 0 from ne_of_gt hx))
  have hpatch := nc_patch_energy hG hk hc huW hψ hpos hX hZ hP hQ
    hXW hZW hPU hQU hn hf ha he hc' hd'
  obtain ⟨q,hq,hq0⟩ := hcomp P Q hP hQ hPU hQU c d hc' hd'
  obtain ⟨r,hr,hr0⟩ := ih Z Y hZ hY hZW hYW hsub e b he hb
  refine ⟨q + r,?_,?_⟩
  · have hsum := (hq.congr hpatch).add hr
    rwa [sub_add_sub_cancel] at hsum
  · intro hn'
    have hPQ : ncSameNormal S U P Q := by
      apply nc_on_smul hn' huW
      intro x
      obtain ⟨t,_,ht,_⟩ := hd x
      exact ⟨t,ht⟩
    have hZY : ncSameNormal S W Z Y := by
      apply nc_on_smul hn' (Subset.refl W)
      intro x
      obtain ⟨_,t,_,ht⟩ := hd x
      exact ⟨t,ht⟩
    rw [hq0 hPQ,hr0 hZY,zero_add]

/-- Compact support reduces the comparison for arbitrary velocities to
comparisons on smaller windows. No global orientation is involved. -/
theorem nc_localize (hG : elliptic_integrand G) (hstat : stationary G S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hloc : ∀ x ∈ W, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧
      U ⊆ W ∧ ncComparison G S U) :
    ncComparison G S W := by
  classical
  choose U hu hxU hc hus hcomp using fun x : W => hloc x x.2
  have hψ (x : W) : ∃ ψ : N → ℝ,
      ContMDiff I₃ I₁ 1 ψ ∧ ψ x = 1 ∧ tsupport ψ ⊆ U x := by
    obtain ⟨ψ,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I₃) x.val).mem_iff.mp
      ((hu x).mem_nhds (hxU x))
    exact ⟨ψ,ψ.contMDiff.of_le (by simp),ψ.eq_one,hs⟩
  choose ψ hψ hψx hψU using hψ
  let O := fun i : W => {x | 15 / 16 < ψ i x}
  have hO (i : W) : IsOpen (O i) := isOpen_lt continuous_const (hψ i).continuous
  have h (I : Finset W) : ncOn G S W (⋃ i ∈ I, O i) := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
      exact nc_on_empty hG
    | @insert i I _ ih =>
      rw [Finset.set_biUnion_insert]
      exact nc_on_step hG hstat ho hk hw (hu i) (hc i) (hus i) (hψ i) (hψU i) (hcomp i) ih
  intro X Y hX hY hXW hYW
  let K := closure {x | X x ≠ 0} ∪ closure {x | Y x ≠ 0}
  have hKW : K ⊆ W := union_subset hXW hYW
  have hK : IsCompact K := hk.of_isClosed_subset (isClosed_closure.union isClosed_closure)
    (hKW.trans subset_closure)
  have hcov : K ⊆ ⋃ i, O i := by
    intro x hx
    let i : W := ⟨x,hKW hx⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    change 15 / 16 < ψ i i
    rw [hψx]
    norm_num
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover O hO hcov
  refine h I X Y hX hY hXW hYW ?_
  refine Subset.trans ?_ hI
  intro x hx
  by_cases he : X x = 0
  · exact Or.inr (subset_closure (show Y x ≠ 0 from fun hy => hx (he.trans hy.symm)))
  · exact Or.inl (subset_closure he)

end RemovableSingularityLean.LocalGeometry
