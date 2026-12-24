/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabWindow
import RemovableSingularityLean.OneSidedCurvature.TubeSlabRemove
import RemovableSingularityLean.OneSidedCurvature.TubeSlabGerm
import RemovableSingularityLean.OneSidedCurvature.TubeSlabSteps
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Whole graphs in a thin slab

§4. A point on no complete section of the inner
disk survives every removal. The remaining area halves at each
step. The exponential hypothesis brings the area below ρ² before
the final step, which cannot leave a surviving point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem tube_slab_induction {good : ℕ → Set E3 → Prop} {A : ℝ≥0∞} {n : ℕ} {S : Set E3}
    (hstep : ∀ k ≤ n, ∀ T, good (k + 1) T →
      A ≤ μ T ∧ ∃ M, good k M ∧ μ M ≤ E (1 / 2) * μ T)
    (hs : good (n + 1) S) (hsmall : E ((1 / 2) ^ n) * μ S < A) : False := by
  induction n generalizing S with
  | zero =>
    simp only [pow_zero,ENNReal.ofReal_one,one_mul] at hsmall
    exact hsmall.not_ge (hstep 0 le_rfl S hs).1
  | succ n ih =>
    obtain ⟨M,hm,hμ⟩ := (hstep _ le_rfl S hs).2
    refine ih (fun k hk => hstep k (hk.trans (Nat.le_succ _))) hm ?_
    refine lt_of_le_of_lt (mul_le_mul_right hμ _) ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← pow_succ]
    exact hsmall

/-- The factor ρ² in the area hypothesis is the area scaling of
the base disk. The integrand stays in the original coordinates. -/
theorem tube_slab_graphs_scale_uniform {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {R b : ℝ} (hR : 0 < R) (hb₀ : 0 < b) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
      ∀ {i : Plane →ₗᵢ[ℝ] E3} {p q₀ : Plane} {ρ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p (ρ * R)
      let G := {y ∈ S | f y < 1 / 8}
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ρ ∈ Ioc (0 : ℝ) 1 → IsCompact K → cthickening (ρ * b) K ⊆ U ∩ ball 0 (1 / 4) →
      ball p (ρ * R + ρ * b) ⊆ ball q₀ ρ → (∀ y ∈ S, P y ∈ ball p (ρ * R + ρ * b) → y ∈ K) →
      ε ∈ Ioc (0 : ℝ) a → (∀ x ∈ S, |h x| ≤ ρ * ε) →
      μ S ≤ E (ρ ^ 2 * Real.exp (c / Real.sqrt ε)) →
      {x ∈ S | P x ∈ D} ⊆ tubeSlabWhole G P D := by
  obtain ⟨C,d,hC,hd₀,hcon⟩ := tube_slab_contraction_scale hΛ hl hL hJ₀
  obtain ⟨c,a,hc,ha,hsteps⟩ := tube_slab_steps hC (lt_min hd₀.1 hR)
    (by positivity : 0 < b / 12)
  refine ⟨c,a,hc,ha,?_⟩
  intro F hb hh hf hell hjoint
    i p q₀ ρ S U e w K ε h f P D G hi ho hu he hw hd hm href hs hp hstat hstable hor
    hfoot hρ hk hth hdisk hcover hε hheight hμ x hx
  by_contra hn
  obtain ⟨u,n,hu₀,hεu,hwidth,hhalf,hsmall⟩ := hsteps ε hε
  let t := ρ * u
  have hρ' := hρ.1
  have hu' := hu₀.1
  have ht' : 0 < t := by unfold t; positivity
  have htR : t ≤ ρ * R := mul_le_mul_of_nonneg_left (hu₀.2.trans (min_le_right _ _)) hρ'.le
  have hud := hu₀.2.trans (min_le_left _ _)
  have htd : t ≤ d := (mul_le_of_le_one_left hu'.le hρ.2).trans hud
  have htρ : t ≤ ρ := mul_le_of_le_one_right hρ'.le
    (hud.trans (hd₀.2.trans (by norm_num)))
  have hεt := mul_le_mul_of_nonneg_left hεu hρ'.le
  have hcoef : C * ρ ^ 2 * (ρ * ε) ^ 2 / t ^ 4 ≤ 1 / 2 := by
    rw [show C * ρ ^ 2 * (ρ * ε) ^ 2 / t ^ 4 = C * ε ^ 2 / u ^ 4 by unfold t; field_simp]
    exact hhalf
  have hfin := hμ.trans_lt ENNReal.ofReal_lt_top
  have hpe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self,map_zero]
  let r := fun k : ℕ => ρ * R + 12 * (k : ℝ) * t
  let V := fun k : ℕ => U ∩ P ⁻¹' ball p (r k)
  have hr (k) : ρ * R ≤ r k := le_add_of_nonneg_right (by positivity)
  have hr' (k) : r (k + 1) = r k + 12 * t := by unfold r; push_cast; ring
  have hrb (k) (hk' : k ≤ n + 1) : r k ≤ ρ * R + ρ * b := by
    have hu' : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk'
    have hlen : 12 * (k : ℝ) * u ≤ b := by
      linarith only [mul_le_mul_of_nonneg_right hu' hu₀.1.le,hwidth]
    unfold r t
    linarith only [mul_le_mul_of_nonneg_left hlen hρ'.le]
  have hv (k) : IsOpen (V k) := ho.inter (isOpen_ball.preimage P.continuous)
  have hxp (k) : P x ∈ ball p (r k) := ball_subset_ball (hr k) hx.2
  let good := fun (k : ℕ) (T : Set E3) =>
    x ∈ T ∧ T ⊆ S ∧ (∀ y ∈ T, T ∈ 𝓝[S] y) ∧
    embedded_surface T ∧ proper_in T (V k) ∧ stationary F T (V k) ∧ stable F T (V k) ∧
    ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ V k →
      ∃ N : E3 → E3, ContinuousOn N (T ∩ W) ∧ ∀ y ∈ T ∩ W, euclideanUnitNormal T y (N y)
  have hinit : good (n + 1) (S ∩ V (n + 1)) := by
    have hop (y) (hy : y ∈ S ∩ V (n + 1)) : S ∩ V (n + 1) ∈ 𝓝[S] y :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((hv _).mem_nhds hy.2))
    exact ⟨⟨hx.1,hp.1 hx.1,hxp _⟩,inter_subset_left,hop,
      tube_slab_restrict hs hp hstat hstable hor (hv _) inter_subset_left
        (Subset.refl _) hop (fun _ hy hn' => (hn' hy).elim)⟩
  have hlast : E ((1 / 2) ^ n) * μ (S ∩ V (n + 1)) < E (ρ ^ 2) := by
    refine lt_of_le_of_lt (mul_le_mul_right ((measure_mono inter_subset_left).trans hμ) _) ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ ^ 2)).mpr
    rw [mul_left_comm]
    exact mul_lt_of_lt_one_right (by positivity) hsmall
  refine tube_slab_induction ?_ hinit hlast
  intro k hk' T hg
  obtain ⟨hxt,hts,hto,hsT,hpT,hstatT,hstableT,horT⟩ := hg
  have hvu : V (k + 1) ⊆ U := inter_subset_left
  have hwid := hrb 1 (by omega)
  simp only [r,Nat.cast_one,mul_one] at hwid
  have hclip := (cthickening_mono (by linarith only [hwid,ht'] : 10 * t ≤ ρ * b) K).trans hth
  have hcov (y) (hy : y ∈ T) (hy' : P y ∈ ball p (r k + 12 * t)) : y ∈ K := by
    rw [← hr' k] at hy'
    exact hcover y (hts hy) (ball_subset_ball (hrb _ (by omega)) hy')
  obtain ⟨J,hj,hju,hjb,hbuf⟩ := tube_slab_window (white_projection_lipschitz i) ht' hk hclip hcov
  rw [← hr' k] at hju
  have hft (y) (hy : y ∈ T) : y + (-h y) • e ∈ V (k + 1) := by
    refine ⟨hfoot y (hts hy),?_⟩
    change P (y + (-h y) • e) ∈ ball p (r (k + 1))
    rw [map_add,map_smul,hpe,smul_zero,add_zero]
    exact (hpT.1 hy).2
  let G' := {y ∈ T | tubeTilt T e w y < 1 / 8}
  let D' := ball p (r k)
  let M := {y ∈ T | P y ∈ D'} \ tubeSlabWhole G' P D'
  have hxx : x ∈ M := by
    refine ⟨⟨hxt,hxp k⟩,?_⟩
    rintro ⟨_,u,hu',hc',hm'⟩
    have hdd : D ⊆ D' := ball_subset_ball (hr k)
    refine hn ⟨hx.2,u,hu',hc'.mono hdd,?_⟩
    intro y hy
    obtain ⟨⟨hyt,hf'⟩,hpy⟩ := hm' y (hdd hy)
    refine ⟨⟨hts hyt,?_⟩,hpy⟩
    change tubeTilt S e w (u y) < 1 / 8
    rw [← tube_slab_germ hs hsT hyt hts (hto _ hyt) he (hw _ (hp.1 (hts hyt)))]
    exact hf'
  obtain ⟨hcost,hex⟩ := hcon hb hh hf hell hjoint hi (hv _) (hvu.trans hu) he (fun z hz => hw z (hvu hz))
    (fun z hz => hd z (hvu hz)) (fun z hz => hm z (hvu hz)) (tube_slab_reference hvu href)
    hsT hpT hstatT hstableT horT hft (mul_nonneg hρ'.le hε.1.le) (fun y hy => hheight y (hts hy)) hj
    ⟨ht',htd⟩ hεt hju hjb (htR.trans (hr k)) htρ
    ((ball_subset_ball (hrb k (by omega))).trans hdisk) hbuf
  have hbound := mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) (μ T)
  refine ⟨?_,M,?_,hcost.trans hbound⟩
  · by_contra! hlt
    have heq : M = ∅ := by
      apply hex
      by_contra! hge
      have hbad := mul_le_mul_right hge (E (ρ ^ 2))
      rw [mul_one,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),
        show ρ ^ 2 * (C * (ρ * ε) ^ 2 / t ^ 4) = C * ρ ^ 2 * (ρ * ε) ^ 2 / t ^ 4 by ring] at hbad
      exact hlt.not_ge (hbad.trans (hbound.trans
        (mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr (by norm_num)))))
    exact (Set.notMem_empty x) (heq ▸ hxx)
  · obtain ⟨hopen,hrest⟩ := tube_slab_remove (p := p) (hv _) hsT hpT hstatT hstableT horT
      he hi (fun y hy => hw y (hp.1 (hts hy))) (fun y hy => hd y (hp.1 (hts hy)))
      ((mul_pos hρ' hR).trans_le (hr k)) ((measure_mono hts).trans_lt hfin)
    have hveq : V (k + 1) ∩ P ⁻¹' D' = V k := by
      have hsub : D' ⊆ ball p (r (k + 1)) := ball_subset_ball (by rw [hr']; linarith only [ht'])
      exact Set.Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨⟨h.1,hsub h.2⟩,h.2⟩)
    rw [hveq] at hrest
    exact ⟨hxx,fun _ hy => hts hy.1.1,
      fun y hy => nhdsWithin_le_of_mem (hto y hy.1.1) (hopen y hy),hrest⟩

/-- Specialization to one integrand by compactness. -/
theorem tube_slab_graphs_scale {F : E3 → E3 → ℝ} {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    {R b : ℝ} (hR : 0 < R) (hb₀ : 0 < b) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p q₀ : Plane} {ρ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p (ρ * R)
      let G := {y ∈ S | f y < 1 / 8}
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ρ ∈ Ioc (0 : ℝ) 1 → IsCompact K → cthickening (ρ * b) K ⊆ U ∩ ball 0 (1 / 4) →
      ball p (ρ * R + ρ * b) ⊆ ball q₀ ρ → (∀ y ∈ S, P y ∈ ball p (ρ * R + ρ * b) → y ∈ K) →
      ε ∈ Ioc (0 : ℝ) a → (∀ x ∈ S, |h x| ≤ ρ * ε) →
      μ S ≤ E (ρ ^ 2 * Real.exp (c / Real.sqrt ε)) →
      {x ∈ S | P x ∈ D} ⊆ tubeSlabWhole G P D := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨c,a,hc,ha,hgraph⟩ := tube_slab_graphs_scale_uniform hΛ hl hL hJ₀ hR hb₀
  exact ⟨c,a,hc,ha,hgraph hb hh hf hell hjoint⟩


theorem tube_slab_graphs {F : E3 → E3 → ℝ} {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    {R b : ℝ} (hR : 0 < R) (hb₀ : 0 < b) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p R
      let G := {y ∈ S | f y < 1 / 8}
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      IsCompact K → cthickening b K ⊆ U ∩ ball 0 (1 / 4) →
      ball p (R + b) ⊆ ball 0 1 → (∀ y ∈ S, P y ∈ ball p (R + b) → y ∈ K) →
      ε ∈ Ioc (0 : ℝ) a → (∀ x ∈ S, |h x| ≤ ε) → μ S ≤ E (Real.exp (c / Real.sqrt ε)) →
      {x ∈ S | P x ∈ D} ⊆ tubeSlabWhole G P D := by
  obtain ⟨c,a,hc,ha,hscale⟩ := tube_slab_graphs_scale hΛ hl hL hb hh hf hell hR hb₀
  refine ⟨c,a,hc,ha,?_⟩
  intro i p S U e w K ε h f P D G hi ho hu he hw hd hm href hs hp hstat hstable hor
    hfoot hk hth hdisk hcover hε hheight hμ
  have h := hscale (q₀ := 0) (p := p) (ε := ε) hi ho hu he hw hd hm href hs hp hstat hstable hor hfoot
    (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) hk
  simp only [one_mul,one_pow] at h
  exact h hth hdisk hcover hε hheight hμ


end RemovableSingularityLean.OneSidedCurvature
