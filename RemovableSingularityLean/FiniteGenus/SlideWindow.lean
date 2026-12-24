/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.EulerEstimate
public import RemovableSingularityLean.RemovalCriteria.SlideGraph
import RemovableSingularityLean.RemovalCriteria.SlideContact
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sliding on the filled punctured window

§3. Use stationarity on the rescaled surface
and the graph equation at the vertical projection onto each leaf.
The sliding comparison is applied to an open piece of the filled
window missing the puncture and the outer rim. Its two inequalities
give witnesses on the relative frontier for both signs of the height.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1

variable {S : Set E3} {G : E3 → E3 → ℝ} {l m L R : ℝ}

/-- The original ambient jet is retained when the chart is viewed as
a map into the filled window. Only points strictly inside the rim occur. -/
private theorem window_chart {K : Set E3} {z : K} {n : E3} {φ : Plane → E3}
    (hφ : normal_chart S z.val n φ) (hR : z.val ∈ ball (0 : E3) R)
    (hsub : S ∩ ball (0 : E3) R ⊆ K) :
    ∃ ψ : Plane → K, ψ 0 = z ∧ ContinuousAt ψ 0 ∧
      ContDiffAt ℝ 2 (Subtype.val ∘ ψ) 0 ∧
      fderiv ℝ (Subtype.val ∘ ψ) 0 = fderiv ℝ φ 0 ∧
      fderiv ℝ (fderiv ℝ (Subtype.val ∘ ψ)) 0 = fderiv ℝ (fderiv ℝ φ) 0 := by
  classical
  let ψ : Plane → K := fun a => if h : φ a ∈ K then ⟨φ a, h⟩ else z
  have ht : Tendsto φ (𝓝 0) (𝓝 z.val) := hφ.2.1 ▸ hφ.2.2.1.continuousAt.tendsto
  have he : Subtype.val ∘ ψ =ᶠ[𝓝 0] φ := by
    filter_upwards [hφ.2.2.2.1, ht.eventually (isOpen_ball.mem_nhds hR)] with a ha ha'
    simp only [Function.comp_apply, ψ, dite_eq_left (hsub ⟨ha, ha'⟩)]
  have hc := hφ.2.2.1.congr_of_eventuallyEq he
  exact ⟨ψ, Subtype.ext (he.eq_of_nhds.trans hφ.2.1),
    IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.continuousAt, hc, he.fderiv_eq,
    he.fderiv.fderiv_eq⟩

private theorem window_leaf_regular {D : E3 → ℝ} {x w : E3}
    (ht : ∀ y : E3, ∀ t : ℝ, D (y + t • w) = D y + t)
    (hc : ContDiffAt ℝ 2 D x) :
    ContDiffAt ℝ 2 D (leafPoint D w x) := by
  let p := leafPoint D w x
  have he : p + D x • w = x := by
    unfold p leafPoint
    rw [neg_smul, ← sub_eq_add_neg, sub_add_cancel]
  have hc' : ContDiffAt ℝ 2 D (p + D x • w) := he.symm ▸ hc
  have h := hc'.comp p (f := fun y => y + D x • w) (contDiffAt_id.add contDiffAt_const)
  refine (h.sub (contDiffAt_const (c := D x))).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y => by
    change D y = D (y + D x • w) - D x
    rw [ht, add_sub_cancel_right]

/-- Translating the height by one leaves every label difference unchanged
and precludes the empty set in the supremum inequality at the puncture. -/
private theorem window_frontier_signs {K : Set E3} {A : Set K} {q : K} {u : E3 → ℝ}
    (hl : sInf ((fun z : K => 1 + u z.val) '' (frontier A \ {q})) ≤ 1)
    (hu : 1 ≤ sSup ((fun z : K => 1 + u z.val) '' (frontier A \ {q}))) :
    ∀ v : E3 → ℝ, v = u ∨ v = -u →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier A, z ≠ q ∧ v z.val < a := by
  have hn : ((fun z : K => 1 + u z.val) '' (frontier A \ {q})).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hu
    exact one_pos.not_ge hu
  intro v hv a ha
  rcases hv with rfl | rfl
  · obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt hn
      (hl.trans_lt (lt_add_of_pos_right 1 ha))
    exact ⟨z, hz.1, hz.2, lt_of_add_lt_add_left h⟩
  · obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_lt_csSup hn
      ((sub_lt_self 1 ha).trans_le hu)
    refine ⟨z, hz.1, hz.2, ?_⟩
    rw [Pi.neg_apply]
    linarith only [h]

/-- Fix the tolerances before the choice of scale, surface, direction,
comparison family and cut radius. The leaves are defined by vertical
translation. Their graph equation and the bound of three on the projected
point are required only above interior points of the punctured window. -/
theorem signed_window_sliding
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ G y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hm : 0 < m)
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) n v v)
    (hL : 0 ≤ L) :
    ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧
    ∀ {S : Set E3} {h ρ R σ T a : ℝ} {w : E3} {W : ℝ → E3 → ℝ} {u : E3 → ℝ},
      0 < h → h ≤ h₀ → embedded_surface S → proper_in S (ball 0 ρ \ {0}) →
      stationary (N := E3) (fun x => G (h • x)) S (B \ {0}) →
      0 < R → R < ρ → R ≤ 1 → 0 < σ → 0 < T → 0 < a → ‖w‖ = 1 →
      let K := insert (0 : E3) (S ∩ closedBall 0 R)
      let q : K := ⟨0, mem_insert _ _⟩
      (∀ s ∈ Ioo (-σ) T, ∀ (y : E3) (t : ℝ), W s (y + t • w) = W s y + t) →
      (∀ s ∈ Ioo (-σ) T, ∀ x ∈ S ∩ ball (0 : E3) R,
        let y := leafPoint (W s) w x
        ContDiffAt ℝ 2 (W s) x ∧ ‖fderiv ℝ (W s) x‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (W s)) x‖ ≤ d ∧ ‖y‖ ≤ 3 ∧
        graphEquationAt (fun z => G (h • z)) (W s) w y) →
      ContinuousOn (Function.uncurry W) (Icc (-σ) T ×ˢ K) →
      (∀ x ∈ S ∩ ball (0 : E3) R, ∀ y ∈ segment ℝ (0 : E3) x,
        DifferentiableAt ℝ (W 0) y ∧ ‖fderiv ℝ (W 0) y‖ ≤ L) →
      (∀ x ∈ K, ∀ t ∈ Ioo (-σ) T, deriv (fun s => W s x) t ≤ -a) →
      u 0 = 0 → (∀ x ∈ K, u x ∈ Icc (-σ) T ∧ W (u x) x = 0) →
      (∀ x ∈ K, W T x < 0 ∧ 0 < W (-σ) x) →
      ∀ v : E3 → ℝ, (v = u ∨ v = -u) →
      ∀ A : Set K, IsOpen A → q ∉ A → Disjoint A (outer_rim S 0 R) → q ∈ closure A →
      ∀ δ : ℝ, 0 < δ → ∃ z ∈ frontier A, z ≠ q ∧ v z.val < δ := by
  obtain ⟨M, hmM, hbound⟩ := exists_slide_coefficient_bounds m hg
  obtain ⟨d, h₀, hd, hh₀, hslide⟩ := stationary_sliding_extrema.{0} hm hmM (hm.le.trans hmM) hL
  refine ⟨d, min h₀ (1 / 6), hd, by positivity, ?_⟩
  intro S h ρ R σ T a w W u hpos hsmall hs hp hstat hR hρ hR1 hσ hT ha hw K q
    hvert hleaf hcont hlin hmove hu hlabel hend v hv A ho hq hdis hcl
  have hhalf (y : E3) (hy : ‖y‖ ≤ 3) : ‖h • y‖ ≤ 1 / 2 := by
    rw [norm_smul_of_nonneg hpos.le]
    exact (mul_le_mul (hsmall.trans (min_le_right _ _)) hy (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hball (y : E3) (hy : ‖y‖ ≤ 3) : h • y ∈ B :=
    mem_ball_zero_iff.mpr ((hhalf y hy).trans_lt (by norm_num))
  have hunit (y : E3) (hy : y ∈ B) : ‖y‖ ≤ 3 :=
    (mem_ball_zero_iff.mp hy).le.trans (by norm_num)
  have hscaled (y : E3) (hy : ‖y‖ ≤ 3) (z : E3) (hz : z ≠ 0) :
      ContDiffAt ℝ 2 (Function.uncurry fun x => G (h • x)) (y, z) :=
    ((hg _ (hball y hy) z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (f := fun q : E3 × E3 => (h • q.1, q.2)) (y, z)
      ((contDiffAt_fst.const_smul h).prodMk contDiffAt_snd)
  have hin (z : K) (hz : z ∈ A) : z.val ≠ 0 ∧ z.val ∈ S ∩ ball (0 : E3) R := by
    have hz0 : z.val ≠ 0 := fun he => hq ((show z = q from Subtype.ext he) ▸ hz)
    have hm : z.val ∈ S ∩ closedBall (0 : E3) R := Or.resolve_left z.property hz0
    exact ⟨hz0, hm.1, (mem_closedBall.mp hm.2).lt_of_ne (disjoint_left.mp hdis hz)⟩
  have hx (z : K) (hz : z ∈ A) : z.val ∈ B := ball_subset_ball hR1 (hin z hz).2.2
  have hex (z : K) (hz : z ∈ A) : ∃ (n : E3) (e : Fin 2 → E3) (J : Mat₂),
      (∃ (ψ : Plane → K) (b : Fin 2 → Plane),
        ψ 0 = z ∧ ContinuousAt ψ 0 ∧ ContDiffAt ℝ 2 (Subtype.val ∘ ψ) 0 ∧
        (∀ i, fderiv ℝ (Subtype.val ∘ ψ) 0 (b i) = e i) ∧
        ∀ i j, fderiv ℝ (fderiv ℝ (Subtype.val ∘ ψ)) 0 (b i) (b j) = (-J i j) • n) ∧
      let P := frameHessian (G (h • z.val)) n e
      Orthonormal ℝ e ∧ ‖n‖ = 1 ∧ (∀ i, ⟪n, e i⟫ = 0) ∧
      (∀ (v : E3) (t : ℝ), G (h • z.val) (t • v) = |t| * G (h • z.val) v) ∧
      ContDiffAt ℝ 2 (G (h • z.val)) n ∧ frameElliptic m M P ∧
      (P * J).trace = -mixedNormalTrace (fun y => G (h • y)) z.val n ∧
      |mixedNormalTrace G (h • z.val) n| ≤ M := by
    obtain ⟨n, φ, hφ⟩ := exists_normal_chart hs (hin z hz).2.1
    obtain ⟨b, e, J, he, hn, hf, hJ⟩ := hφ.frame
    obtain ⟨ψ, hψ, hc, hc', hd', hd''⟩ := window_chart (z := z) hφ (hin z hz).2.2
      (fun _ hy => Or.inr ⟨hy.1, ball_subset_closedBall hy.2⟩)
    have htr := stationary_trace_of_normal_chart hl
      (fun y hy => hb _ (hball y (hunit y hy))) (fun y hy => hh _ (hball y (hunit y hy)))
      (fun y hy => hscaled y (hunit y hy)) hs hstat hφ (hx z hz) b he hf hJ
    have hzy := hunit _ (hx z hz)
    have hB := hball _ hzy
    obtain ⟨hup, hmix, _⟩ := hbound _ (hhalf _ hzy) _ hφ.1
    have hG : ContDiffAt ℝ 2 (G (h • z.val)) n :=
      (hscaled _ hzy _ (norm_ne_zero_iff.mp (hφ.1.trans_ne one_ne_zero))).comp
        (f := fun y => (z.val, y)) n (contDiffAt_const.prodMk contDiffAt_id)
    exact ⟨n, e, J, ⟨ψ, b, hψ, hc, hc', hd'.symm ▸ hf, hd''.symm ▸ hJ⟩,
      he, hφ.1, hn, hh _ hB, hG, frameElliptic_of_hessian he hn
        (fun v hv => ⟨hell _ hB _ hφ.1 v hv, hup v⟩), htr, hmix⟩
  choose! ν e J hcharts hsurface using hex
  let U := fun z : K => 1 + u z.val
  have hU : U q = 1 := by change 1 + u 0 = 1; rw [hu, add_zero]
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compact_filled_window hp hρ)
  have he : sInf (U '' (frontier A \ {q})) ≤ U q ∧ U q ≤ sSup (U '' (frontier A \ {q})) := by
    refine hslide (pos := Subtype.val) (G := G) (W := W) (h := h)
      hpos.le (hsmall.trans (min_le_left _ _)) hσ hT ha hw ?_ (fun z hz => (hin z hz).1)
      hcharts hsurface hvert ?_ ho isClosed_closure.isCompact hcl continuous_subtype_val rfl
      ?_ ?_ (fun z hz => hlin _ (hin z hz).2) (fun z _ => hmove _ z.property)
      ?_ (fun z _ => hend _ z.property)
    · intro z _
      have hz : z.val ∈ closedBall (0 : E3) R :=
        z.property.elim (fun h => h.symm ▸ mem_closedBall_self hR.le) And.right
      exact (mem_closedBall_zero_iff.mp hz).trans (hR1.trans (by norm_num))
    · intro s hs' z hz x y
      obtain ⟨hc, hd₁, hd₂, hy, heq⟩ := hleaf s hs' _ (hin z hz).2
      have hyB := hball y hy
      have hh' : ∀ᶠ p in 𝓝 y, ∀ (v : E3) (t : ℝ), G (h • p) (t • v) = |t| * G (h • p) v :=
        ((continuous_id.const_smul h).continuousAt.eventually (isOpen_ball.mem_nhds hyB)).mono
          (fun _ hp => hh _ hp)
      have hb' := (hbound _ (hhalf _ (hunit _ (hx z hz))) _ (hsurface z hz).2.1).2.2
      exact ⟨hc, hd₁, hd₂, hb' _ (hhalf y hy), fun _ hn =>
        leafOperator_zero_signed_of_graphEquationAt hh' (hscaled y hy) (hvert s hs')
          (window_leaf_regular (hvert s hs') hc) (leafPoint_jet hw (hvert s hs') x).1 heq hn⟩
    · exact hcont.comp (f := fun z : ℝ × K => (z.1, z.2.val))
        (continuous_fst.prodMk continuous_snd.subtype_val).continuousOn
        (fun z hz => ⟨hz.1, z.2.property⟩)
    · simpa only [hu] using (hlabel 0 q.property).2
    · intro z _ _
      rw [hU, show U z = 1 + u z.val from rfl, add_sub_cancel_left]
      exact hlabel _ z.property
  rw [hU] at he
  exact window_frontier_signs he.1 he.2 v hv

end RemovableSingularityLean.FiniteGenus
