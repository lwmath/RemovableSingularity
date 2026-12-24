/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStripPoint
import RemovableSingularityLean.IntrinsicFlux.FluxOpenIntegral
import Mathlib.Tactic.Linarith

/-!
# Arclength arcs of an actual fan

§5. The open arcs start at parameter zero. Both
endpoints are evaluated by the same jointly measurable position
map. Interior derivatives have the prescribed orientation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Arcs in one fan with both endpoint angles retained. -/
@[expose] def FluxOpenArcs (S V P : Set E3) (d k : ℝ) (ν : E3 → E3)
    (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ)
    (p : fluxContributing S P V d k) (ε : ℝ) (a : ℝ → ℝ ≃o ℝ)
    (b c L : ℕ → ℝ → ℝ) (g : ℕ → Q → E3) : Prop :=
  let l := k * cappedRadius S d p / 20
  let I := fluxOpenAngles ε l (T p)
  let J := fluxLevelDomain a ε l (T p)
  let s := fluxRadius S P d k
  (∀ n, Measurable (b n) ∧ Measurable (c n) ∧ Measurable (L n) ∧ Measurable (g n)) ∧
  ∀ r, I r = ⋃ n, Ioo (b n r) (c n r) ∧
    (∀ n m, n ≠ m → Disjoint (Ioo (a r (b n r)) (a r (c n r)))
      (Ioo (a r (b m r)) (a r (c m r)))) ∧
    (∀ n, L n r = a r (c n r) - a r (b n r) ∧
      (0 < L n r → -π ≤ b n r ∧ c n r ≤ π ∧ b n r ∉ I r ∧ c n r ∉ I r ∧
        r-l ∈ Ioo 0 (2*d) ∧ Continuous (fun x => g n (r,x)) ∧
        g n (r,0) = (A p (r-l,ε*b n r)).1 ∧
        g n (r,L n r) = (A p (r-l,ε*c n r)).1) ∧
      ∀ x ∈ Ioo 0 (L n r), let y := g n (r,x)
        let v := tubeCross (ν y) (fluxDirection S s y)
        x + a r (b n r) ∈ J r ∧ y = fluxLevelPoint (A p) a ε l r (x + a r (b n r)) ∧
        y ∈ fluxOmega S P d k ∧ s y = r ∧ y ∉ fluxInterface S s ∧
        HasDerivAt (fun t => g n (r,t)) v x ∧ ‖v‖ = 1) ∧
    ∀ w : E3 → ℝ≥0∞, (∫⁻ u in J r, w (fluxLevelPoint (A p) a ε l r u)) =
      ∑' n, ∫⁻ x in Ioo 0 (L n r), w (g n (r,x))

theorem flux_open_arcs {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : fluxContributing S P V d k → ℝ}
    {a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ}
    (hc : FluxLevelCharts S V P d k ν A T ε a) (p : fluxContributing S P V d k) :
    ∃ b c L g, FluxOpenArcs S V P d k ν A T p (ε p) (a p) b c L g := by
  let l := k * cappedRadius S d p / 20
  let J := fluxLevelDomain (a p) (ε p) l (T p)
  let X := fluxStripPoint (A p) (a p) (ε p) l d
  let Y := fluxLevelPoint (A p) (a p) (ε p) l
  obtain ⟨b,c,hm,h⟩ := flux_open_partition hs hproper ho hd hk hsel hc p
  let B := fun n r => a p r (b n r)
  let C := fun n r => a p r (c n r)
  let L := fun n r => C n r - B n r
  let g := fun n (z : Q) => X (z.1,z.2+B n z.1)
  obtain ⟨hX,hg⟩ := flux_strip_point hs hproper ho hd hk hsel hc p
  refine ⟨b,c,L,g,fun n => ⟨(hm n).1,(hm n).2.1,(hm n).2.2.2.sub (hm n).2.2.1,
    hX.comp (measurable_fst.prodMk (measurable_snd.add ((hm n).2.2.1.comp measurable_fst)))⟩,?_⟩
  intro r
  obtain ⟨hi,hend,hdj,hsub,hcov⟩ := h r
  have hj (n x) (hx : x ∈ Ioo 0 (L n r)) : x + B n r ∈ J r := by
    refine hsub (mem_iUnion.mpr ⟨n,?_⟩)
    change x ∈ Ioo 0 (C n r - B n r) at hx
    exact ⟨lt_add_of_pos_left _ hx.1,lt_sub_iff_add_lt.mp hx.2⟩
  have ht (n) (hn : 0 < L n r) : r-l ∈ Ioo 0 (2*d) := by
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hn
    obtain ⟨θ,hθ,_⟩ := hj n x hx
    exact ((flux_level_slice hs hd hk hsel p.property).2.2.2 r).2.2 θ hθ |>.1
  have he (n) (hn : 0 < L n r) (x) : g n (r,x) = Y r (x+B n r) := ite_eq_left (ht n hn)
  refine ⟨hi,hdj,fun n => ⟨rfl,?_,?_⟩,?_⟩
  · intro hn
    obtain ⟨hb,hc',hb',hc''⟩ := hend n ((a p r).lt_iff_lt.mp (sub_pos.mp hn))
    obtain ⟨hcont,hu⟩ := hg r (ht n hn)
    refine ⟨hb,hc',hb',hc'',ht n hn,hcont.comp (f := fun x => x+B n r)
      (continuous_id.add continuous_const),?_,?_⟩
    · change X (r,0 + B n r) = _
      rw [zero_add]
      exact hu _
    change X (r,C n r - B n r + B n r) = _
    rw [sub_add_cancel]
    exact hu _
  · intro x hx y v
    have hn := hx.1.trans hx.2
    have hv := (hc.2.2.2.2.1 p r).2 _ (hj n x hx)
    have hxy : y = Y r (x+B n r) := he n hn x
    refine ⟨hj n x hx,hxy,?_⟩
    unfold v
    rw [hxy]
    refine ⟨hv.1,hv.2.1,hv.2.2.1,?_,hv.2.2.2.2⟩
    rw [funext (he n hn)]
    simpa only [one_smul,Function.comp_def] using
      hv.2.2.2.1.scomp x ((hasDerivAt_id' x).add_const (B n r))
  intro w
  refine (flux_open_integral (b := fun n => B n r) (c := fun n => C n r)
    hdj hsub hcov (fun u => w (Y r u))).trans ?_
  refine tsum_congr fun n => setLIntegral_congr_fun measurableSet_Ioo ?_
  intro x hx
  exact congrArg w (he n (hx.1.trans hx.2) x).symm

end RemovableSingularityLean.IntrinsicFlux
