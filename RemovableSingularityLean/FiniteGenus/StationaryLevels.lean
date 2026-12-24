/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.LevelLabels
public import RemovableSingularityLean.FiniteGenus.DirectionRegular
import RemovableSingularityLean.FiniteGenus.CenterDisks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum

/-!
# Stationary levels with uniform control of the direction parameter

§3. Choose both tolerances before the dilation. On the whole
quarter-ball a level of the implicit label is exactly the corresponding
stationary graph. Both the normal estimate and the zero-level derivative
bound hold for this label, independently of any cutting surface.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus
open RemovalCriteria

local notation "B" => ball (0 : E3) (1 / 4)
local notation "D" => Set.ofPred (fun d : E3 => 1 / 2 < ‖d‖)
local notation "I" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "J" => Ioo (-(1 / 2 : ℝ)) (1 / 2)
local notation "P" => (E3 × E3) × ℝ

local notation "B₁" => ball (0 : E3) 1

theorem stationary_levels (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    {F : E3 → E3 → ℝ} {l δ ε : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B₁, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B₁, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B₁, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ h : ℝ, 0 < h → h ≤ ρ →
      ∃ (U : E3 × E3 → ℝ) (ℓ : E3 → ℝ → E3 → ℝ),
        let A := sphereDiskNormal U
        let H := fun d : E3 => fun x : E3 => U (x,d)
        (∀ d, ‖d‖ = 1 → U (0,d) = 0 ∧ ℓ d 0 0 = 0) ∧
        (∀ d, ‖d‖ = 1 → ∀ x ∈ B,
          U (x,d) ∈ J ∧ ContDiffAt ℝ 1 U (x,d) ∧ gradient (H d) x ≠ 0 ∧
          ContDiffAt ℝ 1 A (x,d) ∧ directionError (A ∘ Prod.mk x) d < ε ∧
          (U (x,d) = 0 → ∃ w, ⟪d,w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧
            ‖x‖ / 2 ≤ ‖fderiv ℝ (fun n => U (x,n)) d w‖) ∧
          (∀ s ∈ I, ℓ d s x = 0 ↔ U (x,d) = s) ∧
          StrictAntiOn (fun s => ℓ d s x) I ∧
          (∀ s ∈ J, deriv (fun c => ℓ d c x) s ≤ -(1 / 2 : ℝ)) ∧
          (∀ s ∈ I, ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ d z.2 z.1) (x,s) ∧
            fderiv ℝ (fun z : E3 × ℝ => ℓ d z.2 z.1) (x,s) (0,1) < 0 ∧
            DifferentiableAt ℝ (fun z : E3 × ℝ => fderiv ℝ (ℓ d z.2) z.1) (x,s))) ∧
        (∀ d, ‖d‖ = 1 → ∀ s ∈ J,
          (∀ (y : E3) (c : ℝ), ℓ d s (y + c • d) = ℓ d s y + c) ∧
          ∀ x ∈ B, let y := leafPoint (ℓ d s) d x
            ContDiffAt ℝ 2 (ℓ d s) x ∧ ‖fderiv ℝ (ℓ d s) x‖ ≤ 2 ∧
            ‖fderiv ℝ (fderiv ℝ (ℓ d s)) x‖ ≤ δ ∧ ‖y‖ ≤ 3 ∧
            graphEquationAt (fun z => F (h • z)) (ℓ d s) d y) := by
  obtain ⟨ε₀,hε₀,hlabels⟩ := disk_labels hε
  let η := min ε₀ (min δ (1 / 8))
  have hη : 0 < η := lt_min hε₀ (lt_min hδ (by norm_num))
  have hs : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have he : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨C,hC,hm⟩ := direction_modulus hl hh hF hell
  obtain ⟨ρ,hρ,hfamily⟩ := direction_regular hdir hext hsch hl hh hF hell hC hm (half_pos hη)
  refine ⟨ρ,hρ,?_⟩
  intro h hh₀ hh₁
  obtain ⟨W,_,hw,hest⟩ := hfamily h hh₀ hh₁
  obtain ⟨V,h0,hV,hgraph⟩ := center_stationary_disks (W := W) hη
    (fun p hp => hest p hp.1 hp.2) hw.equation
  let u := graphHeight V (fun p : E3 × E3 => ⟪normalize p.2, p.1⟫) (-(1/2)) (1/2)
  have hu := hlabels η (min_le_left _ _) hs V h0 hV
  have hdD {d : E3} (hd : ‖d‖ = 1) : d ∈ D := show 1 / 2 < ‖d‖ by rw [hd]; norm_num
  have hb (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ B) :=
    leaf_label_bounds (W := V) hd hx (by
      intro s hs
      obtain ⟨hc, _, ha, h, _⟩ := hV (x,d) ⟨hx, hdD hd⟩ s hs
      exact ⟨hc, ha.1, h⟩)
  have hr (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ B) (s) (ht : s ∈ I) :=
    leaf_label_regular (W := V) (x := x) (s := s) (d := d)
      (hV (x,d) ⟨hx, hdD hd⟩ s ht).1 (hV (x,d) ⟨hx, hdD hd⟩ s ht).2.2.2.2.1
      (hV (x,d) ⟨hx, hdD hd⟩ s ht).2.2.1.1
  refine ⟨u, diskLeaf V, fun d hd => ⟨(hu d hd).1, by simp [diskLeaf, h0 d (hdD hd)]⟩, ?_, ?_⟩
  · intro d hd x hx
    obtain ⟨ht,hz,hc,hg,hN,herr,hzero⟩ := (hu d hd).2 x hx
    have hanti : StrictAntiOn (fun s => diskLeaf V d s x) I := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro s hs
        exact ((hr d hd x hx s hs).1.continuousAt.comp (f := fun b => (x,b))
          (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
      · rw [interior_Icc]
        exact fun s hs => ((hb d hd x hx).2.1 s hs).trans_lt (by norm_num)
    refine ⟨ht,hc,hg,hN,herr,hzero,?_,hanti,(hb d hd x hx).2.1,hr d hd x hx⟩
    intro s hs
    exact ⟨fun h => hanti.injOn (Ioo_subset_Icc_self ht) hs (hz.trans h.symm),
      fun h => h ▸ hz⟩
  · intro d hd s ht
    constructor
    · intro y c
      simp only [diskLeaf, (hgraph d hd s ht).1 y c, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hd, one_pow, mul_one]
      exact add_sub_right_comm _ _ _
    intro x hx
    have hi := Ioo_subset_Icc_self ht
    obtain ⟨hc,_,_,ha,hg,h₁,h₂⟩ := hV (x,d) ⟨hx,hdD hd⟩ s hi
    obtain ⟨hf,hf₁,hf₂,hy⟩ := leaf_graph_bounds (W := V) hd hx hi hc ha hs hg h₁ h₂
      ((hgraph d hd s ht).2 x hx).1
    exact ⟨hf,hf₁,hf₂.trans he,hy,((hgraph d hd s ht).2 x hx).2⟩

end RemovableSingularityLean.FiniteGenus
