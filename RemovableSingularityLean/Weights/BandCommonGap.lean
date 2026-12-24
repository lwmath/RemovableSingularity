/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonList
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedSystem
public import RemovableSingularityLean.LocalGeometry.DTGap
public import RemovableSingularityLean.LocalGeometry.DTJetSolution

/-!
# Small slopes on every disk of the same list

§6. The height difference at the center controls the
derivative difference, even for arbitrarily close labels.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => fderiv ℝ

theorem band_common_gap (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {j : Plane →ₗᵢ[ℝ] E3} {a L : ℝ} {u : ℝ → Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    bandCommonList T c e a L j u →
    ∀ z ∈ ball (0:Plane) (1/2),
      (∀ s ∈ bandAtoms T c e L, ∀ t ∈ bandAtoms T c e L,
        ‖D (u t) z - D (u s) z‖ ≤ C * (|t-s| * ‖c‖/a)) ∧
      ∀ t ∈ bandAtoms T c e L, ‖D (u t) z‖ ≤ 54 * ‖z‖ + C * (L*‖c‖/a) := by
  obtain ⟨l,hl,hsys⟩ := tube_fixed_system he hs hG hk hsub
  obtain ⟨C,hC,hgap⟩ := dt_gap hl (inv_pos.mpr hl)
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T Ω hT hp hstat hstable c e j a L u ha ha' hball hlst z hz
  obtain ⟨hn,hj,_,h0,_,hd0,hu,ho⟩ := hlst
  obtain ⟨_,hh,hf,hd,hell,h⟩ := hsys hT hp hstat hstable ha ha' hball hn hj
  let A := bandAtoms T c e L
  have H (s) (hs : s ∈ A) (t) (ht : t ∈ A) (hlt : s < t) :
      ‖D (u t) z - D (u s) z‖ ≤ C * (|t-s| * ‖c‖/a) := by
    obtain ⟨hu₁,he₁,hb₁,hdu₁⟩ := hu s hs
    obtain ⟨hu₂,he₂,hb₂,hdu₂⟩ := hu t ht
    obtain ⟨hc₁,hd₁,hm₁,heq₁⟩ := h _ hu₁ hb₁ hdu₁
    obtain ⟨hc₂,hd₂,hm₂,heq₂⟩ := h _ hu₂ hb₂ hdu₂
    have H' := hgap _ hh hf hd hell 0 e (1/2) j (u s) (u t) (by norm_num) (by norm_num)
      hn (fun z => (hj _).mpr ⟨z,rfl⟩) ⟨hc₁,hd₁,hm₁,fun z hz => Or.inl (heq₁ z hz)⟩
      ⟨hc₂,hd₂,hm₂,fun z hz => Or.inl (heq₂ z hz)⟩ (fun w hw => ho w hw hs ht hlt)
    have H'' := (H'.1.1 z hz).2
    have hz' := ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz
    rw [fderiv_sub ((hc₂ _ hz').differentiableAt (by decide))
      ((hc₁ _ hz').differentiableAt (by decide))] at H''
    rw [abs_of_pos (sub_pos.mpr hlt),sub_mul,sub_div,← he₂,← he₁]
    exact H''
  have H' (s) (hs : s ∈ A) (t) (ht : t ∈ A) :
      ‖D (u t) z - D (u s) z‖ ≤ C * (|t-s| * ‖c‖/a) := by
    rcases lt_trichotomy s t with h|rfl|h
    · exact H s hs t ht h
    · simp
    rw [norm_sub_rev,abs_sub_comm]
    exact H t ht s hs h
  refine ⟨H',?_⟩
  intro t ht
  have h₁ := H' 0 h0 t ht
  rw [sub_zero] at h₁
  have h₂ := hd0 z (ball_subset_ball (by norm_num) hz)
  have h₃ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht.1 (norm_nonneg c)) ha.le) hC.le
  exact (norm_le_norm_sub_add (D (u t) z) (D (u 0) z)).trans
    ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))

end RemovableSingularityLean.Weights
