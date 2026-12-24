/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterMass
public import RemovableSingularityLean.Weights.BandPathPrevious
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing a vertical atom to its normal hit

§6. The graph segment gives one path for both
the log mass and field estimates, even for an inactive normal label.
The bound uses the previous weight on its own domain.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "I" => Icc (0:ℝ) 1

theorem band_line_oscillation {S : Set E3} {c e : E3} {a L : ℝ} {j : Plane →ₗᵢ[ℝ] E3}
    {u : ℝ → Plane → ℝ} {y w : Plane} {r t b τ : ℝ}
    {M θ B γ η H ℓ : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) (hθ : |θ| ≤ 1) (hB : 0 ≤ B)
    (hZ : ∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B)
    (hm : bandPathModulus S (countDomain S M δ i) (bandZ S W θ) γ η H)
    (ha : 0 < a) (h : bandCommonList S c e a L j u)
    (ht : t ∈ bandAtoms S c e L)
    (hy : y ∈ ball 0 1) (hz : y + τ • w ∈ ball 0 1)
    (heq : u r y + τ*b = u t (y + τ • w))
    (hℓ : 0 < ℓ) (hη : ℓ ≤ η) (hsmall : 2*ℓ ≤ 1/16384) :
    let x := c + a • (j y + u r y • e)
    let v := c + a • (j y + u t y • e)
    let z := bandPoint x (j w + b • e) (a*τ/‖x‖)
    let D := cappedRadius S (‖v‖ / 100) v
    0 < ‖x‖ → v ∈ countInterior S M δ i → 3*a*(|τ| *‖w‖) ≤ ℓ*D →
      0 < W v ∧ 0 < W z ∧ |log (W z) - log (W v)| ≤ 8*(B+1)*ℓ ∧
        relativeCurvatureRadius S v * ‖bandZ S W θ v - bandZ S W θ z‖ ≤ H * ℓ^γ := by
  intro x v z D hx hv hlen
  have hd : 0 < D := cappedRadius_pos hs (div_pos hv.1.2.1 (by norm_num)) hv.1.1
  have hg := (h.2.2.2.2.2.2.1 t ht).1
  obtain ⟨X,h₀,h₁,hX,hD,hvel⟩ := band_graph_segment h.1 ha hg le_rfl hy hz
  change X 0 = v at h₀
  have he : X 1 = z := by
    rw [h₁]
    unfold z bandPoint
    rw [div_mul_cancel₀ _ hx.ne']
    unfold x
    rw [mul_smul a τ,add_assoc,← smul_add,smul_add τ,add_add_add_comm,
      ← map_smul,← map_add,← mul_smul,← add_smul,heq]
  have hS : MapsTo X I S := by
    intro t ht
    obtain ⟨q,hq,hq'⟩ := hX ht
    rw [← hq']
    exact (hg.2.2 q hq).1
  have hvel' (t) (ht : t ∈ I) : ‖derivWithin X I t‖ ≤ ℓ*D := by
    refine (hvel t ht).trans ?_
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact hlen
  let R := 2*ℓ*D
  have hR : 0 < R := by unfold R; positivity
  have hcap : R ≤ D/16384 :=
    (mul_le_mul_of_nonneg_right hsmall hd.le).trans_eq (by ring)
  let A : ℝ≥0 := ⟨ℓ*D,by positivity⟩
  have hLip : LipschitzOnWith A X I :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le hD hvel'
  have hdist (t) (ht : t ∈ I) : intrinsicEDist S v (X t) < ENNReal.ofReal R := by
    have hu : Icc (0:ℝ) t ⊆ I := Icc_subset_Icc_right ht.2
    have hh := intrinsicEDist_le_of_lipschitzOnWith ht.1 (hS.mono_left hu) (hLip.mono hu)
    rw [h₀] at hh
    refine hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr ?_)
    exact (mul_le_of_le_one_right A.coe_nonneg ht.2).trans_lt
      (show ℓ*D < 2*ℓ*D by linarith only [mul_pos hℓ hd])
  have hmem : MapsTo X I (countDomain S M δ i) := fun t ht =>
    (band_interior_ball hs hp hv (hS ht)
      ((hdist t ht).trans_le (ENNReal.ofReal_le_ofReal hcap))).1
  have h0 := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hmod := hm X hmem hD ℓ hℓ hη (by rw [h₀]; exact hvel')
  rw [h₀,he] at hmod
  refine ⟨hw _ (h₀ ▸ hmem h0),hw _ (he ▸ hmem h1),?_,hmod⟩
  let K : ℝ≥0 := ⟨4*(B+1)/D,by positivity⟩
  have hK : 0 < (K : ℝ) := by change 0 < 4*(B+1)/D; positivity
  have hh : dist (log (W v)) (log (W z)) ≤ (K : ℝ) * R := by
    refine band_path_lip (f := fun z => log (W z)) hR (he ▸ hdist 1 h1) ?_
    intro z hz hz'
    obtain ⟨ha,hb⟩ := band_interior_ball hs hp hv hz
      (hz'.trans_le (ENNReal.ofReal_le_ofReal hcap))
    apply band_log_lip hs ha (hw z ha) hreg hθ (hZ z ha)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hb hK.le)
    change B + 1 < D / 2 * (4 * (B+1) / D)
    field_simp
    linarith
  rw [abs_sub_comm,← Real.dist_eq]
  exact hh.trans_eq (by change 4*(B+1)/D * (2*ℓ*D) = _; field_simp; ring)

end RemovableSingularityLean.Weights
