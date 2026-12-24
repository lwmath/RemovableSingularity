/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHAssemble
import RemovableSingularityLean.LocalGeometry.NHSmall
import RemovableSingularityLean.LocalGeometry.NHShift
import RemovableSingularityLean.LocalGeometry.NHLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform first order estimates for a transverse intersection

§2. Only the vertical difference, the gradient difference and
the transverse height are small at the outset. The first derivative
estimate makes the horizontal displacement Lipschitz at the same scale.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem nh_estimate {H K r R γ : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hr : r ≤ R) (hR : R ≤ 1) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {u v t a : E → ℝ} {N : E → E} {b : ℝ},
      0 < b → b ≤ 1 →
      let V := ball (0 : E) r
      let U := ball (0 : E) R
      let g := fun x => t x • N x
      (∀ x ∈ V, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ U, ContDiffAt ℝ 2 v x) → (∀ x ∈ U, ‖D v x‖ ≤ 1) →
      nhBound U γ H (D (D v)) →
      (∀ x ∈ V, ContDiffAt ℝ 1 N x ∧ ContDiffAt ℝ 1 a x) →
      nhBound V γ H N → nhBound V γ H a → nhBound V γ H (D N) → nhBound V γ H (D a) →
      nhBound V γ (K*b) (D (v-u)) →
      (∀ x ∈ V, ContDiffAt ℝ 1 t x ∧ ‖N x‖ ≤ 1 ∧ ‖t x‖ ≤ K*b ∧ x+g x ∈ U ∧
        u x + t x * a x = v (x+g x) ∧ 1/2 ≤ a x - D v (x+g x) (N x)) →
      nhBound V γ (C*b) t ∧ nhBound V γ (C*b) (D t) ∧
      (∀ x ∈ V, ‖g x‖ ≤ C*b) ∧ ∀ x ∈ V, ∀ y ∈ V, ‖g x-g y‖ ≤ C*b*dist x y := by
  let M := 2*K*(1+3*H)
  have hm : 0 < M := by unfold M; positivity
  let L := K + 2*M + K*H
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨J,hJ,hshift⟩ := nh_shift hH hl hr hR hγ hγ'
  obtain ⟨C,hC,hjoin⟩ := nh_assemble (by positivity : 0 < 1+2*H) hl hJ
  refine ⟨max C L,hC.trans_le (le_max_left ..),?_⟩
  intro u v t a N b hb hb' V U g hu hv hs hh hd hn ha hdn hda hw ht
  have hsub : V ⊆ U := ball_subset_ball hr
  let P := fun x => D v (x + g x)
  have he (x) (hx : x ∈ V) :
      D t x = (a x - P x (N x))⁻¹ • (D (v-u) x + (P x - D v x) +
        t x • ((P x).comp (D N x) - D a x)) :=
    nh_derivative (hu x hx) (hv _ (ht x hx).2.2.2.1) (hv _ (hsub hx))
      (ht x hx).1 (hd x hx).1 (hd x hx).2
      ((isOpen_ball.eventually_mem hx).mono fun z hz => (ht z hz).2.2.2.2.1) (ht x hx).2.2.2.2.2
  have hdt (x) (hx : x ∈ V) : ‖D t x‖ ≤ M*b :=
    nh_derivative_bound hH hK hb (hsub hx) (ht x hx).2.2.2.1 hv hh.1
      (hs _ (ht x hx).2.2.2.1) (ht x hx).2.1 (hdn.1 x hx) (hda.1 x hx)
      (ht x hx).2.2.1 (hw.1 x hx) (ht x hx).2.2.2.2.2 (he x hx)
  have hkl : K ≤ L := by unfold L; linarith [mul_pos hK hH]
  have hlt : nhBound V γ (L*b) t :=
    nh_mono (nh_lip_bound (hr.trans hR) hγ hγ' (fun x hx => (ht x hx).1)
      (fun x hx => (ht x hx).2.2.1) hdt)
      (by unfold L; linarith only [show 0 < K*H*b by positivity])
  have hg (x) (hx : x ∈ V) : ‖g x‖ ≤ L*b := by
    unfold g
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ht x hx).2.1).trans (hlt.1 x hx)
  have hgl (x) (hx : x ∈ V) (y) (hy : y ∈ V) : ‖g x - g y‖ ≤ L*b*dist x y := by
    refine le_trans (nh_displacement (fun z hz => ⟨(ht z hz).1,(ht z hz).2.2.1,hdt z hz⟩)
      (fun z hz => ⟨(hd z hz).1,(ht z hz).2.1,hdn.1 z hz⟩) x hx y hy) ?_
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    unfold L
    linarith only [mul_pos hK hb, mul_pos hm hb]
  have hq := hshift v g b hb hb' hv hh (fun x hx => (ht x hx).2.2.2.1) hg hgl
  have hp : nhBound V γ (1+2*H) (fun x => P x - (P x - D v x)) := by
    simp only [sub_sub_cancel]
    exact nh_lip_bound (hr.trans hR) hγ hγ'
      (fun x hx => (hv x (hsub hx)).fderiv_right le_rfl) (fun x hx => hs x (hsub hx))
      (fun x hx => hh.1 x (hsub hx))
  have HH : H ≤ 1+2*H := by linarith
  have hdt' := hjoin hb hb' (nh_mono hn HH) (nh_mono ha HH) (nh_mono hdn HH)
    (nh_mono hda HH) hp hlt (nh_mono hw (mul_le_mul_of_nonneg_right hkl hb.le)) hq
    (fun x hx => (ht x hx).2.2.2.2.2) he
  have hh' := mul_le_mul_of_nonneg_right (le_max_right C L) hb.le
  exact ⟨nh_mono hlt hh', nh_mono hdt' (mul_le_mul_of_nonneg_right (le_max_left ..) hb.le),
    fun x hx => (hg x hx).trans hh', fun x hx y hy =>
      (hgl x hx y hy).trans (mul_le_mul_of_nonneg_right hh' dist_nonneg)⟩

end RemovableSingularityLean.LocalGeometry
