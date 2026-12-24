/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassBranch
public import RemovableSingularityLean.OneSidedCurvature.MassBeforeCut
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith

/-!
# Injectivity before the last minimizing parameter

§2 and §4. Splice a competing minimizing path to the forward
extension of a ray. This is still a minimizing path, so agreement on
the final subarc forces agreement all the way back to the center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal

variable {S U : Set E3} {γ β : ℝ → E3} {T t : ℝ}

theorem mass_minimizers_before_cut (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (ht : t ∈ Ioo 0 T)
    (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (he : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T)
    (hm' : MapsTo β (Icc 0 t) S) (hl' : LipschitzOnWith 1 β (Icc 0 t))
    (h0 : γ 0 = β 0) (h1 : γ t = β t) :
    EqOn γ β (Ioo 0 t) := by
  let α := fun r => if r ≤ t then β r else γ r
  have ha (r) (hr : r ≤ t) : α r = β r := ite_eq_left hr
  have hb (r) (hr : t < r) : α r = γ r := ite_eq_right hr.not_ge
  have hmα : MapsTo α (Icc 0 T) S := by
    intro r hr
    rcases le_or_gt r t with h|h
    · rw [ha r h]
      exact hm' ⟨hr.1,h⟩
    · rw [hb r h]
      exact hm hr
  have hcross (r s) (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (h : r ≤ t) (h' : t < s) :
      dist (α r) (α s) ≤ dist r s := by
    rw [ha r h,hb s h']
    refine (dist_triangle _ (β t) _).trans ?_
    have hβ := hl'.dist_le_mul r ⟨hr.1,h⟩ t (right_mem_Icc.mpr ht.1.le)
    have hγ := hl.dist_le_mul t (Ioo_subset_Icc_self ht) s hs
    rw [← h1] at hβ ⊢
    refine (add_le_add hβ hγ).trans ?_
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h'.le),abs_of_nonpos (sub_nonpos.mpr (h.trans h'.le))]
    linarith
  have hlα : LipschitzOnWith 1 α (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    rw [NNReal.coe_one,one_mul]
    rcases le_or_gt r t with h|h <;> rcases le_or_gt s t with k|k
    · rw [ha r h,ha s k]
      simpa only [NNReal.coe_one,one_mul] using hl'.dist_le_mul r ⟨hr.1,h⟩ s ⟨hs.1,k⟩
    · exact hcross r s hr hs h k
    · rw [dist_comm,dist_comm r]
      exact hcross s r hs hr k h
    · rw [hb r h,hb s k]
      simpa only [NNReal.coe_one,one_mul] using hl.dist_le_mul r hr s hs
  have heα : intrinsicEDist S (α 0) (α T) = ENNReal.ofReal T := by
    rw [ha 0 ht.1.le,hb T ht.2,← h0,he]
  obtain ⟨s,hst,hsT⟩ := exists_between ht.2
  have heq : γ =ᶠ[𝓝 s] α :=
    (eventually_gt_nhds hst).mono fun r h => (hb r h).symm
  have hall := mass_minimizers_agree hs hp ho hm hl he hmα hlα heα
    ⟨s,⟨ht.1.trans hst,hsT⟩,heq⟩
  exact fun r hr => (hall ⟨hr.1,hr.2.trans ht.2⟩).trans (ha r hr.2.le)

theorem mass_injective_before_cut {D : Set (ℝ × ℝ)} {P : ℝ × ℝ → E3} {z : E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (h : ∀ q ∈ D, let γ := fun r => P (r,q.2)
      0 < q.1 ∧ γ 0 = z ∧ MapsTo γ (Icc 0 q.1) S ∧ LipschitzOnWith 1 γ (Icc 0 q.1) ∧
        intrinsicEDist S z (P q) = ENNReal.ofReal q.1)
    {v : ℝ → E3} (hin : InjOn v (Prod.snd '' D))
    (hv : ∀ q ∈ D, HasDerivAt (fun r => P (r,q.2)) (v q.2) 0) :
    InjOn P (massBeforeCut D) := by
  rintro ⟨r,a⟩ ⟨ha,T,hT,ha'⟩ ⟨s,b⟩ ⟨hb,_⟩ he
  obtain ⟨hr,_,_,_,hra⟩ := h _ ha
  obtain ⟨hs',hb₀,hmb,hlb,hsb⟩ := h _ hb
  have hrs : r = s :=
    (ENNReal.ofReal_eq_ofReal_iff hr.le hs'.le).mp
      (hra.symm.trans ((congrArg (intrinsicEDist S z) he).trans hsb))
  subst s
  obtain ⟨_,ha₀,hma,hla,hTa⟩ := h _ ha'
  have hTa' : intrinsicEDist S (P (0,a)) (P (T,a)) = ENNReal.ofReal T := by
    change P (0,a) = z at ha₀
    rw [ha₀]
    exact hTa
  have hpath := mass_minimizers_before_cut hs hp ho ⟨hr,hT⟩ hma hla hTa' hmb hlb
    (ha₀.trans hb₀.symm) he
  have hagree : (fun s => P (s,a)) =ᶠ[𝓝[>] (0 : ℝ)] (fun s => P (s,b)) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with u hu
    exact hpath hu
  have ha₁ := ((hv _ ha).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hb₁ := ((hv _ hb).hasDerivWithinAt.congr_of_eventuallyEq hagree
    (ha₀.trans hb₀.symm)).derivWithin (uniqueDiffWithinAt_Ioi 0)
  exact Prod.ext rfl (hin (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    (ha₁.symm.trans hb₁))

end RemovableSingularityLean.OneSidedCurvature
