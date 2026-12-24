/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapEquation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Regularity of a compact family of graph variations

§2 of `gaplemma` in a continuous tangent frame. The graph jet and its
directional derivative vary continuously with the frame. Compactness gives
a common time interval on which the ambient integrand is C¹ at the jets.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

private theorem continuous_gapFrameCofactor : Continuous gapFrameCofactor := by
  let M : Shape ≃ₗ[ℝ] Plane →L[ℝ] Plane :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have ht : Continuous (fun A : Shape => A.adjugate.transpose) :=
    continuous_id.matrix_adjugate.matrix_transpose
  exact M.toLinearMap.continuous_of_finiteDimensional.comp ht

/-- Continuity of the polynomial jet and its differential applied to the
variation. The two coordinate derivatives suffice by linearity. -/
private theorem continuousOn_gapJet_family
    {Y T W : Type*} [TopologicalSpace Y] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {s : Set Y} {X n : Y → W} {i : Y → T →ₗᵢ[ℝ] W} {D : Y → T →L[ℝ] T}
    {b c : Y → ℝ} {w v : Y → ℝ × T}
    (hX : ContinuousOn X s) (hn : ContinuousOn n s)
    (hi : ContinuousOn (fun x => (i x).toContinuousLinearMap) s)
    (hD : ContinuousOn D s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (hw : ContinuousOn w s) (hv : ContinuousOn v s) :
    let J := fun x => gapJet (X x) (n x) (i x) (D x) (b x) (c x)
    ContinuousOn (fun x => J x (w x)) s ∧
      ContinuousOn (fun x => fderiv ℝ (J x) (w x) (v x)) s := by
  intro J
  have hDw := hD.clm_apply hw.snd
  constructor
  · have hdet : ContinuousOn (fun x => 1 + (w x).1 * b x + (w x).1 ^ 2 * c x) s :=
      (continuousOn_const.add (hw.fst.mul hb)).add ((hw.fst.pow 2).mul hc)
    exact (hX.add (hw.fst.smul hn)).prodMk
      ((hdet.smul hn).sub (hi.clm_apply (hw.snd.add (hw.fst.smul hDw))))
  · have hz : ContinuousOn (fun x => fderiv ℝ (J x) (w x) (1, 0)) s := by
      simp only [J, fderiv_gapJet_z]
      have hcoef : ContinuousOn (fun x => b x + 2 * (w x).1 * c x) s :=
        hb.add ((continuousOn_const.mul hw.fst).mul hc)
      exact hn.prodMk ((hcoef.smul hn).sub (hi.clm_apply hDw))
    have hξ : ContinuousOn (fun x => fderiv ℝ (J x) (w x) (0, (v x).2)) s := by
      simp only [J, fderiv_gapJet_xi]
      exact continuousOn_const.prodMk
        (hi.clm_apply (hv.snd.add (hw.fst.smul (hD.clm_apply hv.snd)))).neg
    refine ((hv.fst.smul hz).add hξ).congr ?_
    intro x _
    change fderiv ℝ (J x) (w x) (v x) = (v x).1 • fderiv ℝ (J x) (w x) (1, 0) +
      fderiv ℝ (J x) (w x) (0, (v x).2)
    rw [← map_smul, ← map_add]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero,
      zero_add]

/-- A common closed time interval of regularity is available even when
the family is continuous only relative to the compact set. -/
private theorem exists_gap_compact_interval
    {B Y : Type*} [TopologicalSpace B] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Y → ℝ} {J : ℝ × B → Y} {k : Set B} (hk : IsCompact k)
    (hJ : ContinuousOn J (univ ×ˢ k))
    (hG : ∀ x ∈ k, ContDiffAt ℝ 1 G (J (0, x))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Icc (-δ) δ ×ˢ k, ContDiffAt ℝ 1 G (J p) := by
  let U := {p | ContDiffAt ℝ 1 G (J p)}
  have hU : U ∈ 𝓝ˢ[univ ×ˢ k] ({0} ×ˢ k) := by
    refine mem_nhdsSetWithin_iff_forall.mpr ?_
    rintro ⟨t, x⟩ ⟨ht : t ∈ ({0} : Set ℝ), hx⟩
    rw [mem_singleton_iff] at ht
    subst t
    exact (hJ (0, x) ⟨mem_univ _, hx⟩).tendsto.eventually ((hG x hx).eventually (by simp))
  obtain ⟨u, hu, huU⟩ := generalized_tube_lemma_left isCompact_singleton hk hU
  rw [nhdsSetWithin_singleton, nhdsWithin_univ] at hu
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
  exact ⟨δ, hδ, fun _ hp => huU ⟨hsub hp.1, hp.2⟩⟩

/-- For a fixed continuous variation of the height and slope on a compact
patch, the regularity needed to differentiate the graph energy holds on
one interval around zero. Only the unperturbed jets require a C¹ check. -/
theorem exists_gap_family
    {X n : Plane → Space} {i : Plane → Plane →ₗᵢ[ℝ] Space} {A : Plane → Shape}
    {w v : Plane → ℝ × Plane} {G : Space × Space → ℝ} {k : Set Plane}
    (hk : IsCompact k) (hX : ContinuousOn X k) (hn : ContinuousOn n k)
    (hi : ∀ a, ContinuousOn (fun x => i x a) k) (hA : ContinuousOn A k)
    (hw : ContinuousOn w k) (hv : ContinuousOn v k)
    (hG : ∀ x ∈ k, ContDiffAt ℝ 1 G (gapJet (X x) (n x) (i x)
      (gapFrameCofactor (A x)) (A x).trace (A x).det (w x))) :
    let L := gapFrameDensity G X n i A
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ k, ∀ t ∈ Icc (-δ) δ, DifferentiableAt ℝ (L x) (w x + t • v x)) ∧
      (∀ t ∈ Icc (-δ) δ, ContinuousOn (fun x => L x (w x + t • v x)) k) ∧
      ContinuousOn (fun p : ℝ × Plane =>
        fderiv ℝ (L p.2) (w p.2 + p.1 • v p.2) (v p.2)) (Icc (-δ) δ ×ˢ k) := by
  intro L
  let J := fun x => gapJet (X x) (n x) (i x) (gapFrameCofactor (A x)) (A x).trace (A x).det
  have he (x : Plane) : L x = G ∘ J x := by
    funext q
    unfold J
    rw [Function.comp_apply, gapJet_eq_of_frame]
    rfl
  let u := fun p : ℝ × Plane => w p.2 + p.1 • v p.2
  let K := (univ : Set ℝ) ×ˢ k
  have hm : MapsTo Prod.snd K k := fun _ hp => hp.2
  have hi' : ContinuousOn (fun x => (i x).toContinuousLinearMap) k :=
    continuousOn_clm_apply.mpr hi
  have hA' := hA.comp' continuousOn_snd hm
  have hv' := hv.comp' continuousOn_snd hm
  have hu : ContinuousOn u K :=
    (hw.comp' continuousOn_snd hm).add (continuousOn_fst.smul hv')
  let j := fun p : ℝ × Plane => J p.2 (u p)
  have hjet : ContinuousOn j K ∧
      ContinuousOn (fun p => fderiv ℝ (J p.2) (u p) (v p.2)) K :=
    continuousOn_gapJet_family (i := fun p : ℝ × Plane => i p.2)
      (hX.comp' continuousOn_snd hm) (hn.comp' continuousOn_snd hm)
      (hi'.comp' continuousOn_snd hm) (continuous_gapFrameCofactor.comp_continuousOn' hA')
      (continuous_id.matrix_trace.comp_continuousOn' hA')
      (continuous_id.matrix_det.comp_continuousOn' hA') hu hv'
  obtain ⟨δ, hδ, hreg⟩ := exists_gap_compact_interval (G := G) hk hjet.1
    (fun x hx => by simpa only [j, u, zero_smul, add_zero] using hG x hx)
  let B := Icc (-δ) δ ×ˢ k
  have hsub : B ⊆ K := fun _ hp => ⟨mem_univ _, hp.2⟩
  have hJ (x : Plane) : Differentiable ℝ (J x) :=
    (contDiff_gapJet _ _ _ _ _ _).differentiable (by simp)
  have hc := hjet.1.mono hsub
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · intro x hx t ht
    rw [he]
    exact ((hreg (t, x) ⟨ht, hx⟩).differentiableAt one_ne_zero).comp
      (f := J x) (u (t, x)) (hJ x _)
  · intro t ht
    have hc' : ContinuousOn (fun p => G (j p)) B :=
      fun p hp => (hreg p hp).continuousAt.comp_continuousWithinAt (hc p hp)
    simp_rw [he]
    exact hc'.comp' (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)
  · have hd : ContinuousOn (fun p => fderiv ℝ G (j p)) B :=
      fun p hp => ((hreg p hp).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (hc p hp)
    refine (hd.clm_apply (hjet.2.mono hsub)).congr ?_
    intro p hp
    dsimp only
    rw [he, fderiv_comp (u p) ((hreg p hp).differentiableAt one_ne_zero) (hJ p.2 _)]
    rfl

end RemovableSingularityLean.LocalGeometry
