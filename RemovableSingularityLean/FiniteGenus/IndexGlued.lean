/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarDeterminants
public import RemovableSingularityLean.FiniteGenus.CollarSeam
public import RemovableSingularityLean.FiniteGenus.IndexWinding
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Small-circle phase increments at the zeros of the extended field

§3. Use the fixed projection charts on the base and regular
boundary parameters on the collar. The winding is computed in the two kinds
of field coordinates. The global tangent-bundle identification and
the Euler formula remain separate steps.
-/

public section

open Set Metric Filter Topology ContinuousMap
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

private theorem collar_phase_continuous {D Y : Set E3} {X η : E3 → E3} {c : ℝ}
    (hv : ContinuousOn (gluedField X η c) (collaredCut D Y))
    {γ : ℝ → E3} {s a : ℝ} (hc : ContDiffAt ℝ 2 γ s) (hn : deriv γ s ≠ 0)
    (hy : ∀ᶠ u in 𝓝 s, γ u ∈ Y) (ha : a = 1 / 2) :
    ∀ᶠ p in 𝓝 (s, a), ContinuousAt (collarInParameter X η γ) p := by
  let V := gluedField X η c
  have ha0 : 0 < a := by rw [ha]; norm_num
  have ha1 : a < 1 := by rw [ha]; norm_num
  have hd : ContDiffAt ℝ 1 (deriv γ) s := hc.derivWithin (by norm_num)
  have ht : Tendsto Prod.fst (𝓝 (s, a)) (𝓝 s) := continuousAt_fst
  have ht' : Tendsto Prod.snd (𝓝 (s, a)) (𝓝 a) := continuousAt_snd
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, a), γ p.1 ∈ Y ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    (ht.eventually hy).and
      (ht'.eventually (Ioo_mem_nhds ha0 ha1))
  filter_upwards [he.eventually_nhds, ht.eventually (hc.eventually (by norm_num)),
    ht.eventually (hd.eventually (by norm_num)),
    ht.eventually (hd.continuousAt.eventually_ne hn)] with p hp hγ hγ' hne
  have h₁ : ContinuousAt (fun z : ℝ × ℝ => γ z.1) p := hγ.continuousAt.comp continuousAt_fst
  have h₂ : ContinuousAt (fun z : ℝ × ℝ => deriv γ z.1) p :=
    hγ'.continuousAt.comp continuousAt_fst
  have hi := h₂.norm.inv₀ (norm_ne_zero_iff.mpr hne)
  have hη : ContinuousAt (fun z : ℝ × ℝ => η (γ z.1)) p := by
    have hu : ∀ᶠ z : ℝ × ℝ in 𝓝 p, (γ z.1, (1 : ℝ)) ∈ collaredCut D Y :=
      hp.mono fun _ h => Or.inr ⟨h.1, zero_le_one, le_rfl⟩
    have hg := (hv _ hu.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(h₁.prodMk continuousAt_const).tendsto, hu⟩)
    simpa only [ContinuousAt, Function.comp_def, gluedField_outer] using hg
  have hV : ContinuousAt (fun z : ℝ × ℝ => collarVector X η (γ z.1, z.2)) p := by
    have hu : ∀ᶠ z : ℝ × ℝ in 𝓝 p, (γ z.1, z.2) ∈ collaredCut D Y :=
      hp.mono fun _ h => Or.inr ⟨h.1, h.2.1.le, h.2.2.le⟩
    have hg := (hv _ hu.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(h₁.prodMk continuousAt_snd).tendsto, hu⟩)
    apply (show ContinuousAt (fun z : ℝ × ℝ => V (γ z.1, z.2)) p from hg).congr
    filter_upwards [hp] with z hz
    exact ite_eq_right hz.2.1.ne'
  exact (hi.mul (hV.inner (𝕜 := ℝ) (hi.smul h₂))).prodMk (hV.inner (𝕜 := ℝ) hη)

variable {S : Set E3} {hs : embedded_surface S} {U : E3 × E3 → ℝ} {e : E3}
variable {R t δ c : ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "u" => (fun x : E3 => U (x, e))
local notation "X" => cutField hs u 1
local notation "g" => roundedCut u t R δ
local notation "D" => (Set.ofPred fun x : E3 => x ∈ S ∧ g x ≤ 0)
local notation "Y" => (Set.ofPred fun x : E3 => x ∈ S ∧ g x = 0)
local notation "η" => outerNormal hs g
local notation "M" => collaredCut D Y
local notation "V" => gluedField X η c
local notation "F" => (Set.ofPred fun z : E3 × ℝ => z ∈ M ∧ V z = 0)
local notation "B" => rim_critical S 0 R u
local notation "Z" => surface_critical S 0 R u
local notation "K" => (Set.ofPred fun x : E3 => x ∈ Z ∧ t ≤ u x)

/-- For the actual positive cut the integers in the count are realized
by continuous phase lifts of the two kinds of local field maps. The
calculation is intrinsic to those coordinates. No Euler equality or
differentiable atlas on the whole seam is asserted. -/
theorem boundary_faces.glued_zero_winding
    (hfaces : boundary_faces hs R X η Y)
    (hR : 0 < R) (hr : regular_radius S 0 R) (hδ : 0 < δ) (hc : 0 < c)
    (hn : ∀ x ∈ Y, X x ≠ 0 ∧ ‖η x‖ = 1)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ x ∈ Z, dist x 0 < R)
    (hsimple : ∀ q ∈ B, simple_spherical_rim_zero S R U e q.val)
    {φ : E3 → Plane → E3} {Q : E3 → E3 →L[ℝ] Plane}
    (hdet : ∀ x ∈ Z, let P := fun a => Q x (V (φ x a, 0))
                     P 0 = 0 ∧ ContDiffAt ℝ 1 P 0 ∧ (fderiv ℝ P 0).det < 0)
    (hchart : ∀ x ∈ Z, (∃ n, normal_chart S x n (φ x)) ∧
      (∀ᶠ a in 𝓝 0, Q x (φ x a - x) = a) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → φ x (Q x (y - x)) = y)
    (hstrict : ∀ x ∈ Z, t ≤ u x → g x < 0)
    (hv : ContinuousOn V M)
    (h : (F).Finite)
    (hsum : ∀ J : E3 × ℝ → ℝ, (∀ x ∈ K, J (x, 0) < 0) →
      (∑ z ∈ h.toFinset, determinant_sign (J z)) ≤ ((B).ncard : ℤ) - (K).ncard) :
    ∃ I : E3 × ℝ → ℤ,
      (∀ x ∈ K, let P := fun a => Q x (V (φ x a, 0))
                (x, 0) ∈ F ∧ g x < 0 ∧
                (∃ n, normal_chart S x n (φ x)) ∧ I (x, 0) = -1 ∧
                ∀ b : ℂ ≃L[ℝ] Plane, winds_at_zero (fun z => b.symm (P (b z))) (I (x, 0))) ∧
      (∀ z ∈ F, z.2 ≠ 0 → z.2 = 1 / 2 ∧ ∃ (γ : ℝ → E3) (s : ℝ),
        γ s = z.1 ∧ ContDiffAt ℝ 2 γ s ∧ deriv γ s ≠ 0 ∧ (∀ᶠ r in 𝓝 s, γ r ∈ Y) ∧
        let P := collarInParameter X η γ
        I z = determinant_sign (deriv (rimComponent X γ) s) ∧
        ∀ b : ℂ ≃L[ℝ] (ℝ × ℝ), winds_at_zero
          (fun w => b.symm (P ((s, z.2) + b w))) (I z)) ∧
      (∀ z ∈ F, z.2 = 0 → z.1 ∈ K) ∧
      (∑ z ∈ h.toFinset, I z) ≤ ((B).ncard : ℤ) - (K).ncard := by
  obtain ⟨J, hj, hj', _, hbound⟩ :=
    hfaces.glued_zero_determinants hR hr hδ hc hn hN hoff hsimple (φ := φ) (Q := Q) hdet h hsum
  refine ⟨fun z => determinant_sign (J z), ?_, ?_, ?_, hbound⟩
  · intro x hx P
    obtain ⟨h0, hp, hneg⟩ := hdet x hx.1
    dsimp only
    rw [hj]
    have hg := hstrict x hx.1 hx.2
    have hzero : (x, 0) ∈ F := by
      refine ⟨Or.inl ⟨⟨hx.1.1.1, hg.le⟩, rfl⟩, ?_⟩
      rw [gluedField_base, seamField_eq_zero hc]
      exact (cutField_zero_iff hs hx.1.1 one_ne_zero).mpr hx.1
    refine ⟨hzero, hg, (hchart x hx.1).1, ?_, ?_⟩
    · simp [determinant_sign, hneg, hneg.not_gt]
    intro b
    simpa only [zero_add] using index_winding b h0
      ((hp.eventually (by norm_num)).mono fun _ hy => hy.continuousAt)
      (hp.differentiableAt one_ne_zero) hneg.ne
  · intro z hz hne
    obtain ⟨ha, γ, s, hγ, hg, hd, hy, h0, hdiff, heq, hjne, hi⟩ := hj' z hz hne
    refine ⟨ha, γ, s, hγ, hg, hd, hy, hi, ?_⟩
    intro b
    have he : J z = (fderiv ℝ (collarInParameter X η γ) (s, z.2)).det :=
      heq.trans (index_det_pair _).symm
    dsimp only
    rw [he]
    exact index_winding b h0 (collar_phase_continuous hv hg hd hy ha) hdiff
      (he.symm.trans_ne hjne)
  · rintro ⟨x, a⟩ hz ha
    change a = 0 at ha
    subst a
    have hx : x ∈ D := hz.1.elim (fun h => h.1) (fun h => ⟨h.1.1, h.1.2.le⟩)
    have hw := roundedCut_subset hδ hx
    have hzero : V (x, 0) = 0 := hz.2
    rw [gluedField_base, seamField_eq_zero hc] at hzero
    exact ⟨(cutField_zero_iff hs hw.1 one_ne_zero).mp hzero, hw.2⟩

/-- On one common rounded cut and with one cutoff, all retained
saddles are actual interior zeros and all added zeros lie at height
one half. The small-circle windings are evaluated on the field maps
themselves. Both the sum bound and the seam coordinates refer to
that same field. -/
theorem collared_saddle_winding (hs : embedded_surface S) {ℓ : ℝ → E3 → ℝ}
    (h0 : (0 : E3) ∉ S) (hR : 0 < R) (hr : regular_radius S 0 R)
    (ht : regular_height S 0 R u t) (hcompact : IsCompact (superlevel S 0 R u t))
    (hu : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 u x)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ x ∈ Z, dist x 0 < R) (hb : (B).Finite) (hk : (K).Finite)
    (hsimple : ∀ q ∈ B, simple_spherical_rim_zero S R U e q.val)
    (hgrad : ∀ x ∈ Z, gradient u x ≠ 0)
    (hgraph : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ℓ (u y) y = 0)
    (hℓ : ∀ x ∈ Z, ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hc : ∀ x ∈ Z, ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x))
    (hτ : ∀ x ∈ Z, fderiv ℝ (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x) (0, 1) < 0)
    (hd : ∀ x ∈ Z, DifferentiableAt ℝ
      (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1) (x, u x))
    (hhess : ∀ x ∈ Z, ∃ (n : E3) (φ : Plane → E3) (b : Module.Basis (Fin 2) ℝ Plane),
      normal_chart S x n φ ∧ (Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (b i) (b j)).det < 0) :
    ∃ (φ : E3 → Plane → E3) (Q : E3 → E3 →L[ℝ] Plane) (d : ℝ), 0 < d ∧
      (∀ x ∈ Z, (∃ n, normal_chart S x n (φ x)) ∧
        (∀ᶠ a in 𝓝 0, Q x (φ x a - x) = a) ∧
        ∀ᶠ y in 𝓝 x, y ∈ S → φ x (Q x (y - x)) = y) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d →
      let Xδ := cutField hs u 1
      let gδ := roundedCut u t R δ
      let Dδ := {x ∈ S | gδ x ≤ 0}
      let Yδ := {x ∈ S | gδ x = 0}
      let Mδ := collaredCut Dδ Yδ
      let ηδ := outerNormal hs gδ
      IsCompact Mδ ∧ Nonempty ((superlevel S 0 R u t) ≃ₕ Mδ) ∧
      (∃ C : ChartedSpace (EuclideanHalfSpace 2) Mδ, ∀ b ∈ C.atlas,
        ∀ w ∈ b.source, (b w).val 0 = 0 ↔ w.val.2 = 1) ∧
      ∃ c : ℝ, 0 < c ∧ (∀ x ∈ Yδ, c < ‖Xδ x‖) ∧
        let Vδ := gluedField Xδ ηδ c
        let Fδ := {z ∈ Mδ | Vδ z = 0}
        ContinuousOn Vδ Mδ ∧ (∀ x ∈ Yδ, collarSplit (ηδ x) (Vδ (x, 1)) = (0, 1)) ∧
        (∃ h : Fδ.Finite,
          ∃ I : E3 × ℝ → ℤ,
            (∀ x ∈ K, let P := fun a => Q x (Vδ (φ x a, 0))
                      (x, 0) ∈ Fδ ∧ gδ x < 0 ∧
                      (∃ n, normal_chart S x n (φ x)) ∧ I (x, 0) = -1 ∧
                      ∀ b : ℂ ≃L[ℝ] Plane, winds_at_zero (fun z => b.symm (P (b z))) (I (x, 0))) ∧
            (∀ z ∈ Fδ, z.2 ≠ 0 → z.2 = 1 / 2 ∧ ∃ (γ : ℝ → E3) (s : ℝ),
              γ s = z.1 ∧ ContDiffAt ℝ 2 γ s ∧ deriv γ s ≠ 0 ∧ (∀ᶠ r in 𝓝 s, γ r ∈ Yδ) ∧
              let P := collarInParameter Xδ ηδ γ
              I z = determinant_sign (deriv (rimComponent Xδ γ) s) ∧
              ∀ b : ℂ ≃L[ℝ] (ℝ × ℝ), winds_at_zero
                (fun w => b.symm (P ((s, z.2) + b w))) (I z)) ∧
            (∀ z ∈ Fδ, z.2 = 0 → z.1 ∈ K) ∧
            (∑ z ∈ h.toFinset, I z) ≤ ((B).ncard : ℤ) - (K).ncard) ∧
        ∀ x, ∀ hx : x ∈ Yδ, ∃ (f : E3 → ℝ) (s : ℝ) (Q : E3 →L[ℝ] ℝ)
            (b : OpenPartialHomeomorph Mδ (EuclideanHalfSpace 2)),
          let P := seamFrame gδ ηδ s Q
          0 < s ∧ (⟨(x, 0), Or.inr ⟨hx, le_rfl, zero_le_one⟩⟩ : Mδ) ∈ b.source ∧
          ContinuousWithinAt (fun z => seamRaw gδ ηδ s Q z (Vδ z)) Mδ (x, 0) ∧
          ContinuousOn P Mδ ∧ ContinuousOn (fun z => P z (Vδ z)) Mδ ∧
          ∀ w ∈ b.source, (b w).val 0 = 1 - (s * gδ w.val.1 + w.val.2) ∧
            (b w).val 1 = Q w.val.1 ∧ defines_surface_at 2 f S w.val.1 ∧
            ((fderiv ℝ f w.val.1).prod (P w.val)).IsInvertible ∧
            fderiv ℝ f w.val.1 (Vδ w.val) = 0 ∧ (P w.val (Vδ w.val) = 0 ↔ Vδ w.val = 0) := by
  have hn (x) (hx : x ∈ S ∩ closedBall (0 : E3) R) :
      ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x :=
    (hN x hx).comp (f := fun y => (y, e)) x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨φ, Q, hchart, hdet⟩ := gluedField_interior_charts hs (p := 0) (R := R)
    («u» := u) (fun x hx => hu x hx.1) hgrad (fun x hx => hn x hx.1) hgraph hℓ hc hτ hd hhess
  obtain ⟨d, hd0, hall⟩ := collared_superlevel_seams hs h0 hR hr ht hcompact hu hn hoff hb hk
  refine ⟨φ, Q, d, hd0, hchart, ?_⟩
  intro δ hδ hsmall Xδ gδ Dδ Yδ Mδ ηδ
  obtain ⟨hM, he, ha, hf, hunit, hstrict, c, hc0, hcut, hv, hout, ⟨h, hsum⟩, hseam⟩ :=
    hall δ hδ hsmall
  refine ⟨hM, he, ha, c, hc0, hcut, hv, hout, ⟨h, ?_⟩, hseam⟩
  exact hf.glued_zero_winding hR hr hδ hc0 hunit hN hoff hsimple (φ := φ) (Q := Q)
    (hdet 1 one_ne_zero c hc0 ηδ) hchart hstrict hv h hsum

end RemovableSingularityLean.FiniteGenus
