/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteRadial
import Mathlib.Topology.Homotopy.Lifting

/-!
# The projected disk through the center of the normalized surface

§2 and §3. The projection is a local homeomorphism on the
small-tilt part, with no global injectivity assumption. The individual
radial lifts give a jointly continuous lift of the contraction of the
disk. Its endpoint section agrees locally with the C² inverses.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry ContinuousMap
open scoped RealInnerProductSpace unitInterval

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3} {c : ℝ}
local notation "Q" => i.toContinuousLinearMap.adjoint
local notation "W" => (S ⊓ closedBall (0 : E3) c : Set E3)
local notation "U" => whiteLiftRegion S n c
local notation "B" => ball (0 : Plane) (min (c / 4) (1 / 16))

private theorem white_local_section (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) (x : U) :
    ∃ φ : Plane → E3, φ (Q x.val) = x.val ∧
      (∀ᶠ y in 𝓝 x.val, y ∈ S → φ (Q y) = y) ∧
      ∀ᶠ a in 𝓝 (Q x.val), ContDiffAt ℝ 2 φ a ∧ φ a ∈ U ∧
        Q (φ a) = a ∧ ‖fderiv ℝ φ a‖ ≤ 2 := by
  obtain ⟨hx, hdist, f, hf, htilt⟩ := x.property
  have hg := gap_local_normal_eventually hf
  have hd := hg.self_of_nhds.1.continuousAt
  obtain ⟨φ, hφ, hleft, hright⟩ :=
    white_local_lift hn hi hx hf hd htilt (hg.mono fun _ hy v => (hy.2.2.2 v).mp)
  have hlim : Tendsto φ (𝓝 (Q x.val)) (𝓝 x.val) := by
    simpa only [hφ] using hright.self_of_nhds.1.continuousAt.tendsto
  have ht : ∀ᶠ y in 𝓝 x.val, ‖n - gapLocalNormal f y‖ < 1 / 2 :=
    (continuousAt_const.sub hd).norm.eventually (gt_mem_nhds htilt)
  have hc : ∀ᶠ y in 𝓝 x.val, ‖y‖ < c :=
    continuousAt_id.norm.eventually (gt_mem_nhds hdist)
  refine ⟨φ, hφ, hleft, ?_⟩
  filter_upwards [hright, hlim.eventually hg, hlim.eventually ht, hlim.eventually hc]
    with a ha hg' ht' hc'
  exact ⟨ha.1, ⟨ha.2.1, hc', f, hg'.2.2.1, ht'⟩, ha.2.2⟩

private theorem projection_local_homeomorph (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) :
    IsLocalHomeomorph (Q ∘ (Subtype.val : U → E3)) := by
  let p := Q ∘ (Subtype.val : U → E3)
  have hp : Continuous p := (Q).continuous.comp continuous_subtype_val
  have ho : IsOpenMap p := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨φ, hφ, _, hr⟩ := white_local_section hn hi x
    obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.mp hV
    have hlim : Tendsto φ (𝓝 (Q x.val)) (𝓝 x.val) := by
      simpa only [hφ] using hr.self_of_nhds.1.continuousAt.tendsto
    filter_upwards [hr, hlim.eventually (hT.mem_nhds (show x.val ∈ T from hx))] with a ha ha'
    exact ⟨⟨φ a, ha.2.1⟩, ha', ha.2.2.1⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨φ, _, hl, _⟩ := white_local_section hn hi x
  have he : ∀ᶠ y : U in 𝓝 x, φ (p y) = y.val :=
    ((continuous_subtype_val.tendsto x).eventually hl).mono fun y hy => hy y.property.1
  obtain ⟨V, hV, hv, hx⟩ := _root_.mem_nhds_iff.mp he
  refine ⟨V, hv.mem_nhds hx, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hp.comp continuous_subtype_val) ?_ (ho.comp hv.isOpenMap_subtype_val)⟩
  intro y z h
  exact Subtype.ext (Subtype.ext ((show φ (p y.val) = y.val.val from hV y.property).symm.trans
    ((congrArg φ h).trans (hV z.property))))

private theorem white_continuous_section (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) (h0 : (0 : E3) ∈ S)
    (hbase : ∃ f : E3 → ℝ, defines_surface_at 2 f S 0 ∧ n = gapLocalNormal f 0)
    (hc : 0 < c) (hw : IsCompact W) (hk : ∀ x ∈ W, gapBaseCurvature S x ≤ 2) :
    ∃ φ : Plane → E3, φ 0 = 0 ∧ ContinuousOn φ B ∧ ∀ a ∈ B, φ a ∈ U ∧ Q (φ a) = a := by
  classical
  choose γ hγ hcγ hpath using fun a : B =>
    white_radial_lift hs hn hi h0 hbase hc hw hk (mem_ball_zero_iff.mp a.property)
  let p := Q ∘ (Subtype.val : U → E3)
  let F : C(I × B, Plane) := ⟨fun z => z.1.val • z.2.val, by fun_prop⟩
  let G : I × B → U := fun z => ⟨γ z.2 z.1.val, (hpath _ _ z.1.property).1⟩
  have he : p ∘ G = F := funext fun z => (hpath _ _ z.1.property).2
  have hinit : Continuous (fun a : B => G (0, a)) := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun a => γ a 0)
    simp_rw [hγ]
    exact continuous_const
  have hline (a : B) : Continuous (fun t : I => G (t, a)) := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact continuousOn_iff_continuous_domRestrict.mp (hcγ a)
  have hl : IsLocalHomeomorph p := projection_local_homeomorph hn hi
  have hG := hl.continuous_lift (T2Space.isSeparatedMap p) F he hinit hline
  let φ := fun a : Plane => if h : a ∈ B then (G (1, ⟨a, h⟩)).val else 0
  have hφ (a : B) : φ a.val = (G (1, a)).val := dite_eq_left a.property
  have hsec (a : B) : Q (G (1, a)).val = a.val := by
    exact (hpath a 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).2.trans (one_smul _ _)
  have h0B : (0 : Plane) ∈ B := mem_ball_self (by positivity)
  let o : B := ⟨0, h0B⟩
  have ho : (fun t : I => G (t, o)) = (fun _ : I => G (0, o)) := by
    apply (T2Space.isSeparatedMap p).eq_of_comp_eq hl.isLocallyInjective
      (hline o) continuous_const _ 0 rfl
    funext t
    change Q (γ o t.val) = Q (γ o 0)
    rw [(hpath _ _ t.property).2, hγ, map_zero]
    exact smul_zero _
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact (hφ o).trans ((congrArg Subtype.val (congrFun ho 1)).trans (hγ o))
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (hG.comp (continuous_const.prodMk continuous_id))).congr
      (fun a => (hφ a).symm)
  · intro a ha
    rw [show φ a = _ from hφ ⟨a, ha⟩]
    exact ⟨(G _).property, hsec _⟩

/-- A single graph over the full disk with a quantitative derivative
bound. The final inverse identity is local on the original surface,
so the statement permits other sheets in the window. -/
theorem white_projected_disk (hs : embedded_surface S) (h0 : (0 : E3) ∈ S)
    (hc : 0 < c) (hw : IsCompact W) (hk : ∀ x ∈ W, gapBaseCurvature S x ≤ 2) :
    ∃ (n : E3) (i : Plane →ₗᵢ[ℝ] E3) (φ : Plane → E3),
      let P := i.toContinuousLinearMap.adjoint
      (∃ f : E3 → ℝ, defines_surface_at 2 f S 0 ∧ n = gapLocalNormal f 0) ∧
      ‖n‖ = 1 ∧ (∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) ∧ LipschitzWith 1 P ∧ φ 0 = 0 ∧
      ∀ a ∈ B, ContDiffAt ℝ 2 φ a ∧ ‖fderiv ℝ φ a‖ ≤ 2 ∧ φ a ∈ W ∧ P (φ a) = a ∧
        ∀ᶠ y in 𝓝 (φ a), y ∈ S → φ (P y) = y := by
  obtain ⟨f, hf⟩ := hs _ h0
  let n := gapLocalNormal f 0
  obtain ⟨_, hn, _, ht⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨_, hchart⟩ := FiniteGenus.normal_chart_of_equation h0 hf hn ht
  obtain ⟨j, _, hj⟩ := hchart.2.2.2.2.2.1
  obtain ⟨φ, hφ, hcont, hP⟩ := white_continuous_section hs hn hj h0 ⟨f, hf, rfl⟩ hc hw hk
  refine ⟨n, j, φ, ?_⟩
  intro P
  refine ⟨⟨f, hf, rfl⟩, hn, hj, white_projection_lipschitz j, hφ, ?_⟩
  intro a ha
  obtain ⟨hU, he⟩ := hP a ha
  obtain ⟨ψ, _, hleft, hright⟩ := white_local_section hn hj ⟨φ a, hU⟩
  change ∀ᶠ y in 𝓝 (φ a), y ∈ S → ψ (P y) = y at hleft
  change ∀ᶠ b in 𝓝 (P (φ a)), _ at hright
  rw [show P (φ a) = a from he] at hright
  have hb : ∀ᶠ b in 𝓝 a, b ∈ B := isOpen_ball.mem_nhds ha
  have hca := hcont.continuousAt (isOpen_ball.mem_nhds ha)
  have heq : φ =ᶠ[𝓝 a] ψ := by
    filter_upwards [hb, hca.eventually hleft] with b h h'
    have hh := h' (hP b h).1.1
    rwa [show P (φ b) = b from (hP b h).2, eq_comm] at hh
  refine ⟨hright.self_of_nhds.1.congr_of_eventuallyEq heq, ?_,
    ⟨hU.1, mem_closedBall_zero_iff.mpr hU.2.1.le⟩, he, ?_⟩
  · rw [heq.fderiv_eq (𝕜 := ℝ)]
    exact hright.self_of_nhds.2.2.2
  · have hp : Tendsto P (𝓝 (φ a)) (𝓝 a) := by
      have hh := P.continuous.tendsto (φ a)
      rwa [show P (φ a) = a from he] at hh
    filter_upwards [hp.eventually heq, hleft] with y hy hy' hs'
    exact hy.trans (hy' hs')

/-- Scalar graph coordinates for use with the equation of a stationary
graph. The center is horizontal and the slope is at most two on the
same disk as the radial lifting construction. -/
theorem white_scalar_disk (hs : embedded_surface S) (h0 : (0 : E3) ∈ S)
    (hc : 0 < c) (hw : IsCompact W) (hk : ∀ x ∈ W, gapBaseCurvature S x ≤ 2) :
    ∃ (n : E3) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      let P := i.toContinuousLinearMap.adjoint
      let F := fun a => i a + u a • n
      ‖n‖ = 1 ∧ (∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) ∧
      u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
      ∀ a ∈ B, ContDiffAt ℝ 2 u a ∧ ‖fderiv ℝ u a‖ ≤ 2 ∧ F a ∈ W ∧ P (F a) = a ∧
        ∀ᶠ y in 𝓝 (F a), y ∈ S → F (P y) = y := by
  obtain ⟨m, j, φ, ⟨f, hf, he⟩, hm, hj, _, hφ, h⟩ := white_projected_disk hs h0 hc hw hk
  let L : E3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E3 m
  let u := L ∘ φ
  refine ⟨m, j, u, ?_⟩
  intro P F
  have heq (a) (ha : a ∈ B) : F a = φ a := by
    have hh := white_projection_split hm hj (φ a)
    rw [(h a ha).2.2.2.1] at hh
    exact (eq_sub_iff_add_eq.mp hh)
  have hu (a) (ha : a ∈ B) : fderiv ℝ u a = L.comp (fderiv ℝ φ a) :=
    (L.hasFDerivAt.comp a ((h _ ha).1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  refine ⟨hm, hj, by simp [u, hφ], ?_, ?_⟩
  · have hb : (0 : Plane) ∈ B := mem_ball_self (by positivity)
    have hlim := (h _ hb).1.continuousAt.tendsto
    rw [hφ] at hlim
    have hz : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hb, hlim.eventually hf.2.2] with a ha hall
      exact hall.mp (h a ha).2.2.1.1
    have hd := (gap_local_normal_eventually hf).self_of_nhds.2.2.2
    have df : DifferentiableAt ℝ f (φ 0) := by
      rw [hφ]
      exact hf.1.contDiffAt.differentiableAt (by norm_num)
    have hh := hz.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ df ((h _ hb).1.differentiableAt (by norm_num)), hφ, fderiv_const_apply] at hh
    rw [hu _ hb]
    apply ContinuousLinearMap.ext
    intro v
    change ⟪m, fderiv ℝ φ 0 v⟫ = 0
    rw [he]
    exact (hd _).mp (DFunLike.congr_fun hh v)
  · intro a ha
    obtain ⟨hcd, hbound, hW, hsec, hinv⟩ := h a ha
    rw [heq a ha]
    refine ⟨L.contDiff.contDiffAt.comp a hcd, ?_, hW, hsec, ?_⟩
    · have hL : ‖L‖ = 1 := (InnerProductSpace.toDual ℝ E3).norm_map m |>.trans hm
      rw [hu a ha]
      exact (L.opNorm_comp_le _).trans (by rwa [hL, one_mul])
    · have hp : Tendsto P (𝓝 (φ a)) (𝓝 a) := by
        have hP := P.continuous.tendsto (φ a)
        rwa [show P (φ a) = a from hsec] at hP
      filter_upwards [hinv, hp.eventually (isOpen_ball.mem_nhds ha)] with y hy hb hyS
      exact (heq _ hb).trans (hy hyS)

end RemovableSingularityLean.RemovalCriteria
