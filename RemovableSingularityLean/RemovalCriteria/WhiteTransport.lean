/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteTravel
import RemovableSingularityLean.FiniteGenus.Superlevel
import RemovableSingularityLean.FiniteGenus.RoundRegular
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transport between arbitrary regular levels

§3. Use a time interval lying strictly inside the regular window.
A compact filled window uniformizes local travel in both directions
near each positive time. Composing through a fixed level gives transport
on the entire open interval.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry

local notation "q" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {hs : embedded_surface S} {x : E3} {R a b c : ℝ}
local notation "T" => (Ioo (0 : ℝ) (R ^ 2 / 2))

private def travelPatch (hs : embedded_surface S) (R : ℝ) (x : E3) (b : ℝ) : Prop :=
  ∃ F : E3 × ℝ → E3, ∀ᶠ z in 𝓝 (x, b), ContinuousAt F z ∧
    (z.1 ∈ S → F z ∈ S ∧ q (F z) = z.2 ∧ whiteTravel hs R z.1 (F z))

private theorem travelPatch.near (h : travelPatch hs R x b) :
    ∀ᶠ z : E3 × ℝ in 𝓝 (x, b), travelPatch hs R z.1 z.2 := by
  obtain ⟨F, hF⟩ := h
  exact hF.eventually_nhds.mono fun _ he => ⟨F, he⟩

private theorem travelPatch.comp (h : travelPatch hs R x b)
    (hg : ∀ y ∈ S, q y = b → travelPatch hs R y c)
    (hx : x ∈ S) (hz : surface_critical S 0 R q = ∅) : travelPatch hs R x c := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨hy, hyb, _⟩ := hF.self_of_nhds.2 hx
  obtain ⟨G, hG⟩ := hg _ hy hyb
  let L := fun z : E3 × ℝ => (z.1, b)
  let H := fun z : E3 × ℝ => (F (L z), z.2)
  have hl : Continuous L := continuous_fst.prodMk continuous_const
  have hh (z) (hf : ContinuousAt F (L z)) : ContinuousAt H z :=
    (hf.comp (hl.continuousAt (x := z))).prodMk continuousAt_snd
  refine ⟨G ∘ H, ?_⟩
  filter_upwards [(hl.tendsto (x, c)).eventually hF,
    (hh (x, c) hF.self_of_nhds.1).eventually hG] with z hf hg'
  refine ⟨hg'.1.comp (hh z hf.1), fun hzs => ?_⟩
  obtain ⟨hw, _, hw'⟩ := hf.2 hzs
  obtain ⟨hu, hut, hu'⟩ := hg'.2 hw
  exact ⟨hu, hut, hw'.trans hu' hz⟩

private theorem travelPatch.local_at (hs : embedded_surface S)
    (hR : 0 < R) (hz : surface_critical S 0 R q = ∅) (hx : x ∈ S) (ht : q x ∈ T) :
    travelPatch hs R x (q x) := by
  have hrad {y : E3} (h : q y ∈ T) : y ∈ closedBall (0 : E3) R := by
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg y) hR.le]
    exact ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp h.2).le
  obtain ⟨U, d, Φ, hu, hxu, hd, hc, hΦ⟩ := white_local_flow hs ⟨hx, hrad ht⟩ hz
  let L := fun z : E3 × ℝ => (z.1, z.2 - q z.1)
  have hl : Continuous L := by unfold L; fun_prop
  have ho := hu.prod (isOpen_Ioo (a := -d) (b := d))
  have hm : L (x, q x) ∈ U ×ˢ Ioo (-d) d :=
    ⟨hxu, by simpa [L] using (show (0 : ℝ) ∈ Ioo (-d) d from ⟨neg_lt_zero.mpr hd, hd⟩)⟩
  have hq : Continuous q := by fun_prop
  refine ⟨Φ ∘ L, ?_⟩
  filter_upwards [(hl.tendsto (x, q x)).eventually (ho.mem_nhds hm),
    ((hq.comp continuous_fst).tendsto (x, q x)).eventually (isOpen_Ioo.mem_nhds ht),
    (continuous_snd.tendsto (x, q x)).eventually (isOpen_Ioo.mem_nhds ht)] with z hz' hqz hzt
  refine ⟨(hc.continuousAt (ho.mem_nhds hz')).comp hl.continuousAt, fun hzs => ?_⟩
  obtain ⟨he, hall⟩ := hΦ z.1 ⟨hzs, hz'.1⟩
  obtain ⟨hy, hy', _⟩ := hall _ hz'.2
  have hyq : q ((Φ ∘ L) z) = z.2 := hy'.trans (add_sub_cancel _ _)
  let J := (fun t => t - q z.1) ⁻¹' Ioo (-d) d
  let γ := fun t => Φ (z.1, t - q z.1)
  have hj : IsPreconnected J := by
    have heq : J = Ioo (-d + q z.1) (d + q z.1) := by
      ext t
      simp only [J, mem_preimage, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
    rw [heq]
    exact isPreconnected_Ioo
  refine ⟨hy, hyq, J ∩ T, γ, (isOpen_Ioo.preimage (continuous_id.sub continuous_const)).inter
    isOpen_Ioo, (hj.ordConnected.inter isPreconnected_Ioo.ordConnected).isPreconnected,
    ⟨?_, hqz⟩, hyq.symm ▸ (show z.2 ∈ J ∩ T from ⟨hz'.2, hzt⟩), ?_, ?_, ?_⟩
  · simpa only [J, mem_preimage, sub_self] using
      (show (0 : ℝ) ∈ Ioo (-d) d from ⟨neg_lt_zero.mpr hd, hd⟩)
  · simpa only [γ, sub_self] using he
  · rw [hyq]; rfl
  · intro t h
    obtain ⟨hs', hq', hd'⟩ := hall (t - q z.1) h.1
    have he' : q (γ t) = t := hq'.trans (add_sub_cancel _ _)
    refine ⟨⟨hs', hrad (he'.symm ▸ h.2)⟩, he', ?_⟩
    have hg := hd'.scomp t ((hasDerivAt_id' t).sub_const (q z.1))
    rw [one_smul] at hg
    exact hg

private theorem travelPatch.all (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R) (hR' : R < 1)
    (hz : surface_critical S 0 R q = ∅) (hx : x ∈ S) (ht : q x ∈ T) (hb : b ∈ T) :
    travelPatch hs R x b := by
  let P := fun u v : ℝ => ∀ y ∈ S, q y = u → travelPatch hs R y v
  have hn (t : ℝ) (ht' : t ∈ T) : ∀ᶠ u in 𝓝[T] t, P t u ∧ P u t := by
    let W := insert (0 : E3) (S ∩ closedBall (0 : E3) R)
    let G := {z : E3 × ℝ × ℝ | q z.1 = z.2.1 → travelPatch hs R z.1 z.2.2}
    have hG : W ×ˢ {(t, t)} ⊆ interior G := by
      rintro ⟨y, v⟩ ⟨hy, hv⟩
      change v = (t, t) at hv
      subst v
      apply mem_interior_iff_mem_nhds.mpr
      by_cases he : q y = t
      · have hy' : y ≠ 0 := by
          intro h
          have ht0 := ht'.1
          simp [← he, h] at ht0
        have h := travelPatch.local_at hs hR hz (Or.resolve_left hy hy').1 (he.symm ▸ ht')
        rw [he] at h
        have hL : Continuous (fun z : E3 × ℝ × ℝ => (z.1, z.2.2)) := by fun_prop
        filter_upwards [(hL.tendsto (y, t, t)).eventually h.near] with z h _
        exact h
      · have hq : Continuous (fun z : E3 × ℝ × ℝ => q z.1) := by fun_prop
        have hv : Continuous (fun z : E3 × ℝ × ℝ => z.2.1) := by fun_prop
        filter_upwards [(hq.continuousAt.ne_iff_eventually_ne hv.continuousAt).mp
          (show q (y, t, t).1 ≠ (y, t, t).2.1 from he)] with z h hz'
        exact (h hz').elim
    obtain ⟨U, V, _, hv, hw, hv', hg⟩ := generalized_tube_lemma
      (compact_filled_window hp hR') isCompact_singleton isOpen_interior hG
    have haveP (u v : ℝ) (h : (u, v) ∈ V) (hu : u ∈ T) : P u v := by
      intro y hy he
      have hyR : y ∈ closedBall (0 : E3) R := by
        rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg y) hR.le]
        have hlt : q y < R ^ 2 / 2 := he.trans_lt hu.2
        exact ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp hlt).le
      have hh : (y, u, v) ∈ G := interior_subset (hg ⟨hw (Or.inr ⟨hy, hyR⟩), h⟩)
      exact hh he
    have hv0 := hv.mem_nhds (hv' (mem_singleton (t, t)))
    have h1 : Continuous (fun s : ℝ => (t, s)) := by fun_prop
    have h2 : Continuous (fun s : ℝ => (s, t)) := by fun_prop
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h1.continuousAt hv0),
      mem_nhdsWithin_of_mem_nhds (h2.continuousAt hv0)] with u hu huv hvu
    exact ⟨haveP t u huv ht', haveP u t hvu hu⟩
  have htrans : ∀ a b c, a ∈ T → b ∈ T → c ∈ T → P a b → P b c → P a c :=
    fun _ _ _ _ _ _ hab hbc y hy he => (hab y hy he).comp hbc hy hz
  exact isPreconnected_Ioo.induction₂' P hn htrans ht hb x hx rfl

/-- A common transport on the whole punctured window. Each endpoint
lies on the original surface and on a single integral curve through
its initial point. -/
theorem white_transport (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R) (hR' : R < 1)
    (hz : surface_critical S 0 R q = ∅) :
    let A := {y ∈ S | q y ∈ T}
    ∃ F : E3 × ℝ → E3, ContinuousOn F (A ×ˢ T) ∧
      ∀ x ∈ A, ∀ b ∈ T, F (x, b) ∈ A ∧ q (F (x, b)) = b ∧ whiteTravel hs R x (F (x, b)) := by
  classical
  intro A
  have hex (z : E3 × ℝ) :
      ∃ y : E3, z ∈ A ×ˢ T → y ∈ A ∧ q y = z.2 ∧ whiteTravel hs R z.1 y := by
    by_cases h : z ∈ A ×ˢ T
    · obtain ⟨G, hg⟩ := travelPatch.all hs hp hR hR' hz h.1.1 h.1.2 h.2
      obtain ⟨hy, ht, htr⟩ := hg.self_of_nhds.2 h.1.1
      exact ⟨G z, fun _ => ⟨⟨hy, ht.symm ▸ h.2⟩, ht, htr⟩⟩
    exact ⟨0, fun H => (h H).elim⟩
  choose F hf using hex
  refine ⟨F, ?_, fun x hx b hb => hf (x, b) ⟨hx, hb⟩⟩
  intro z h
  obtain ⟨G, hg⟩ := travelPatch.all hs hp hR hR' hz h.1.1 h.1.2 h.2
  have he : F =ᶠ[𝓝[A ×ˢ T] z] G := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hg] with w hw hg'
    obtain ⟨_, ht, htr⟩ := hg'.2 hw.1.1
    exact (hf w hw).2.2.unique htr hz ((hf w hw).2.1.trans ht.symm)
  exact hg.self_of_nhds.1.continuousWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin h)

/-- The window is a product over all positive levels below R. The
first factor is the actual spherical section, possibly disconnected.
The second coordinate is exactly half the squared radius. -/
theorem white_radial_product (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R) (hR' : R < 1)
    (hz : surface_critical S 0 R q = ∅) {r : ℝ} (hr : 0 < r) (hr' : r < R) :
    let A := S ∩ ball (0 : E3) R
    let B := S ∩ sphere (0 : E3) r
    ∃ e : (B × ↥T) ≃ₜ A, ∀ z, q (e z).val = z.2.val ∧ whiteTravel hs R z.1.val (e z).val := by
  intro A B
  let a := r ^ 2 / 2
  have ha : a ∈ T := ⟨half_pos (sq_pos_of_pos hr),
    (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
      ((sq_lt_sq₀ hr.le hR.le).mpr hr')⟩
  have he : {y ∈ S | q y ∈ T} = A := by
    ext y
    change (y ∈ S ∧ 0 < q y ∧ q y < R ^ 2 / 2) ↔ y ∈ S ∧ y ∈ ball (0 : E3) R
    rw [mem_ball_zero_iff, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
      sq_lt_sq₀ (norm_nonneg y) hR.le]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1,
      half_pos (sq_pos_of_pos (norm_pos_iff.mpr (show y ≠ 0 from (hp.1 h.1).2))), h.2⟩⟩
  have hb (y : E3) : y ∈ B ↔ y ∈ S ∧ q y = a := by
    change (y ∈ S ∧ y ∈ sphere (0 : E3) r) ↔ _
    rw [mem_sphere_zero_iff_norm]
    have hn := norm_nonneg y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨hy, by change ‖y‖ ^ 2 / 2 = a; rw [hy']⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨hy, (sq_eq_sq₀ hn hr.le).mp (by unfold a at hy'; linarith)⟩
  obtain ⟨F, hc, h⟩ := white_transport hs hp hR hR' hz
  rw [he] at hc h
  have hba : B ⊆ A := inter_subset_inter_right _ (sphere_subset_ball hr')
  have ht (x : A) : q x.val ∈ T :=
    (show x.val ∈ {y ∈ S | q y ∈ T} from he.symm ▸ x.property).2
  let L : (B × ↥T) → A := fun z => ⟨F (z.1.val, z.2.val),
    (h _ (hba z.1.property) _ z.2.property).1⟩
  let G : A → (B × ↥T) := fun x => (⟨F (x.val, a), (hb _).mpr
    ⟨(h _ x.property _ ha).1.1, (h _ x.property _ ha).2.1⟩⟩, ⟨q x.val, ht x⟩)
  have hl (z : B × ↥T) : q (L z).val = z.2.val ∧ whiteTravel hs R z.1.val (L z).val :=
    (h _ (hba z.1.property) _ z.2.property).2
  have hg (x : A) : q (G x).1.val = a ∧ whiteTravel hs R x.val (G x).1.val :=
    (h _ x.property _ ha).2
  have hinv (z : B × ↥T) : G (L z) = z := by
    apply Prod.ext
    · exact Subtype.ext ((hg (L z)).2.unique (hl z).2.symm hz
        ((hg (L z)).1.trans ((hb _).mp z.1.property).2.symm))
    exact Subtype.ext (hl z).1
  have hinv' (x : A) : L (G x) = x :=
    Subtype.ext ((hl (G x)).2.unique (hg x).2.symm hz (hl (G x)).1)
  have hL : Continuous L := by
    have hl' : Continuous (fun z : B × ↥T => (z.1.val, z.2.val)) := by fun_prop
    exact (hc.comp_continuous hl' fun z => ⟨hba z.1.property, z.2.property⟩).subtype_mk _
  have hG : Continuous G := by
    have hg' : Continuous (fun x : A => (x.val, a)) := by fun_prop
    have ht' : Continuous (fun x : A => q x.val) := by fun_prop
    exact ((hc.comp_continuous hg' fun x => ⟨x.property, ha⟩).subtype_mk _).prodMk
      (ht'.subtype_mk _)
  exact ⟨⟨⟨L, G, hinv, hinv'⟩, hL, hG⟩, hl⟩

/-- The actual product of the punctured neighborhood with its radius
coordinate, starting with decay. Each section is compact, charted over
the line, and has only finitely many components. -/
theorem white_regular_product (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ r : ℝ, 0 < r → r < R →
      let A := S ∩ ball (0 : E3) R
      let B := S ∩ sphere (0 : E3) r
      IsCompact B ∧ Nonempty (ChartedSpace ℝ B) ∧ Finite (ConnectedComponents B) ∧
      ∃ e : (B × ↥(Ioo (0 : ℝ) (R ^ 2 / 2))) ≃ₜ A,
        ∀ z, q (e z).val = z.2.val ∧ whiteTravel hs R z.1.val (e z).val := by
  obtain ⟨_, _, hd, _, _, _, _, R, hR, hR', hz, _⟩ := white_radial_window hs hp hdec
  have hR1 := hR'.trans hd
  refine ⟨R, hR, hR1, ?_⟩
  intro r hr hr' A B
  have hc : IsCompact B := by
    have he : B = insert 0 (S ∩ closedBall (0 : E3) r) ∩ sphere (0 : E3) r := by
      ext y
      constructor
      · exact fun h => ⟨Or.inr ⟨h.1, sphere_subset_closedBall h.2⟩, h.2⟩
      rintro ⟨he | h, hy⟩
      · subst y
        exact (hr.ne (by simpa only [mem_sphere, dist_self] using hy)).elim
      exact ⟨h.1, hy⟩
    rw [he]
    exact (compact_filled_window hp (hr'.trans hR1)).inter_right isClosed_sphere
  let g := fun y : E3 => q y - r ^ 2 / 2
  have he : {y ∈ S | g y = 0} = B := by
    ext y
    change (y ∈ S ∧ ‖y‖ ^ 2 / 2 - r ^ 2 / 2 = 0) ↔ y ∈ S ∧ y ∈ sphere (0 : E3) r
    rw [sub_eq_zero, div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0),
      sq_eq_sq₀ (norm_nonneg y) hr.le, mem_sphere_zero_iff_norm]
  have hg : ContDiff ℝ 1 g :=
    ((contDiff_norm_sq ℝ).div_const 2).sub contDiff_const
  have hn : ∀ y ∈ {y ∈ S | g y = 0}, surfaceProjection hs y (gradient g y) ≠ 0 := by
    intro y hy hn
    have hy' : y ∈ B := he ▸ hy
    have hys : y ∈ S ∩ closedBall (0 : E3) R :=
      ⟨hy'.1, ball_subset_closedBall (sphere_subset_ball hr' hy'.2)⟩
    have hgrad : gradient g y = gradient q y := by
      simp only [gradient, g, fderiv_sub_const]
    rw [hgrad] at hn
    have hzero : cutField hs q 1 y = 0 := by
      rw [cutField, NormedSpace.normalize, map_smul, hn, smul_zero, smul_zero]
    have hcrit := (cutField_zero_iff hs hys one_ne_zero).mp hzero
    simp [hz] at hcrit
  have ht : Nonempty (ChartedSpace ℝ B) := by
    rw [← he]
    exact (charted_sublevel_and_edge hs (fun _ _ => hg.contDiffAt) hn).2
  let : ChartedSpace ℝ B := ht.some
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace ℝ B
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc
  exact ⟨hc, ht, inferInstance, white_radial_product hs hp hR hR1 hz hr hr'⟩

end RemovableSingularityLean.RemovalCriteria
