/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteConvex
import RemovableSingularityLean.FiniteGenus.Superlevel
import Mathlib.Tactic.Linarith

/-!
# Separation of the radial minima

§3. Work on the compact window with the origin put back.
At the first possible merger, a local convex sublevel would already
connect the two regions below that level. We only need such charts
away from the origin, since a minimum of positive height starts
strictly above the puncture.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry

local notation "f₀" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {W : Set E3} {p : E3} {c : ℝ}

private theorem radial_barrier (hk : IsCompact W) (hp : p ∈ W)
    (hmin : ∀ᶠ y in 𝓝[W] p, y ≠ p → f₀ p < f₀ y)
    {A : Set E3} (ha : IsCompact A) (hap : p ∈ A)
    (hlo : ∀ y ∈ A, f₀ y ≤ f₀ p → y = p)
    (ho : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ W → f₀ y ≤ c → y ∈ A)
    (hc : f₀ p ≤ c) :
    ∃ b : ℝ, c < b ∧ ∀ y ∈ connectedComponentIn (W ∩ {z | f₀ z ≤ b}) p,
      f₀ y ≤ f₀ p → y = p := by
  have hf : Continuous f₀ := by fun_prop
  let G := {y | y ∈ W → (f₀ y ≤ c → y ∈ A) ∧ (f₀ y ≤ f₀ p → y = p)}
  have hg : G ∈ 𝓝ˢ A := by
    refine mem_nhdsSet_iff_forall.mpr fun x hx => ?_
    have hl : ∀ᶠ y in 𝓝[W] x, y ≠ p → f₀ p < f₀ y := by
      by_cases he : x = p
      · exact he.symm ▸ hmin
      have h := lt_of_not_ge (mt (hlo x hx) he)
      exact ((hf.continuousWithinAt (s := W)).eventually (lt_mem_nhds h)).mono
        fun _ hy _ => hy
    filter_upwards [ho x hx, eventually_nhdsWithin_iff.mp hl] with y hy hy'
    exact fun hw => ⟨hy hw, fun h => Classical.byContradiction fun hn => (hy' hw hn).not_ge h⟩
  obtain ⟨V, hv, hav, hvg⟩ := ha.exists_isOpen_closure_subset hg
  let D := W ∩ (closure V \ V)
  have hd : IsCompact D := hk.inter_right (isClosed_closure.inter hv.isClosed_compl)
  obtain ⟨b, hb, hsep⟩ : ∃ b : ℝ, c < b ∧ ∀ y ∈ D, b < f₀ y := by
    rcases D.eq_empty_or_nonempty with he | hn
    · exact ⟨c + 1, by linarith, by simp [he]⟩
    obtain ⟨z, hz, hz'⟩ := hd.exists_isMinOn hn hf.continuousOn
    have hz0 : c < f₀ z := lt_of_not_ge fun h => hz.2.2 (hav ((hvg hz.2.1 hz.1).1 h))
    obtain ⟨b, hb, hb'⟩ := exists_between hz0
    exact ⟨b, hb, fun y hy => hb'.trans_le (hz' hy)⟩
  let L := W ∩ {z | f₀ z ≤ b}
  have hsub := connectedComponentIn_subset L p
  have hh : connectedComponentIn L p ⊆ V := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hv
      ⟨p, mem_connectedComponentIn (show p ∈ L from ⟨hp, hc.trans hb.le⟩), hav hap⟩
    rintro y ⟨hy, hy'⟩
    exact Classical.byContradiction fun hn => (hsep y ⟨(hsub hy').1, hy, hn⟩).not_ge (hsub hy').2
  exact ⟨b, hb, fun _ hy => (hvg (subset_closure (hh hy)) (hsub hy).1).2⟩

private theorem radial_separation (hk : IsCompact W) (hp : p ∈ W)
    (hmin : ∀ᶠ y in 𝓝[W] p, y ≠ p → f₀ p < f₀ y)
    (hlocal : ∀ x ∈ W, f₀ p ≤ f₀ x → ∀ t : ℝ, t ≤ c →
      ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
        (∀ b : ℝ, b ≤ t → IsPreconnected (W ∩ U ∩ {y | f₀ y ≤ b})) ∧
        ((W ∩ U ∩ {y | f₀ y < t}).Nonempty →
          W ∩ U ∩ {y | f₀ y ≤ t} ⊆ closure (W ∩ U ∩ {y | f₀ y < t})))
    (hc : ∀ y ∈ W, f₀ y ≤ c) :
    ∀ q ∈ connectedComponentIn W p, f₀ q ≤ f₀ p → q = p := by
  intro q hq hle
  by_contra hne
  let L := fun b : ℝ => W ∩ {y | f₀ y ≤ b}
  let C := fun b : ℝ => connectedComponentIn (L b) p
  let T := {b : ℝ | ∀ y ∈ C b, f₀ y ≤ f₀ p → y = p}
  have ht : c ∈ upperBounds T := by
    intro b hb
    by_contra! h
    have he : L b = W := inter_eq_self_of_subset_left fun y hy => (hc y hy).trans h.le
    exact hne (hb q (by simpa only [C, he] using hq) hle)
  have hbase : ∃ b ∈ T, f₀ p < b := by
    obtain ⟨b, hb, hb'⟩ := radial_barrier hk hp hmin isCompact_singleton
      (mem_singleton p) (fun _ hy _ => hy) (c := f₀ p) (by
        intro x hx
        have he : x = p := hx
        subst x
        filter_upwards [eventually_nhdsWithin_iff.mp hmin] with y hy hw h
        exact show y = p from Classical.byContradiction fun hn => (hy hw hn).not_ge h) le_rfl
    exact ⟨b, hb', hb⟩
  let t := sSup T
  have ht' : BddAbove T := ⟨c, ht⟩
  obtain ⟨b₀, hb₀, hp₀⟩ := hbase
  have hpc : f₀ p < t := hp₀.trans_le (le_csSup ht' hb₀)
  have htc : t ≤ c := csSup_le ⟨_, hb₀⟩ ht
  let D := {y | ∃ b < t, y ∈ C b}
  have hlow : ∀ y ∈ D, f₀ y ≤ f₀ p → y = p := by
    rintro y ⟨b, hb, hy⟩ h
    obtain ⟨a, ha, hba⟩ := exists_lt_of_lt_csSup (s := T) ⟨_, hb₀⟩ hb
    exact ha y (connectedComponentIn_mono p (show L b ⊆ L a from
      fun _ hz => ⟨hz.1, le_trans hz.2 hba.le⟩) hy) h
  have hf : Continuous f₀ := by fun_prop
  have hsub : closure D ⊆ L t ∩ {x | f₀ p ≤ f₀ x} := by
    refine closure_minimal ?_ ((hk.isClosed.inter (isClosed_le hf continuous_const)).inter
      (isClosed_le continuous_const hf))
    rintro y ⟨b, hb, hy⟩
    have hw := connectedComponentIn_subset (L b) p hy
    refine ⟨⟨hw.1, le_trans hw.2 hb.le⟩, show f₀ p ≤ f₀ y from le_of_not_gt fun h => ?_⟩
    exact h.ne (congrArg f₀ (hlow y ⟨b, hb, hy⟩ h.le))
  have hA : IsCompact (closure D) :=
    hk.of_isClosed_subset isClosed_closure fun _ hy => (hsub hy).1.1
  have hap : p ∈ closure D := subset_closure
    ⟨_, hpc, mem_connectedComponentIn (show p ∈ L (f₀ p) from ⟨hp, le_refl (f₀ p)⟩)⟩
  have hopen (x : E3) (hx : x ∈ closure D) :
      ∀ᶠ y in 𝓝 x, y ∈ W → f₀ y ≤ t → y ∈ closure D := by
    obtain ⟨U, hu, hxu, hconn, hdense⟩ := hlocal x (hsub hx).1.1 (hsub hx).2 t htc
    obtain ⟨z, hz, b, hb, hz'⟩ := (_root_.mem_closure_iff.mp hx) U hu hxu
    have hw := connectedComponentIn_subset (L b) p hz'
    have hdu := hdense ⟨z, ⟨hw.1, hz⟩, lt_of_le_of_lt hw.2 hb⟩
    have hinc : W ∩ U ∩ {y | f₀ y < t} ⊆ D := by
      rintro y ⟨⟨hy, hyu⟩, hyt⟩
      let a := max b (f₀ y)
      have ha : a < t := max_lt hb hyt
      have hz0 := connectedComponentIn_mono p (show L b ⊆ L a from
        fun z hv => ⟨hv.1, show f₀ z ≤ max b (f₀ y) from le_trans hv.2 (le_max_left b (f₀ y))⟩) hz'
      refine ⟨a, ha, ?_⟩
      change y ∈ connectedComponentIn (L a) p
      rw [connectedComponentIn_eq hz0]
      exact (hconn a ha.le).subset_connectedComponentIn (F := L a) (x := z) ⟨⟨hw.1, hz⟩,
        show f₀ z ≤ a from le_trans hw.2 (le_max_left b (f₀ y))⟩ (fun _ hv => ⟨hv.1.1, hv.2⟩)
          ⟨⟨hy, hyu⟩, le_max_right b (f₀ y)⟩
    filter_upwards [hu.mem_nhds hxu] with y hy hyw hyt
    exact closure_mono hinc (hdu ⟨⟨hyw, hy⟩, hyt⟩)
  have hlo (x : E3) (hx : x ∈ closure D) (h : f₀ x ≤ f₀ p) : x = p := by
    obtain ⟨U, hu, hxu, hconn, _⟩ := hlocal x (hsub hx).1.1 (hsub hx).2 t htc
    obtain ⟨z, hz, b, hb, hz'⟩ := (_root_.mem_closure_iff.mp hx) U hu hxu
    have hw := connectedComponentIn_subset (L b) p hz'
    have hpb := (connectedComponentIn_nonempty_iff.mp (show (C b).Nonempty from ⟨z, hz'⟩)).2
    refine hlow x ⟨b, hb, ?_⟩ h
    change x ∈ connectedComponentIn (L b) p
    rw [connectedComponentIn_eq hz']
    exact (hconn b hb.le).subset_connectedComponentIn (F := L b) (x := z) ⟨⟨hw.1, hz⟩, hw.2⟩
      (fun _ hv => ⟨hv.1.1, hv.2⟩) ⟨⟨(hsub hx).1.1, hxu⟩, h.trans hpb⟩
  obtain ⟨b, hb, hb'⟩ := radial_barrier hk hp hmin hA hap hlo hopen hpc.le
  exact hb.not_ge (le_csSup ht' (show b ∈ T from hb'))

variable {S : Set E3} {R : ℝ}
local notation "D₀" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "W₀" => (insert (0 : E3) D₀)

/-- Each critical point is the unique absolute minimum on its component
even after filling the puncture. In particular that component avoids zero. -/
theorem white_component_minimum (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R) (hR' : R < 1)
    (hh : ∀ x ∈ D₀, ∀ n φ, normal_chart S x n φ →
      ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v)
    (hmin : ∀ x ∈ surface_critical S 0 R f₀, ∀ᶠ y in 𝓝[S] x, y ≠ x → ‖x‖ < ‖y‖)
    (hz : p ∈ surface_critical S 0 R f₀) :
    ∀ q ∈ connectedComponentIn W₀ p, ‖q‖ ≤ ‖p‖ → q = p := by
  have hp0 : p ≠ 0 := (hp.1 hz.1.1).2
  have hmin' : ∀ᶠ y in 𝓝[W₀] p, y ≠ p → f₀ p < f₀ y := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hp0),
      mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (hmin p hz))]
      with y hy hy0 hym hne
    exact div_lt_div_of_pos_right (sq_lt_sq₀ (norm_nonneg p) (norm_nonneg y) |>.mpr
      (hym (Or.resolve_left hy hy0).1 hne)) (by norm_num)
  let c₀ := R ^ 2 / 2
  have hcut (x : E3) : x ∈ closedBall (0 : E3) R ↔ f₀ x ≤ c₀ := by
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg x) hR.le]
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).symm
  have hc : ∀ y ∈ W₀, f₀ y ≤ c₀ := by
    rintro y (rfl | hy)
    · exact (hcut _).mp (mem_closedBall_self hR.le)
    exact (hcut _).mp hy.2
  intro q hq hle
  refine radial_separation (compact_filled_window hp hR') (mem_insert_of_mem _ hz.1)
    hmin' ?_ hc q hq (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg q) (norm_nonneg p)).mpr hle) (by norm_num))
  intro x hx hx' t ht
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr hp0)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hx'
    linarith
  have hxd : x ∈ D₀ := Or.resolve_left hx hx0
  obtain ⟨n, φ, hφ⟩ := exists_normal_chart hs hxd.1
  obtain ⟨U, hu, hxu, hu0, hconv⟩ := white_radial_sublevels hφ (hh x hxd n φ hφ)
    (show ({0}ᶜ : Set E3) ∈ 𝓝 x from isClosed_singleton.isOpen_compl.mem_nhds hx0)
  have he (V : Set E3) (hv : ∀ y ∈ V, f₀ y ≤ c₀) :
      W₀ ∩ U ∩ V = S ∩ U ∩ V := by
    ext y
    constructor
    · rintro ⟨⟨hy, hyu⟩, hyv⟩
      exact ⟨⟨(Or.resolve_left hy (hu0 hyu)).1, hyu⟩, hyv⟩
    · rintro ⟨⟨hy, hyu⟩, hyv⟩
      exact ⟨⟨Or.inr ⟨hy, (hcut _).mpr (hv y hyv)⟩, hyu⟩, hyv⟩
  refine ⟨U, hu, hxu, ?_, ?_⟩
  · intro b hb
    rw [he _ (fun y hy => le_trans hy (hb.trans ht))]
    exact (hconv b).2.1
  · rw [he {y | f₀ y < t} (fun y hy => (show f₀ y < t from hy).le.trans ht),
      he {y | f₀ y ≤ t} (fun y hy => le_trans hy ht)]
    exact (hconv t).2.2

end RemovableSingularityLean.RemovalCriteria
