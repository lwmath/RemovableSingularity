/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeRecurrence
public import RemovableSingularityLean.OrderedLine.EdgeCancellation
import RemovableSingularityLean.OrderedLine.WeightRadius

/-!
# Comparing physical averages in two local frames

§6. Entries have the same times after reflecting
the bias when the normals disagree. Omitted labels cannot enter before
the cap, even as predecessors of another retained label.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine Finset
open scoped RealInnerProductSpace

variable {s r : Finset ℝ} {a b d m w : ℝ → ℝ} {T : ℝ}

/-- The mixed operator in fixed patch labels. -/
@[expose] noncomputable def bandCubeMixed (s : Finset ℝ) (a m k : ℝ → ℝ)
    (θ T : ℝ) (Q Z : ℝ → E3) : ℝ :=
  ∫ u, ∑ y ∈ s with y ≠ 0 ∧ entryTime 0 (a y) u < T,
    let t := entryTime 0 (a y) u
    let J := s.filter (fun z => entryTime 0 (a z) u < t)
    ∫ q in Ioc 0 (m y),
      let σ := (∑ z ∈ J, m z) + q
      k (-log (σ * t ^ θ)) / σ *
        ⟪Q y, Z y - σ⁻¹ • ((∑ z ∈ J, m z • Z z) + q • Z y)⟫ ∂volume ∂biasMeasure

private theorem band_cube_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bias → E) :
    (∫ u, f (reflectBias u) ∂biasMeasure) = ∫ u, f u ∂biasMeasure := by
  let F := fun t : ℝ => if h : t ∈ Bias then f ⟨t,h⟩ else 0
  have he (u : Bias) : F u = f u := dite_eq_left u.property
  have he' (u : Bias) : F (1 - (u:ℝ)) = f (reflectBias u) := he (reflectBias u)
  simp_rw [← he',← he]
  rw [biasMeasure,integral_smul_measure,integral_smul_measure,
    integral_subtype_comap measurableSet_Icc (fun z => F (1 - z)),
    integral_subtype_comap measurableSet_Icc F,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 3/4),
    ← intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 3/4),
    intervalIntegral.integral_comp_sub_left]
  norm_num

private theorem band_cube_entries_sum {E : Type} [AddCommMonoid E]
    (hb : InjOn b s) (hr : r = (s.filter (fun y => |b y| ≤ T)).image b)
    {p q : ℝ → Prop} [DecidablePred p] [DecidablePred q] (f g : ℝ → E)
    (hp : ∀ y ∈ s, p (b y) ↔ q y) (hq : ∀ y ∈ s, q y → |b y| ≤ T)
    (hfg : ∀ y ∈ s, q y → f (b y) = g y) :
    (∑ y ∈ r with p y, f y) = ∑ y ∈ s with q y, g y := by
  rw [hr,filter_image,sum_image (hb.mono (Finset.coe_subset.mpr
    ((filter_subset _ _).trans (filter_subset _ _)))),filter_filter]
  refine sum_congr (filter_congr fun y hy => ?_) (fun y hy => ?_)
  · exact ⟨fun h => (hp y hy).mp h.2,fun h => ⟨hq y hy h,(hp y hy).mpr h⟩⟩
  exact hfg y (mem_filter.mp hy).1 (mem_filter.mp hy).2

private theorem band_cube_entries_time (hsg : b = a ∨ b = -a) :
    ∃ ρ : Bias → Bias,
      (∀ y u, entryTime 0 (b y) (ρ u) = entryTime 0 (a y) u) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Bias → E),
        (∫ u, f (ρ u) ∂biasMeasure) = ∫ u, f u ∂biasMeasure := by
  rcases hsg with rfl|rfl
  · exact ⟨id,fun _ _ => rfl,fun _ => rfl⟩
  exact ⟨reflectBias,fun y u => by simpa only [neg_zero,Pi.neg_apply] using entryTime_reflect 0 (a y) u,
    fun f => band_cube_reflect f⟩

private theorem band_cube_entries_lt (hb : InjOn b s)
    (hr : r = (s.filter (fun y => |b y| ≤ T)).image b)
    {u v : Bias} (ht : ∀ y, entryTime 0 (b y) v = entryTime 0 (a y) u)
    {t : ℝ} (h : t ≤ T) {E : Type} [AddCommMonoid E] {f g : ℝ → E}
    (hfg : ∀ y ∈ s, |b y| ≤ T → f (b y) = g y) :
    (∑ z ∈ r with entryTime 0 z v < t, f z) =
      ∑ z ∈ s with entryTime 0 (a z) u < t, g z := by
  have hc (z) (hz : entryTime 0 (a z) u < t) : |b z| ≤ T := by
    simpa only [zero_sub,abs_neg] using
      (abs_sub_le_entryTime 0 (b z) v).trans ((ht z).trans_le (hz.le.trans h))
  exact band_cube_entries_sum hb hr f g (fun z _ => by rw [ht]) (fun z _ => hc z)
    (fun z hz h' => hfg z hz (hc z h'))

theorem band_cube_entries (hb : InjOn b s) (hsg : b = a ∨ b = -a) (hz : 0 ∈ s)
    (h0 : b 0 = 0) (hr : r = (s.filter (fun y => |b y| ≤ T)).image b)
    (hm : ∀ y ∈ s, |b y| ≤ T → w (b y) = m y) (k : ℝ → ℝ) (θ : ℝ) :
    (∀ V Z : ℝ → E3, (∀ y ∈ s, |b y| ≤ T → V (b y) = Z y) →
      interiorAverage r w k θ T V 0 =
        ∫ u, bandH k θ s a m T Z u ∂biasMeasure) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (V Z : ℝ → E), (∀ y ∈ s, |b y| ≤ T → y ≠ 0 → V (b y) = Z y) →
      (∫ u, bandA k θ r 0 id w T V u ∂biasMeasure) =
        ∫ u, bandA k θ s 0 a m T Z u ∂biasMeasure) ∧
    (∀ Q' Q V Z : ℝ → E3, (∀ y ∈ s, |b y| ≤ T → y ≠ 0 → Q' (b y) = Q y) →
      (∀ y ∈ s, |b y| ≤ T → V (b y) = Z y) →
      edgeAverage r w k θ T (fun _ _ => Q') V 0 = bandCubeMixed s a m k θ T Q Z) := by
  obtain ⟨ρ,ht,hρ⟩ := band_cube_entries_time hsg
  have hne (y) (hy : y ∈ s) : b y ≠ 0 ↔ y ≠ 0 :=
    ⟨fun h h' => h ((congrArg b h').trans h0),fun h => (hb.ne hy hz h).trans_eq h0⟩
  have hc (u : Bias) (y) (hy : entryTime 0 (a y) u ≤ T) : |b y| ≤ T := by
    simpa only [zero_sub,abs_neg] using
      (abs_sub_le_entryTime 0 (b y) (ρ u)).trans ((ht y u).trans_le hy)
  refine ⟨?_,?_,?_⟩
  · intro V Z hV
    have H := band_line_interior (s := r) (a := id) (fun _ _ _ _ h => h) rfl w k θ T V
    simp only [Finset.image_id,id_eq] at H
    rw [← H,← hρ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold bandH bandInterior
    refine setIntegral_congr_fun measurableSet_Ioc fun t h => ?_
    have he {E : Type} [AddCommMonoid E] (f g : ℝ → E)
        (hfg : ∀ y ∈ s, |b y| ≤ T → f (b y) = g y) :
        (∑ z ∈ r with entryTime 0 z (ρ u) ≤ t, f z) =
          ∑ z ∈ s with entryTime 0 (a z) u ≤ t, g z :=
      band_cube_entries_sum hb hr f g (fun z _ => by rw [ht])
        (fun z _ hz' => hc u z (hz'.trans h.2))
        (fun z hz' h' => hfg z hz' (hc u z (h'.trans h.2)))
    simp only [bandMean,Function.comp_apply,id_eq,he w m hm,
      he (fun z => w z • V z) (fun z => m z • Z z)
        (fun y hy hy' => by rw [hm y hy hy', hV y hy hy'])]
  · intro E _ _ _ V Z hV
    rw [← hρ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [bandA,bandBoundary,id_eq]
    refine band_cube_entries_sum hb hr _ _ (fun y hy => by rw [hne y hy,ht])
      (fun y _ h => hc u y h.2.le) ?_
    intro y hy h
    rw [ht,hm y hy (hc u y h.2.le),hV y hy (hc u y h.2.le) h.1,
      band_cube_entries_lt hb hr (fun z => ht z u) h.2.le hm]
  intro Q' Q V Z hQ hV
  rw [edgeAverage,← hρ,bandCubeMixed]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [WithTop.coe_lt_coe]
  refine band_cube_entries_sum hb hr _ _ (fun y hy => by rw [hne y hy,ht])
    (fun y _ h => hc u y h.2.le) ?_
  intro y hy h
  have h₀ := hc u y h.2.le
  rw [hm y hy h₀]
  refine setIntegral_congr_fun measurableSet_Ioc fun q _ => ?_
  have hZ : ∀ z ∈ s, |b z| ≤ T → w (b z) • V (b z) = m z • Z z :=
    fun z hz' hc' => by rw [hm z hz' hc',hV z hz' hc']
  simp only [entryDensity,entryMass,preceding,entryMean,ht,hV y hy h₀,hQ y hy h₀ h.1,
    band_cube_entries_lt hb hr (fun z => ht z u) h.2.le hm,
    band_cube_entries_lt hb hr (fun z => ht z u) h.2.le
      (f := fun z => w z • V z) (g := fun z => m z • Z z) hZ]

end RemovableSingularityLean.Weights
