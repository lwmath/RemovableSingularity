/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleCut
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.OneSidedCurvature.MassCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# One ambient approximation on the selected annulus

§7. A single ambient cutoff equal to one near the
actual test support works for all scalar components. Its support
on the surface is compact in the counting domain. The local
approximations are combined by a smooth partition there.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff ENNReal Manifold


local notation "μ" => surfaceMeasure E3

variable {S U K V : Set E3} {w ζ : E3 → ℝ}

theorem band_curl_scale_cutoff (hp : proper_in S V) (ho : IsOpen V) (hk : IsCompact K)
    (hku : K ⊆ U) (hu : U ⊆ S) (hopen : ∀ x ∈ U, U ∈ 𝓝[S] x) :
    ∃ (ζ : E3 → ℝ) (O : Set E3), ContDiff ℝ 1 ζ ∧ IsOpen O ∧
      (∀ x ∈ K, ζ =ᶠ[𝓝 x] fun _ => 1) ∧ IsCompact (S ∩ tsupport ζ) ∧
      tsupport ζ ⊆ O ∧ S ∩ O ⊆ U := by
  let O := V ∩ interior (U ∪ Sᶜ)
  have hopen' : IsOpen O := ho.inter isOpen_interior
  have hs : S ∩ O ⊆ U := fun _ h => (interior_subset h.2.2).resolve_right (not_not.mpr h.1)
  have hko : K ⊆ O := by
    intro x h
    obtain ⟨B,hB,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hopen x (hku h))
    refine ⟨hp.1 (hu (hku h)),mem_interior_iff_mem_nhds.mpr (mem_of_superset hB ?_)⟩
    intro y hy
    by_cases h : y ∈ S
    · exact Or.inl (hsub ⟨hy,h⟩)
    exact Or.inr h
  obtain ⟨B,hB,hKB,hBO⟩ := exists_compact_between hk hopen' hko
  obtain ⟨ζ,_,hζ,hc,ht,_,h₁,_⟩ := mass_cutoff hB hopen' hBO
  exact ⟨ζ,O,hζ,hopen',fun x h => (isOpen_interior.eventually_mem
    (hKB h)).mono fun _ hz => h₁ _ (interior_subset hz),
    hp.isCompact_inter hc (ht.trans inter_subset_left),ht,hs⟩

theorem band_curl_scale_global (hs : S ⊆ closedBall (0:E3) 1) (hS : MeasurableSet S)
    (hm : μ S < ⊤) (hζ : ContDiff ℝ 1 ζ) (hk : IsCompact (S ∩ tsupport ζ))
    (ho : IsOpen V) (ht : tsupport ζ ⊆ V) (hvu : S ∩ V ⊆ U)
    (hw : ContinuousOn w U)
    (ha : ∀ x ∈ U, ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧
        ∃ (ψ : ℕ → E3 → ℝ) (G : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
          TendstoUniformlyOn ψ w atTop (U ∩ O) ∧ MemLp G 2 ((μ).restrict (U ∩ O)) ∧
          Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict (U ∩ O))) atTop (𝓝 0)) :
    ∃ (G : E3 → E3) (ψ : ℕ → E3 → ℝ), (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp G 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (w y * ζ y))) ∧
      Tendsto (fun n => eLpNorm (ψ n - w * ζ) 2 ((μ).restrict S)) atTop (𝓝 0) := by
  classical
  let K := S ∩ tsupport ζ
  have hku : K ⊆ U := fun _ h => hvu ⟨h.1,ht h.2⟩
  choose O ho' hx ψ L hc hu hl hd using fun x : K => ha x (hku x.2)
  obtain ⟨s,hsub⟩ := hk.elim_finite_subcover O ho'
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩)
  have hku' : K ⊆ ⋃ j : s, O j.val := by
    intro x h
    obtain ⟨j,hj,hjx⟩ := mem_iUnion₂.mp (hsub h)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hjx⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E3)
    hk.isClosed (fun j : s => O j.val) (fun j => ho' j.val) hku'
  let f : s → E3 → ℝ := fun j => (ρ j : E3 → ℝ) * ζ
  have hf (j) : ContDiff ℝ 1 (f j) :=
    ((contMDiff_iff_contDiff.mp (ρ j).contMDiff).of_le (by simp)).mul hζ
  have hts (j : s) : tsupport (f j) ⊆ V ∩ O j.val := by
    intro x h
    exact ⟨ht (tsupport_mul_subset_right h),hρ j (tsupport_mul_subset_left h)⟩
  let φ := fun (j : s) n => ψ j.val n * f j
  let T := fun (j : s) y => w y • gradient (f j) y + f j y • L j.val y
  have hφ (j : s) n : ContDiff ℝ 1 (φ j n) :=
    ((hc j.val n).of_le (by simp)).mul (hf j)
  have h (j : s) : MemLp (T j) 2 ((μ).restrict S) ∧
      (∀ y ∈ S, Tendsto (fun n => φ j n y) atTop (𝓝 (w y * f j y))) ∧
      Tendsto (fun n => eLpNorm (gradient (φ j n) - T j) 2 ((μ).restrict S)) atTop (𝓝 0) := by
    have h₀ : S ∩ (V ∩ O j.val) ⊆ U ∩ O j.val :=
      fun _ h => ⟨hvu ⟨h.1,h.2.1⟩,h.2.2⟩
    have hh := Measure.restrict_mono_set μ h₀
    exact band_curl_scale_cut hs hS hm (ho.inter (ho' _)) (hf j) (hts j)
      (hw.mono (h₀.trans inter_subset_left)) (fun n => (hc j.val n).of_le (by simp))
      ((hu j.val).mono h₀) ((hl j.val).mono_measure hh)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd j.val)
        (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hh)
  let u := fun n y => ∑ j, φ j n y
  let G := fun y => ∑ j, T j y
  have huc (n) : ContDiff ℝ 1 (u n) := ContDiff.sum (f := fun j => φ j n) fun j _ => hφ j n
  have he (y) (hy : y ∈ S) : (∑ j, w y * f j y) = w y * ζ y := by
    by_cases hz : y ∈ tsupport ζ
    · simp only [f,Pi.mul_apply,← Finset.mul_sum,← Finset.sum_mul,← finsum_eq_sum_of_fintype,
        ρ.sum_eq_one (show y ∈ K from ⟨hy,hz⟩),one_mul]
    simp [f,image_eq_zero_of_notMem_tsupport hz]
  refine ⟨G,u,huc,fun n => band_curl_scale_bounded hs hm
    ((toDual ℝ E3).symm.continuous.comp ((huc n).continuous_fderiv one_ne_zero)) 2,
    memLp_finsetSum _ (fun j _ => (h j).1),?_,?_,?_⟩
  · have hh := tendsto_finsetSum (Finset.univ : Finset s) fun j _ => (h j).2.2
    simp only [Finset.sum_const_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) ?_
    intro n
    have he : gradient (u n) - G = ∑ j, (gradient (φ j n) - T j) := by
      funext y
      have huu : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (φ j n) y :=
        fun j _ => (hφ j n).differentiable one_ne_zero y
      simp only [u,G,gradient,Pi.sub_apply,Finset.sum_apply,fderiv_fun_sum huu,map_sum,
        Finset.sum_sub_distrib]
    dsimp only
    rw [he]
    exact eLpNorm_sum_le (by norm_num)
  · intro y hy
    rw [← he y hy]
    exact tendsto_finsetSum _ fun j _ => (h j).2.1 y hy
  let D := fun (j : s) n => (ψ j.val n - w) • f j
  have hD (j : s) : Tendsto (fun n => eLpNorm (D j n) 2 ((μ).restrict S)) atTop (𝓝 0) := by
    have h₀ : S ∩ (V ∩ O j.val) ⊆ U ∩ O j.val :=
      fun _ h => ⟨hvu ⟨h.1,h.2.1⟩,h.2.2⟩
    exact higher_error_value (ho.inter (ho' _))
      (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hts j x) hx))
      (band_curl_scale_bounded hs hm (hf j).continuous 2)
      (higher_error_uniform (hS.inter (ho.inter (ho' _)).measurableSet)
        (fun n => (hc j.val n).continuous) (hw.mono (h₀.trans inter_subset_left))
        ((hu j.val).mono h₀))
  have hh := tendsto_finsetSum (Finset.univ : Finset s) fun j _ => hD j
  simp only [Finset.sum_const_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) ?_
  intro n
  have hsum : u n - w * ζ =ᵐ[(μ).restrict S] ∑ j, D j n := by
    filter_upwards [ae_restrict_mem hS] with y hy
    simp only [u,D,φ,Finset.sum_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,
      sub_mul,Finset.sum_sub_distrib,he y hy]
  exact (eLpNorm_congr_ae hsum).le.trans (eLpNorm_sum_le (by norm_num))

end RemovableSingularityLean.Weights
