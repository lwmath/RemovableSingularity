/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPatch
public import RemovableSingularityLean.Weights.BandHeightTangent
import RemovableSingularityLean.Weights.BandLiftEqual
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The same physical derivative in every normal frame

§6. Transversality gives uniqueness of the
displacement vector even at an endpoint. Only its norm enters the
logarithmic derivative. The new retraction has derivative equal to
orthogonal projection onto the tangent plane.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real InnerProductSpace LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Topology

variable {S : Set E3} {s r : Finset ℝ} {a d : ℝ → E3 → ℝ} {M T : ℝ}
  {δ : ℕ → ℝ} {i : ℕ} {x : E3} {p n N : E3 → E3}

private theorem band_cube_frame_sign {e f g : E3} (h : e = f ∨ e = -f)
    (h' : e = g ∨ e = -g) : f = g ∨ f = -g := by
  rcases h with h₁|h₁
  · rwa [h₁] at h'
  rw [h₁] at h'
  rcases h' with h'|h'
  · exact Or.inr (by rw [← h',neg_neg])
  exact Or.inl (neg_injective h')

theorem band_cube_proj_sign {e f : E3} (h : e = f ∨ e = -f) : svProj e = svProj f := by
  rcases h with h|h
  · rw [h]
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  change v - ⟪-f,v⟫ • (-f) = v - ⟪f,v⟫ • f
  rw [inner_neg_left,neg_smul,smul_neg,neg_neg]

private theorem band_cube_frame_transverse
    (ht : ∀ t ∈ bandAtoms S x (gapBaseNormal S x x) T,
      ∃ f, defines_surface_at 2 f S (bandPoint x (gapBaseNormal S x x) t) ∧
        fderiv ℝ f (bandPoint x (gapBaseNormal S x x) t) (gapBaseNormal S x x) ≠ 0)
    {e : E3} (he : gapBaseNormal S x x = e ∨ gapBaseNormal S x x = -e)
    {t : ℝ} (hy : t ∈ bandAtoms S x e T) :
    ∃ f, defines_surface_at 2 f S (bandPoint x e t) ∧
      fderiv ℝ f (bandPoint x e t) e ≠ 0 := by
  rcases he with h|h
  · rw [h] at ht
    exact ht t hy
  rw [h] at ht
  have hh : bandPoint x (-e) (-t) = bandPoint x e t := by
    rw [bandPoint,neg_mul,neg_smul,smul_neg,neg_neg]; rfl
  obtain ⟨f,hf,hd⟩ := ht (-t) ⟨by rw [abs_neg]; exact hy.1,by rw [hh]; exact hy.2⟩
  rw [hh] at hf hd
  exact ⟨f,hf,by simpa only [map_neg,neg_ne_zero] using hd⟩

private theorem band_cube_frame_height (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : 0 < ‖x‖)
    (hpatch : bandPatch S (bandLength (δ (i+1)*M)) x n s a)
    (hf : bandFrame S M δ i x p N r d)
    (ht : ∀ t ∈ bandAtoms S x (gapBaseNormal S x x) (bandLength (δ (i+1)*M)),
      ∃ f, defines_surface_at 2 f S (bandPoint x (gapBaseNormal S x x) t) ∧
        fderiv ℝ f (bandPoint x (gapBaseNormal S x x) t) (gapBaseNormal S x x) ≠ 0)
    {y t : ℝ} (hy : y ∈ s) (hy' : y ≠ 0) (ht' : t ∈ r)
    (he : (a y x * ‖x‖) • n x = (t * ‖x‖) • N x) :
    bandRaise x (bandHeightForm p d x t) =
      svProj (n x) (bandRaise x (bandHeightForm id a x y)) := by
  obtain ⟨hp,hpc,hS,_,hd,hN,hsg,_,hr,h₀,_,hreg,_⟩ := hf
  obtain ⟨hn,hz,ho,ha,hv⟩ := hpatch
  have hbase := hv.self_of_nhdsWithin hx
  have htend : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hp] using hd.continuousAt.tendsto,hS⟩
  have hu : ∀ᶠ z in 𝓝 x, ‖N z‖ = 1 := by
    filter_upwards [hsg,hS] with z h h'
    rcases h with h|h <;> simpa only [h,norm_neg] using norm_gapBaseNormal hs h'
  have hsp := hsg.self_of_nhds
  rw [hp] at hsp hr
  obtain ⟨f,hf,hdf⟩ := band_cube_frame_transverse ht hsp ((hr t).mp ht')
  have hd' := hreg t ht'
  have htr : bandPoint (p x) (N x) (d t x) = bandPoint x (N x) t := by
    rw [hp,h₀ t ht']
  rw [← htr] at hf hdf
  let B := fun z => (a y (p z) * ‖p z‖) • n (p z)
  have hc : ContinuousAt B x :=
    (((show ContinuousAt (a y) (p x) by rw [hp]; exact (ha y hy).continuousAt).comp
      hd.continuousAt).mul hd.continuousAt.norm).smul
      ((show ContinuousAt n (p x) by rw [hp]; exact hn.continuousAt).comp hd.continuousAt)
  have hb : ∀ᶠ z in 𝓝 x, p z + B z ∈ S ∧ ∃ c : ℝ, B z = c • N z := by
    filter_upwards [htend.eventually hv,hsg] with z h h'
    refine ⟨h.2.2.1 y hy,?_⟩
    rcases band_cube_frame_sign h.1 h' with hh|hh <;>
      simp only [B,hh,smul_neg,← neg_smul] <;> exact ⟨_,rfl⟩
  have hh := band_lift_equal hpc hN (by rwa [hp]) hd'.1.continuousAt hd'.2.2.1
    hf hdf hc (by unfold B; rw [hp,h₀ t ht',he]) hu hb
  let G := fun z => log (|a y z| * ‖z‖)
  have heq : (fun z => log (|d t z| * ‖p z‖)) =ᶠ[𝓝 x] G ∘ p := by
    filter_upwards [hh,hu,htend.eventually hv,hS] with z h hu' hv' hS'
    have hn' : ‖n (p z)‖ = 1 := by
      rcases hv'.1 with h'|h' <;> simpa only [h',norm_neg] using norm_gapBaseNormal hs hS'
    exact congrArg log (by simpa only [B,norm_smul,Real.norm_eq_abs,abs_mul,abs_norm,
      hu',hn',mul_one] using congrArg norm h)
  have hne : a y x ≠ 0 := (ho.injOn.ne hy hz hy').trans_eq hbase.2.1
  have hg : DifferentiableAt ℝ G x :=
    ((((ha y hy).differentiableAt one_ne_zero).abs hne).mul
      (differentiableAt_id.norm ℝ (norm_pos_iff.mp hx'))).log
        (mul_pos (abs_pos.mpr hne) hx').ne'
  have heq' : bandHeightForm p d x t =
      (bandHeightForm id a x y).comp (svProj (n x)) := by
    unfold bandHeightForm
    rw [heq.fderiv_eq,fderiv_comp x (show DifferentiableAt ℝ G (p x) by rwa [hp])
      hd.differentiableAt,hp,hd.fderiv,band_cube_proj_sign hbase.1]
    rfl
  rw [heq']
  apply ext_inner_right ℝ
  intro v
  rw [tube_proj_inner]
  change ⟪‖x‖ • (toDual ℝ E3).symm _,v⟫ =
    ⟪‖x‖ • (toDual ℝ E3).symm _,svProj (n x) v⟫
  rw [real_inner_smul_left,real_inner_smul_left,toDual_symm_apply,toDual_symm_apply]
  rfl

theorem band_cube_frame_match (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : 0 < ‖x‖)
    (hpatch : bandPatch S (bandLength (δ (i+1)*M)) x n s a)
    (hf : bandFrame S M δ i x p N r d)
    (ht : ∀ t ∈ bandAtoms S x (gapBaseNormal S x x) (bandLength (δ (i+1)*M)),
      ∃ f, defines_surface_at 2 f S (bandPoint x (gapBaseNormal S x x) t) ∧
        fderiv ℝ f (bandPoint x (gapBaseNormal S x x) t) (gapBaseNormal S x x) ≠ 0) :
    let T := bandLength (δ (i+1)*M)
    let A := fun y => a y x
    ∃ b : ℝ → ℝ, InjOn b s ∧ (b = A ∨ b = -A) ∧ b 0 = 0 ∧
      r = (s.filter (fun y => |b y| ≤ T)).image b ∧
      (∀ y, bandPoint x (N x) (b y) = bandPoint x (n x) (a y x)) ∧
      (∀ y ∈ s, |b y| ≤ T → y ≠ 0 →
        bandRaise x (bandHeightForm p d x (b y)) =
          svProj (n x) (bandRaise x (bandHeightForm id a x y))) := by
  intro T A
  have h := hpatch.2.2.2.2.self_of_nhdsWithin hx
  have hn := hf.2.2.2.2.2.2.1.self_of_nhds
  have hr := hf.2.2.2.2.2.2.2.2.1
  rw [hf.1] at hn hr
  have he := band_cube_frame_sign hn h.1
  have hid : ∀ t, t ∈ bandAtoms S x (n x) T ↔
      t ∈ (s.filter (fun y => |A y| ≤ T)).image A := by
    intro t
    rw [h.2.2.2 t,← Finset.filter_image (p := fun z : ℝ => |z| ≤ T),Finset.mem_filter]
  obtain ⟨b,hb,hsg,h₀,himage,hpoint⟩ : ∃ b : ℝ → ℝ, InjOn b s ∧ (b = A ∨ b = -A) ∧
      b 0 = 0 ∧ r = (s.filter (fun y => |b y| ≤ T)).image b ∧
      ∀ y, bandPoint x (N x) (b y) = bandPoint x (n x) (a y x) := by
    rcases he with he|he
    · refine ⟨A,hpatch.2.2.1.injOn,Or.inl rfl,h.2.1,?_,fun _ => by rw [he]⟩
      ext t
      rw [hr t,he,hid]
    refine ⟨-A,fun _ hy _ hz h' => hpatch.2.2.1.injOn hy hz (neg_injective h'),Or.inr rfl,
      by simp only [Pi.neg_apply,A,h.2.1,neg_zero],?_,?_⟩
    · ext t
      rw [hr t,he,show t ∈ bandAtoms S x (-n x) T ↔ -t ∈ bandAtoms S x (n x) T by
        simp [bandAtoms,bandPoint,neg_mul],hid]
      simp only [Finset.mem_image,Finset.mem_filter,Pi.neg_apply,abs_neg,neg_eq_iff_eq_neg]
    intro y
    simp only [Pi.neg_apply,A,he,bandPoint,neg_mul,neg_smul,smul_neg,neg_neg]
  refine ⟨b,hb,hsg,h₀,himage,hpoint,?_⟩
  intro y hy hc hne
  refine band_cube_frame_height hs hx hx' hpatch hf ht hy hne ?_ (add_left_cancel (hpoint y).symm)
  rw [himage]
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,hc⟩)

end RemovableSingularityLean.Weights
