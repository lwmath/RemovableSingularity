/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeEntries
public import RemovableSingularityLean.Weights.BandCubeFrameGerm
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate

/-!
# Physical values on an arbitrary frame and on a fixed patch

§6 and §7. The interior term is projected
at the center. Only the absolute value of the rotated mixed term
is used, so neither the surface nor the patch needs an orientation.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine Finset InnerProductSpace LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Topology

local notation "Output" => E3 × E3 × ℝ × ℝ × ℝ × ℝ

variable {S : Set E3} {s r : Finset ℝ} {a d : ℝ → E3 → ℝ} {M T : ℝ}
  {δ : ℕ → ℝ} {i : ℕ} {x : E3} {p n N : E3 → E3}

/-- Evaluate one ray using actual signed distances. -/
@[expose] noncomputable def bandCubeRayValues (F : E3 → E3 → ℝ)
    (x ν : E3) (r : Finset ℝ) (w g : ℝ → ℝ) (θ T : ℝ) (Y V : ℝ → E3) : Output :=
  let P := joP F (x,ν)
  let Q := fun y => (toDual ℝ E3).symm (P (Y y))
  let av := fun B : ℝ → ℝ => ∫ u, bandA g θ r 0 id w T B u ∂biasMeasure
  (svProj ν (interiorAverage r w g θ T V 0), vectorDropAverage r w g θ T Y 0,
    edgeAverage r w g θ T (fun _ _ => Q) V 0,
    |edgeAverage r w g θ T (fun _ _ y => -tubeCross ν (Y y)) V 0|,
    av (fun y => P (Y y) (Y y)),av (fun _ => 1))

/-- The same six quantities with the original patch labels. -/
@[expose] noncomputable def bandCubePatchValues (F : E3 → E3 → ℝ)
    (W : E3 → ℝ) (Z : E3 → E3) (g : ℝ → ℝ) (θ T : ℝ) (n : E3 → E3)
    (s : Finset ℝ) (a : ℝ → E3 → ℝ) (x : E3) : Output :=
  let b := fun y => a y x
  let f := fun y => bandPoint x (n x) (b y)
  let m := W ∘ f
  let V := Z ∘ f
  let Y := fun y => svProj (n x) (bandRaise x (bandHeightForm id a x y))
  let P := joP F (x,n x)
  let Q := fun y => (toDual ℝ E3).symm (P (Y y))
  let av := fun B : ℝ → ℝ => ∫ u, bandA g θ s 0 b m T B u ∂biasMeasure
  (svProj (n x) (∫ u, bandH g θ s b m T V u ∂biasMeasure),
    ∫ u, bandA g θ s 0 b m T Y u ∂biasMeasure,
    bandCubeMixed s b m g θ T Q V,
    |bandCubeMixed s b m g θ T (fun y => -tubeCross (n x) (Y y)) V|,
    av (fun y => P (Y y) (Y y)),av (fun _ => 1))

private theorem band_cube_rotated {ν e : E3} (h : ν = e ∨ ν = -e)
    (r : Finset ℝ) (w g : ℝ → ℝ) (θ T : ℝ) (Y V : ℝ → E3) :
    |edgeAverage r w g θ T (fun _ _ y => -tubeCross ν (Y y)) V 0| =
      |edgeAverage r w g θ T (fun _ _ y => -tubeCross e (Y y)) V 0| := by
  rcases h with rfl|rfl
  · rfl
  have he : edgeAverage r w g θ T (fun _ _ y => -tubeCross (-e) (Y y)) V 0 =
      -edgeAverage r w g θ T (fun _ _ y => -tubeCross e (Y y)) V 0 := by
    simp only [edgeAverage,← tubeCrossL_apply,map_neg,neg_apply,neg_neg,
      inner_neg_left,mul_neg,integral_neg,Finset.sum_neg_distrib]
  rw [he,abs_neg]

theorem band_cube_ray_patch (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : 0 < ‖x‖)
    (hpatch : bandPatch S (bandLength (δ (i+1)*M)) x n s a)
    (hf : bandFrame S M δ i x p N r d)
    (ht : ∀ t ∈ bandAtoms S x (gapBaseNormal S x x) (bandLength (δ (i+1)*M)),
      ∃ f, defines_surface_at 2 f S (bandPoint x (gapBaseNormal S x x) t) ∧
        fderiv ℝ f (bandPoint x (gapBaseNormal S x x) t) (gapBaseNormal S x x) ≠ 0)
    {F : E3 → E3 → ℝ} (hh : ∀ v (t : ℝ), F x (t • v) = |t| * F x v)
    {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g) (θ : ℝ)
    {W : E3 → ℝ} (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    {W' : E3 → ℝ} {Z' : E3 → E3} (hw' : EqOn W W' (countDomain S M δ i))
    (hZ' : EqOn (bandZ S W θ) Z' (countDomain S M δ i)) :
    let T := bandLength (δ (i+1)*M)
    let w := bandMass W x (N x)
    let V := fun y => bandZ S W θ (bandPoint x (N x) y)
    let Y := fun y => bandRaise x (bandHeightForm p d x y)
    bandCubeRayValues F x (gapBaseNormal S x x) r w g θ T Y V =
      bandCubePatchValues F W' Z' g θ T n s a x := by
  intro T w V Y
  obtain ⟨b,hb,hsg,h₀,hr,hpoint,hY⟩ := band_cube_frame_match hs hx hx' hpatch hf ht
  have hz := hf.2.2.2.2.2.2.2.1
  have hc (z) (hz' : z ∈ r) : bandPoint x (N x) z ∈ countDomain S M δ i := by
    simpa only [bandHit,hf.1,hf.2.2.2.2.2.2.2.2.2.1 z hz'] using
      (hf.2.2.2.2.2.2.2.2.2.2.2.1 z hz').2.2.2
  have hdom (y) (hy : y ∈ s) (h : |b y| ≤ T) :
      bandPoint x (N x) (b y) ∈ countDomain S M δ i :=
    hc _ (by rw [hr]; exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,h⟩))
  let f := fun y => bandPoint x (n x) (a y x)
  let U := fun y => svProj (n x) (bandRaise x (bandHeightForm id a x y))
  have hm (y) (hy : y ∈ s) (h : |b y| ≤ T) : w (b y) = (W' ∘ f) y :=
    (hw' (hdom _ hy h)).trans (congrArg W' (hpoint y))
  have hV (y) (hy : y ∈ s) (h : |b y| ≤ T) : V (b y) = (Z' ∘ f) y :=
    (hZ' (hdom _ hy h)).trans (congrArg Z' (hpoint y))
  have hn := (hpatch.2.2.2.2.self_of_nhdsWithin hx).1
  have hP : joP F (x,gapBaseNormal S x x) = joP F (x,n x) := by
    rcases hn with h|h
    · rw [h]
    rw [h,tube_hessian_even hh]
  obtain ⟨hH,hA,hM⟩ := band_cube_entries hb hsg hpatch.2.1 h₀ hr hm g θ
  have hdrop := band_line_drop (a := id) (s := r) (m := w)
    (fun _ _ _ _ h => h) rfl hz (by rw [Finset.image_id]; exact fun z hz' => hw _ (hc z hz')) hg hi θ T Y
  simp only [Finset.image_id,id_eq] at hdrop
  let P := joP F (x,n x)
  let Q := fun v => (toDual ℝ E3).symm (P v)
  let R := fun v => -tubeCross (n x) v
  have hedge (B : E3 → E3) := hM (B ∘ Y) (B ∘ U) V (Z' ∘ f)
    (fun y hy h hne => congrArg B (hY y hy h hne)) hV
  unfold bandCubeRayValues bandCubePatchValues
  dsimp only
  rw [band_cube_proj_sign hn,hP,band_cube_rotated hn,hH V _ hV,← hdrop]
  exact Prod.ext rfl (Prod.ext (hA Y U hY) (Prod.ext (hedge Q)
    (Prod.ext (congrArg abs (hedge R))
      (Prod.ext (hA _ _ (fun y hy h hne => congrArg (fun v => P v v) (hY y hy h hne)))
        (hA _ _ (fun _ _ _ _ => rfl))))))

end RemovableSingularityLean.Weights
