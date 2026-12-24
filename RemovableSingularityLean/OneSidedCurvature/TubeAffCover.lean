/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCover
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# An oriented target patch for the affine comparison

§4. On a smaller ambient window a single defining equation
induces the prescribed orientation and the horizontal image lies in
the reference disk. Shrink the parameter disk once more, keeping the
given point in its interior, to have a surface germ along the closed disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff Manifold

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S W V : Set E3} {N : E3 → E3} {x : E3}

private theorem tube_aff_reverse_eqn {g : E3 → ℝ} (hg : defines_surface_at 2 g S x) :
    defines_surface_at 2 (-g) S x ∧ leafNormal (-g) x = -leafNormal g x := by
  have hc : ContDiffAt ℝ 2 g x := hg.1.contDiffAt
  refine ⟨⟨hc.neg.contMDiffAt,?_,?_⟩,?_⟩
  · have hn := hg.2.1
    rw [mfderiv_eq_fderiv] at hn ⊢
    rw [fderiv_neg]
    exact neg_ne_zero.mpr hn
  · filter_upwards [hg.2.2] with y hy
    rwa [Pi.neg_apply,neg_eq_zero]
  rw [leafNormal,leafNormal,gradient,gradient,fderiv_neg,map_neg,norm_neg,smul_neg]

private theorem tube_aff_orient (hs : embedded_surface S) (ho : IsOpen W)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hx : x ∈ S ∩ W) :
    ∃ d : E3 → ℝ, ∀ᶠ y in 𝓝[S] x, defines_surface_at 2 d S y ∧ leafNormal d y = N y := by
  obtain ⟨g,hg⟩ := hs x hx.1
  have hW : W ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.2)
  have hc : ContinuousWithinAt N S x := by
    have h := hN x hx
    rwa [ContinuousWithinAt,nhdsWithin_inter_of_mem' hW] at h
  have hu : ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (N y) := by
    filter_upwards [self_mem_nhdsWithin,hW] with y hy hyW using hn y ⟨hy,hyW⟩
  have hl := gap_local_normal_eventually hg
  have hl' := hl.filter_mono (nhdsWithin_le_nhds (s := S))
  have hm : ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (gapLocalNormal g y) := by
    filter_upwards [hl'] with y hy
    obtain ⟨_,h₁,hf,h₂⟩ := hy
    exact ⟨h₁,g,⟨hf.1.of_le (by decide),hf.2⟩,fun v => (h₂ v).mp⟩
  have he := gap_normal_eventuallyEq_or_neg hx.1 hc
    hl.self_of_nhds.1.continuousAt.continuousWithinAt hu hm
  rcases he with h|h
  · refine ⟨g,?_⟩
    filter_upwards [hl',h] with y hy heq using ⟨hy.2.2.1,heq.symm⟩
  refine ⟨-g,?_⟩
  filter_upwards [hl',h] with y hy heq
  obtain ⟨h₁,h₂⟩ := tube_aff_reverse_eqn hy.2.2.1
  exact ⟨h₁,h₂.trans heq.symm⟩

private theorem tube_aff_disk (hV : IsOpen V) (hw : V ⊆ W)
    (p : SVPatch (S ∩ V) N) {r : ℝ} (hrr : r < p.r) :
    ∃ O : Set E3, IsOpen O ∧ (S ∩ W) ∩ O = p.X '' ball 0 r ∧
      ∀ z ∈ p.O ∩ V, p.Q z ∈ ball 0 r → z ∈ O := by
  have hsub : closedBall (0 : Plane) r ⊆ ball 0 p.r := closedBall_subset_ball hrr
  have hk := hsub.trans ball_subset_closedBall
  let O := (p.O ∩ V) ∩ p.Q ⁻¹' ball 0 r
  have hop : IsOpen O := (p.ho.inter hV).inter (isOpen_ball.preimage p.hQ.continuous)
  have hiso : (S ∩ W) ∩ O = p.X '' ball 0 r := by
    ext z
    constructor
    · intro hz
      have h : z ∈ (S ∩ V) ∩ p.O := ⟨⟨hz.1.1,hz.2.1.2⟩,hz.2.1.1⟩
      rw [p.hiso] at h
      obtain ⟨u,hu,hu'⟩ := h
      have hq : p.Q z = u := by rw [← hu',p.hinv _ (ball_subset_closedBall hu)]
      exact ⟨p.Q z,hz.2.2,by rw [hq,hu']⟩
    rintro ⟨u,hu,rfl⟩
    have h := sv_patch_mem p (hsub (ball_subset_closedBall hu))
    refine ⟨⟨h.1.1,hw h.1.2⟩,⟨h.2,h.1.2⟩,?_⟩
    change p.Q (p.X u) ∈ ball 0 r
    rwa [p.hinv _ (hk (ball_subset_closedBall hu))]
  exact ⟨O,hop,hiso,fun _ hz hq => ⟨hz,hq⟩⟩

private theorem tube_aff_patch (hw : V ⊆ W) (p : SVPatch (S ∩ V) N) {r : ℝ}
    (hk : closedBall (0 : Plane) r ⊆ closedBall 0 p.r) {O : Set E3}
    (hop : IsOpen O) (hiso : (S ∩ W) ∩ O = p.X '' ball 0 r) :
    ∃ q : SVPatch (S ∩ W) N, q.O = O ∧ q.r = r ∧ q.X = p.X := by
  let q : SVPatch (S ∩ W) N :=
    ⟨r,p.X,p.Q,O,hop,hiso,fun y hy => ⟨(p.hmem y (hk hy)).1,hw (p.hmem y (hk hy)).2⟩,
      p.hQ,fun y hy => p.hinv y (hk hy),fun y hy => p.hc y (hk hy),
      fun y hy => p.hi y (hk hy),fun y hy => p.hN y (hk hy),
      fun y hy => p.hn y (hk hy),fun y hy => p.ht y (hk hy)⟩
  exact ⟨q,rfl,rfl,rfl⟩

private theorem tube_aff_shrink (hV : IsOpen V) (hw : V ⊆ W)
    (p : SVPatch (S ∩ V) N) (hx : x ∈ S ∩ V) (hp : x ∈ p.O) :
    ∃ q : SVPatch (S ∩ W) N, x ∈ q.O ∧ ∀ y ∈ closedBall 0 q.r,
      q.X y ∈ S ∩ V ∧ ∀ᶠ z in 𝓝 y, q.X z ∈ S := by
  have hqx : p.Q x ∈ ball 0 p.r := by
    have h : x ∈ (S ∩ V) ∩ p.O := ⟨hx,hp⟩
    rw [p.hiso] at h
    obtain ⟨u,hu,hux⟩ := h
    rw [← hux,p.hinv _ (ball_subset_closedBall hu)]
    exact hu
  obtain ⟨r,hr,hrr⟩ := exists_between (mem_ball.mp hqx)
  have hsub : closedBall (0 : Plane) r ⊆ ball 0 p.r := closedBall_subset_ball hrr
  have hk := hsub.trans ball_subset_closedBall
  obtain ⟨O,hop,hiso,ho⟩ := tube_aff_disk hV hw p hrr
  obtain ⟨q,hO,hr',hX⟩ := tube_aff_patch hw p hk hop hiso
  refine ⟨q,?_,?_⟩
  · rw [hO]
    exact ho x ⟨hp,hx.2⟩ (mem_ball.mpr hr)
  rw [hr',hX]
  intro y hy
  refine ⟨p.hmem y (hk hy),?_⟩
  filter_upwards [isOpen_ball.mem_nhds (hsub hy)] with z hz using (sv_patch_mem p hz).1.1

theorem tube_aff_cover {P : E3 → Plane} {s : ℝ} (hs : embedded_surface S) (ho : IsOpen W)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hx : x ∈ S ∩ W) (hP : ContinuousAt P x) (h₀ : P x = 0) (hs' : 0 < s) :
    ∃ (q : SVPatch (S ∩ W) N) (d : E3 → ℝ), x ∈ q.O ∧
      MapsTo (P ∘ q.X) (closedBall 0 q.r) (closedBall 0 s) ∧
      (∀ y ∈ closedBall 0 q.r, ∀ᶠ z in 𝓝 y, q.X z ∈ S) ∧
      ∀ y ∈ closedBall 0 q.r, defines_surface_at 2 d S (q.X y) ∧
        leafNormal d (q.X y) = N (q.X y) := by
  obtain ⟨d,hd⟩ := tube_aff_orient hs ho hN hn hx
  have hpx : P x ∈ ball 0 s := by rw [h₀]; exact mem_ball_self hs'
  have h : ∀ᶠ y in 𝓝 x, y ∈ W ∧ P y ∈ ball 0 s ∧
      (y ∈ S → defines_surface_at 2 d S y ∧ leafNormal d y = N y) :=
    (ho.eventually_mem hx.2).and
      ((hP.eventually (isOpen_ball.mem_nhds hpx)).and (eventually_nhdsWithin_iff.mp hd))
  obtain ⟨V,hV,hVo,hxV⟩ := _root_.mem_nhds_iff.mp h
  have hw : V ⊆ W := fun _ hy => (hV hy).1
  have hsub : S ∩ V ⊆ S ∩ W := inter_subset_inter_right S hw
  obtain ⟨p,hp⟩ := sv_cover hs hVo (hN.mono hsub) (fun y hy => hn y (hsub hy)) x ⟨hx.1,hxV⟩
  obtain ⟨q,hq,hmem⟩ := tube_aff_shrink hVo hw p ⟨hx.1,hxV⟩ hp
  refine ⟨q,d,hq,fun y hy => ball_subset_closedBall (hV (hmem y hy).1.2).2.1,
    fun y hy => (hmem y hy).2,?_⟩
  intro y hy
  exact (hV (hmem y hy).1.2).2.2 (hmem y hy).1.1

end RemovableSingularityLean.OneSidedCurvature
