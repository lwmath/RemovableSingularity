/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVTransport
public import RemovableSingularityLean.LocalGeometry.AVAreaContinuous
import RemovableSingularityLean.LocalGeometry.AVCompact
import RemovableSingularityLean.Foundations.Flow
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A uniform interval for the varifold pushforward

§2. The flow agrees locally with the identity off the closed
support. Above the support, compactness of the unit normal bundle makes
the interval of regularity independent of the plane.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Topology NormedSpace
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

private theorem av_fixed_area {x y : N} (h : y = x)
    {A : TangentSpace I₃ x →L[ℝ] TangentSpace I₃ y}
    (hA : HEq A (ContinuousLinearMap.id ℝ (TangentSpace I₃ x))) (n : TangentSpace I₃ x) :
    Function.Bijective A ∧ (⟨y,avArea A n⟩ : TangentBundle I₃ N) = ⟨x,n⟩ := by
  subst y
  rw [eq_of_heq hA, avArea_id]
  exact ⟨Function.bijective_id, rfl⟩

variable [IsManifold I₃ ∞ N] {X : (x : N) → TangentSpace I₃ x}
  {Φ : ℝ → N → N} {ε t : ℝ}

private theorem av_moved_fixed
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (ht : t ∈ Ioo (-ε) ε) (p : AVUnit N) (hx : p.val.1 ∉ closure {x | X x ≠ 0}) :
    Function.Bijective (mfderiv I₃ I₃ (Φ t) p.val.1) ∧ avMoved (Φ t) p = p.val := by
  have he : Φ t =ᶠ[𝓝 p.val.1] id := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact variation_flow_fixed hX h₀ hf
      (Classical.byContradiction fun hz => hy (subset_closure hz)) ht
  have hd := he.mfderiv_eq (I := I₃) (I' := I₃)
  rw [mfderiv_id] at hd
  exact av_fixed_area he.eq_of_nhds (A := mfderiv I₃ I₃ (Φ t) p.val.1) (heq_of_eq hd) p.val.2

/-- On every plane based outside the closed support the energy stays fixed. -/
theorem av_flow_fixed
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (ht : t ∈ Ioo (-ε) ε) (G : (x : N) → TangentSpace I₃ x → ℝ)
    (p : AVUnit N) (hx : p.val.1 ∉ closure {x | X x ≠ 0}) :
    avValue G Φ t p = avValue G Φ 0 p := by
  have h := (av_moved_fixed hX h₀ hf ht p hx).2
  have hi : avMoved (Φ 0) p = p.val := by
    rw [h₀, avMoved, mfderiv_id, avArea_id]
    rfl
  exact congrArg (fun q : TangentBundle I₃ N => G q.1 q.2) (h.trans hi.symm)

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- Pass from local regularity on unit normals to one common time interval
of invertible spatial derivatives and continuous transport on all planes. -/
theorem av_uniform
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0})) (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hr : ∀ p : AVUnit N, ∀ᶠ u in 𝓝 ((0 : ℝ),p),
      Function.Bijective (mfderiv I₃ I₃ (Φ u.1) u.2.val.1) ∧
        ContinuousAt (fun v : ℝ × AVUnit N => avMoved (Φ v.1) v.2) u) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (∀ x, Function.Bijective (mfderiv I₃ I₃ (Φ t) x)) ∧
      Continuous (avImage (Φ t)) ∧ Continuous (avJac (Φ t)) := by
  let K := closure {x | X x ≠ 0}
  let C := {p : AVUnit N | p.val.1 ∈ K}
  let O := {u : ℝ × AVUnit N | Function.Bijective (mfderiv I₃ I₃ (Φ u.1) u.2.val.1) ∧
    ContinuousAt (fun v : ℝ × AVUnit N => avMoved (Φ v.1) v.2) u}
  have hh : ({0} : Set ℝ) ×ˢ C ⊆ interior O := by
    rintro ⟨t,p⟩ ⟨(rfl : t = 0),_⟩
    exact mem_interior_iff_mem_nhds.mpr (hr p)
  obtain ⟨U,V,hu,_,hu₀,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (av_compact hk) isOpen_interior hh
  filter_upwards [hu.mem_nhds (hu₀ (mem_singleton _)),
    Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht ht'
  have ha (p : AVUnit N) : Function.Bijective (mfderiv I₃ I₃ (Φ t) p.val.1) ∧
      ContinuousAt (avMoved (Φ t)) p := by
    by_cases h : p.val.1 ∈ K
    · have hq : (t,p) ∈ O := interior_subset (hsub ⟨ht,hv h⟩)
      exact ⟨hq.1,hq.2.comp (f := fun q => (t,q)) (continuousAt_const.prodMk continuousAt_id)⟩
    · refine ⟨(av_moved_fixed hX h₀ hf ht' p h).1, ?_⟩
      have hb : Continuous (fun q : AVUnit N => q.val.1) :=
        (FiberBundle.continuous_proj E3 (fun x : N => TangentSpace I₃ x)).comp continuous_subtype_val
      apply continuous_subtype_val.continuousAt.congr_of_eventuallyEq
      filter_upwards [hb.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds h)]
        with q hq
      exact (av_moved_fixed hX h₀ hf ht' q hq).2
  have hi (x : N) : Function.Bijective (mfderiv I₃ I₃ (Φ t) x) := by
    obtain ⟨n,hn⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ (TangentSpace I₃ x) by rw [tangent_dimension]; decide)
    exact (ha ⟨⟨x,normalize n⟩, norm_normalize hn⟩).1
  have hc : Continuous (avMoved (Φ t)) := continuous_iff_continuousAt.mpr fun p => (ha p).2
  exact ⟨hi, av_continuous _ hi hc⟩

end RemovableSingularityLean.LocalGeometry
