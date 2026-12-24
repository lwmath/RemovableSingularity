/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCManifold
public import RemovableSingularityLean.Foundations.PlaneEnergy
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Tactic.NormNum

/-!
# Equality of normal components and the second variation

§2. Use the orthogonal projection onto the normal line
in the Riemannian metric. This formulation compares compactly
supported C¹ fields without choosing a continuous normal. Existence
of the second derivative follows by comparison with the zero field.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle RemovalCriteria
open scoped Bundle Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W U : Set N}
  {X Y : (x : N) → TangentSpace I₃ x} {a b : ℝ → ℝ}
variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N]
open scoped InnerProductSpace

omit [IsManifold I₃ ∞ N] [MeasurableSpace N] [BorelSpace N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N] in
/-- The kernel test is exactly equality of the orthogonal normal projections. -/
theorem nc_same_normal_iff (hs : embedded_surface S) :
    ncSameNormal S W X Y ↔ ∀ (x : N) (hx : x ∈ S ∩ W),
      (hs.tangentPlane x hx.1).valᗮ.starProjection (X x) =
        (hs.tangentPlane x hx.1).valᗮ.starProjection (Y x) := by
  have he (x : N) (hx : x ∈ S ∩ W) (f : N → ℝ) (hf : defines_surface_at 2 f S x) :
      mfderiv I₃ I₁ f x (Y x - X x) = 0 ↔
      (hs.tangentPlane x hx.1).valᗮ.starProjection (X x) =
        (hs.tangentPlane x hx.1).valᗮ.starProjection (Y x) := by
    have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num),hf.2⟩
    rw [eq_comm (a := (hs.tangentPlane x hx.1).valᗮ.starProjection (X x)),
      ← sub_eq_zero (a := (hs.tangentPlane x hx.1).valᗮ.starProjection (Y x)),
      ← map_sub,Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal,hs.tangentPlane_eq hx.1 hf']
    rfl
  constructor
  · intro h x hx
    obtain ⟨f,hf,ht⟩ := h x hx
    exact (he x hx f hf).mp ht
  · intro h x hx
    obtain ⟨f,hf⟩ := hs x hx.1
    exact ⟨f,hf,(he x hx f hf).mpr (h x hx)⟩

/-- Existence for each measured flow energy of an admissible C¹ field. -/
theorem nc_second_exists
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S V)
    (hstat : stationary G S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hx : closure {x | X x ≠ 0} ⊆ W)
    (ha : whiteFlowEnergy G S W X a) : ∃ q, ncSecond a q := by
  obtain ⟨c,hc⟩ := variation_test.exists_has_energy hstat ho hk hw
  let Z : (x : N) → TangentSpace I₃ x := fun _ => 0
  have hz : closure {x | Z x ≠ 0} ⊆ W := by simp [Z]
  have hZ : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Z x)) :=
    Bundle.contMDiff_zeroSection ℝ (fun x : N => TangentSpace I₃ x)
  have he : whiteFlowEnergy G S W Z (fun _ => c) := by
    refine ⟨1,fun _ => id,zero_lt_one,rfl,?_,?_⟩
    · intro x
      exact (isMIntegralCurve_const (show Z x = 0 from rfl)).isMIntegralCurveOn _
    · intro t _
      simpa only [image_id] using hc
  obtain ⟨q,hq,_⟩ := nc_manifold hG hs hp hstat ho hk hw X Z hX hZ hx hz _ _ ha he
  have hconst : ncSecond (fun _ => c) 0 :=
    ⟨fun _ => 0,Eventually.of_forall fun _ => hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have h := hq.add hconst
  rw [sub_add_cancel,add_zero] at h
  exact ⟨q,h⟩

/-- Two measured variations with the same initial normal velocity have
the same actual second derivative at zero, even on a multi-chart window. -/
theorem nc_normal_component
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S V)
    (hstat : stationary G S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)))
    (hx : closure {x | X x ≠ 0} ⊆ W) (hy : closure {x | Y x ≠ 0} ⊆ W)
    (hN : ∀ (x : N) (hx : x ∈ S ∩ W),
      (hs.tangentPlane x hx.1).valᗮ.starProjection (X x) =
        (hs.tangentPlane x hx.1).valᗮ.starProjection (Y x))
    (ha : whiteFlowEnergy G S W X a) (hb : whiteFlowEnergy G S W Y b) :
    ∃ q, ncSecond a q ∧ ncSecond b q := by
  obtain ⟨q,hq⟩ := nc_second_exists hG hs hp hstat ho hk hw hY hy hb
  obtain ⟨r,hr,hr₀⟩ := nc_manifold hG hs hp hstat ho hk hw X Y hX hY hx hy a b ha hb
  have h := hr.add hq
  rw [sub_add_cancel,hr₀ ((nc_same_normal_iff hs).mpr hN),zero_add] at h
  exact ⟨q,h,hq⟩

end RemovableSingularityLean.LocalGeometry
