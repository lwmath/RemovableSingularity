/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentJacobianFrame
public import RemovableSingularityLean.Weights.BandCurlOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tracing the rotated derivative

§7. The derivative of the normal in the rotation and the
field value are tangent. Their cross product contributes nothing
to the two tangential entries. The surviving curl is minus the trace.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace LocalGeometry OneSidedCurvature
open scoped ContDiff RealInnerProductSpace

local notation "E₀" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem band_moment_rotate_row (n y : E3) (i : Fin 3) :
    (∑ j : Fin 3, y j * ⟪E₀ i,-tubeCross n (E₀ j)⟫) = (-tubeCross n y) i := by
  let A := (toDual ℝ E3 (E₀ i)).comp (-tubeCrossL n)
  have hy : ∑ j : Fin 3, y j • E₀ j = y := by
    simpa only [EuclideanSpace.basisFun_repr] using (E₀).sum_repr y
  change (∑ j : Fin 3, y j * A (E₀ j)) = _
  simp_rw [← smul_eq_mul,← map_smul]
  rw [← map_sum,hy]
  change ⟪E₀ i,-tubeCross n y⟫ = _
  rw [← (E₀).repr_apply_apply,EuclideanSpace.basisFun_repr]

private theorem band_moment_rotate_column {N Y : E3 → E3} {L : Fin 3 → E3 → E3}
    {x v a : E3} (hc : ContDiff ℝ 1 N) (ha : ∀ i, a i = ⟪L i x,v⟫) :
    let A := fun (i j : Fin 3) y => ⟪E₀ i,bandCurlFlux N (fun _ => E₀ j) y⟫
    let G := fun i y => ∑ j : Fin 3,
      (Y y j • gradient (A i j) y + A i j y • L j y)
    ∀ i, (-tubeCross (fderiv ℝ N x v) (Y x) + -tubeCross (N x) a) i = ⟪G i x,v⟫ := by
  intro A G i
  have hd (j : Fin 3) : ⟪gradient (A i j) x,v⟫ =
      ⟪E₀ i,-tubeCross (fderiv ℝ N x v) (E₀ j)⟫ := by
    let P := (toDual ℝ E3 (E₀ i)).comp (-tubeCrossL.flip (E₀ j))
    have h := P.hasFDerivAt.comp x (hc.differentiable one_ne_zero x).hasFDerivAt
    rw [inner_gradient_left,show A i j = P ∘ N from rfl,h.fderiv]
    rfl
  unfold G
  change (-tubeCross (fderiv ℝ N x v) (Y x)) i + (-tubeCross (N x) a) i = _
  rw [sum_inner]
  simp only [inner_add_left,real_inner_smul_left,hd,← ha,Finset.sum_add_distrib]
  rw [← band_moment_rotate_row,← band_moment_rotate_row (N x)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem band_moment_rotate_frame {N Y : E3 → E3} {L : Fin 3 → E3 → E3}
    {x e b a z : E3} (hc : ContDiff ℝ 1 N) (hn : ‖N x‖ = 1)
    (ho : tubeCross e b = N x) (hb : tubeCross (N x) e = b) (he : tubeCross (N x) b = -e)
    (hy : ⟪N x,Y x⟫ = 0)
    (hd : ∀ v, ⟪N x,fderiv ℝ N x v⟫ = 0)
    (ha : ∀ i, a i = ⟪L i x,e⟫) (hz : ∀ i, z i = ⟪L i x,b⟫) :
    let A := fun (i j : Fin 3) y => ⟪E₀ i,bandCurlFlux N (fun _ => E₀ j) y⟫
    let G := fun i y => ∑ j : Fin 3,
      (Y y j • gradient (A i j) y + A i j y • L j y)
    (∑ i : Fin 3, bandCurlPair (N x) (E₀ i) (G i x)) = -(⟪a,e⟫+⟪z,b⟫) := by
  intro A G
  have H := band_moment_curl_frame (L := fun i => G i x) ho
    (band_moment_rotate_column (Y := Y) hc ha)
    (band_moment_rotate_column (Y := Y) hc hz)
  refine H.trans ?_
  have h (u v w : E3) (hv : ⟪v,N x⟫ = 0) : ⟪-tubeCross (fderiv ℝ N x u) (Y x) + -tubeCross (N x) w,
      tubeCross (N x) v⟫ = -⟪w,v⟫ := by
    rw [inner_add_left,inner_neg_left,inner_neg_left,tube_cross_pair,tube_cross_pair,
      hd,hy,real_inner_self_eq_norm_sq,hn,one_pow]
    simp only [hv,mul_zero,zero_mul,sub_zero,neg_zero,zero_add,one_mul]
    rw [real_inner_comm]
  have h₁ := h e e a (by rw [← ho,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]; exact dot_self_cross _ _)
  have h₂ := h b b z (by rw [← ho,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]; exact dot_cross_self _ _)
  rw [hb] at h₁
  rw [he,inner_neg_right] at h₂
  rw [h₁,neg_inj.mp h₂]
  ring

end RemovableSingularityLean.Weights
