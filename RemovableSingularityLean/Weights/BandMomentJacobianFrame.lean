/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlMeeting
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.OneSidedCurvature.TubeCrossIdentity
import Mathlib.Tactic.Ring

/-!
# Sign and size of the projected derivative in the annular frame

§7. The frame e,b has e × b = n. In the div-curl bound
the Jacobian occurs on the left. Moving it to the right gives
exactly the cyclic sum with the negative rotation in bandCurlPair.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature WithLp
open scoped RealInnerProductSpace

private theorem band_moment_minor_pair {e b n : E3} (ho : tubeCross e b = n) (v w : E3) :
    bandCurlPair n v w = -(⟪v,e⟫ * ⟪w,b⟫ - ⟪v,b⟫ * ⟪w,e⟫) := by
  have hp : ⟪tubeCross n v,w⟫ = ⟪tubeCross v w,n⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,tubeCross]
    exact triple_product_permutation (ofLp w) (ofLp n) (ofLp v)
  rw [band_curl_pair,inner_neg_left,hp,← ho,tube_cross_pair]
  simp only [real_inner_comm e,real_inner_comm b]
  ring

private theorem band_moment_minor_sum (n a b : E3) :
    (∑ i : Fin 3, n (i+2) * (-(a i * b (i+1) - b i * a (i+1)))) =
      -⟪tubeCross a b,n⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,tubeCross,ofLp_toLp,
    cross_apply,Matrix.vec3_dotProduct,Fin.sum_univ_three]
  change n 2 * (-(a 0 * b 1 - b 0 * a 1)) + n 0 * (-(a 1 * b 2 - b 1 * a 2)) +
    n 1 * (-(a 2 * b 0 - b 2 * a 0)) = -(n 0 * (a 1*b 2-a 2*b 1) +
      n 1 * (a 2*b 0-a 0*b 2) + n 2 * (a 0*b 1-a 1*b 0))
  ring

theorem band_moment_jacobian_frame {e b n a z : E3} {L : Fin 3 → E3}
    (ho : tubeCross e b = n)
    (ha : ∀ i, a i = ⟪L i,e⟫) (hz : ∀ i, z i = ⟪L i,b⟫) :
    (∑ i : Fin 3, n (i+2) * bandCurlPair n (L i) (L (i+1))) =
      -(⟪a,e⟫*⟪z,b⟫ - ⟪a,b⟫*⟪z,e⟫) := by
  simp only [band_moment_minor_pair ho,← ha,← hz,band_moment_minor_sum]
  rw [← ho,tube_cross_pair,real_inner_comm e a,real_inner_comm b z,real_inner_comm e z,
    real_inner_comm b a,mul_comm ⟪e,z⟫]

theorem band_moment_curl_frame {e b n a z : E3} {L : Fin 3 → E3}
    (ho : tubeCross e b = n)
    (ha : ∀ i, a i = ⟪L i,e⟫) (hz : ∀ i, z i = ⟪L i,b⟫) :
    let E := EuclideanSpace.basisFun (Fin 3) ℝ
    (∑ i : Fin 3, bandCurlPair n (E i) (L i)) = ⟪a,b⟫ - ⟪z,e⟫ := by
  intro E
  have he (v : E3) (i : Fin 3) : ⟪E i,v⟫ = v i := by
    rw [← E.repr_apply_apply,EuclideanSpace.basisFun_repr]
  simp only [band_moment_minor_pair ho,he,← ha,← hz,neg_sub,Finset.sum_sub_distrib,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]

theorem band_moment_derivative_frame {e b n a z : E3} {L : Fin 3 → E3}
    (ho : tubeCross e b = n) (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hb : ‖b‖ = 1) (ht : ⟪e,b⟫ = 0)
    (ha : ∀ i, a i = ⟪L i,e⟫) (hz : ∀ i, z i = ⟪L i,b⟫) :
    (∑ i : Fin 3, ‖svProj n (L i)‖^2) = ‖a‖^2 + ‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := tube_cross_identity e b e b (L i)
  dsimp only at h
  rw [ho,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,real_inner_self_eq_norm_sq,hb,
    one_pow,real_inner_self_eq_norm_sq,he,one_pow,ht,real_inner_comm e b,ht] at h
  simp only [one_mul,mul_one,mul_zero,zero_mul,sub_zero] at h
  change ‖L i - ⟪n,L i⟫ • n‖^2 = _
  rw [h,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ht,
    norm_smul,norm_smul,he,hb,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    ha,hz,real_inner_comm e (L i),real_inner_comm b (L i)]
  ring

end RemovableSingularityLean.Weights
