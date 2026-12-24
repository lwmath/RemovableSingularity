/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVOperator
import RemovableSingularityLean.LocalGeometry.SVPairWeight
import RemovableSingularityLean.LocalGeometry.SVTransfer
import RemovableSingularityLean.LocalGeometry.SVSurfaceIBP
import RemovableSingularityLean.LocalGeometry.SVGlue
import RemovableSingularityLean.LocalGeometry.SVLimit

/-!
# Classical pairing over the surface window

§2. Integrate the divergence-form operator against the
speed. A partition of unity localizes the integral while keeping the
term where the derivative hits the partition. Its sum vanishes.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M S W : Set E3} {N : E3 → E3} {X : Plane → E3} {F : E3 → E3 → ℝ}
variable {A : E3 → E3 →L[ℝ] E3} {f : E3 → Fin 2 → E3}
variable {x : Plane} {y : E3} {u : E3 → ℝ}
variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "a" => svShape M N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)
local notation "Q₀" => (fun y => svQuadratic F M N f (y,svJet M N u y))
local notation "J₀" => svOperator F M N f u
local notation "C₁" => svPairBoundary F M N u

private theorem sv_pair_local
    (hM : MeasurableSet M) (hreg : ∀ y ∈ M, ContDiffAt ℝ 3 (Function.uncurry F) (y,N y))
    (hh : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hdata : ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hu : ContDiff ℝ 2 u)
    (p : SVPatch M N) (w : E3 → ℝ) (hw : ContDiff ℝ 1 w) (ht : tsupport w ⊆ p.O) :
    let R := fun y => w y * (Q₀ y + u y * J₀ y) + C₁ y (gradient w y)
    IntegrableOn R M μ ∧ (∫ y in M, R y ∂μ) = 0 := by
  intro R
  obtain ⟨v,hv,hk,htv,hvw⟩ := sv_pull_weight p hw ht
  have hshape x hx := And.intro (fun i => sv_shape_chart p (x := x) hx (b i))
    (hdata _ (sv_patch_mem p hx).1).2
  have hgg x hx := hreg _ (p.hmem x hx)
  have hhh x hx := hh _ (sv_patch_mem p (x := x) hx).1
  have hc (x) (hx : x ∈ closedBall 0 p.r) : ContDiffAt ℝ 2 (u ∘ p.X) x :=
    hu.contDiffAt.comp _ (p.hc x hx)
  obtain ⟨hi,hz⟩ := sv_pair_weight (A := a ∘ p.X) (f := f ∘ p.X) p.hc p.hi p.hN p.hn p.ht
    hgg hhh hshape hc v hv hk htv
  have heq := fun x hx => sv_operator_chart (F := F) (f := f) (w := w) p
    (x := x) hx hu (hdata _ (sv_patch_mem p hx).1).2.2.2.2.1 (hvw x hx)
  refine sv_area_zero p hM ?_ (hi.congr_fun (fun x hx => (heq x hx).symm) measurableSet_ball) ?_
  · intro y _ hy
    have h : y ∉ tsupport w := mt (@ht y) hy
    simp [R, image_eq_zero_of_notMem_tsupport h, gradient, fderiv_of_notMem_tsupport ℝ h]
  · exact (setIntegral_congr_fun measurableSet_ball heq).trans hz

/-- The classical operator represents the weak pairing for C² tests. -/
theorem sv_surface_pairing
    (hM : MeasurableSet M) (hreg : ∀ y ∈ M, ContDiffAt ℝ 3 (Function.uncurry F) (y,N y))
    (hh : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hdata : ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hu : ContDiff ℝ 2 u)
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O) (hN : ContinuousOn N M) (hμ : μ M < ⊤)
    {k : Set E3} (hk : IsCompact k) (hkm : k ⊆ M)
    (hku : ∀ y ∈ M, u y ≠ 0 → y ∈ k)
    : IntegrableOn (fun y => u y * J₀ y) M μ ∧
      (∫ y in M, Q₀ y ∂μ) = -(∫ y in M, u y * J₀ y ∂μ) := by
  have hz (y) (hy : y ∈ M) (h : y ∉ k) : ∀ᶠ z in 𝓝[M] y, u z = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds h)] with z hz hzk
    exact not_ne_iff.mp (mt (hku z hz) hzk)
  have hzero (y) (hy : y ∈ M) (h : y ∉ k) : Q₀ y = 0 := by
    simp [sv_jet_zero (N := N) (hz y hy h) hy, svQuadratic]
  have hc : ContinuousOn Q₀ M := (sv_quadratic_continuous hcov hreg hdata).comp
    (continuousOn_id.prodMk (sv_smooth_continuous hcov hN (hu.of_le (by decide)))) fun _ hy => ⟨hy,mem_univ _⟩
  have hj := sv_integrable hM hμ hc hk hkm
    (fun y hy h => Classical.byContradiction fun hn => h (hzero y hy hn))
  have hs (y) (hy : y ∈ M) (h : y ∉ k) : Q₀ y + u y * J₀ y = 0 ∧ C₁ y = 0 := by
    have hu' : u y = 0 := (show u =ᶠ[𝓝[M] y] fun _ => 0 from hz y hy h).self_of_nhdsWithin hy
    rw [hzero y hy h, hu', zero_mul, zero_add]
    exact ⟨rfl, by simp [svPairBoundary, hu']⟩
  obtain ⟨hi,h⟩ := sv_glue («D» := fun y => Q₀ y + u y * J₀ y) (C := C₁)
    hM hcov hk hkm hs (sv_pair_local hM hreg hh hdata hu)
  have hi' : IntegrableOn (fun y => u y * J₀ y) M μ := by
    have ht := hi.sub hj
    refine ht.congr_fun ?_ hM
    intro y _
    simp only [Pi.sub_apply, add_sub_cancel_left]
  rw [integral_add hj hi'] at h
  exact ⟨hi', eq_neg_of_add_eq_zero_left h⟩

end RemovableSingularityLean.LocalGeometry
