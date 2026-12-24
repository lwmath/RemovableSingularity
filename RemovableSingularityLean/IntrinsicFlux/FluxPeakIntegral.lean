/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPeakProjection
public import RemovableSingularityLean.IntrinsicFlux.FluxPeakChart
public import RemovableSingularityLean.IntrinsicFlux.FluxPeakArea
public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral cost of curvature at the center

§5. The tangent graph on a controlled intrinsic ball
projects a high-curvature piece onto the disk from the interior
estimate. No compactness or multiplicity estimate for other sheets
is used in the projection.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => intrinsicEDist

local notation "U" => ball (0 : E3) 1
open MeasureTheory
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_peak_integral {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S K : Set E3} {p : E3} {t : ℝ},
    embedded_surface S → FluxPatchStationary F S → p ∈ S → ‖p‖ < 1 / 4 →
    0 < t → t ≤ 1 / 8 → IsCompact K → K ⊆ S →
    (∀ y ∈ S, D S p y < E t → y ∈ K ∧ t * gapBaseCurvature S y ≤ 1) →
    2 ≤ gapBaseCurvature S p →
    E (B * (t * gapBaseCurvature S p)^2) ≤
      ∫⁻ y in {y ∈ S | D S p y < E t}, E (gapBaseCurvature S y ^ 2) ∂μ := by
  obtain ⟨a,ha,hpeak⟩ := flux_peak_projection hl hb hh hf hell
  let R := tangentFraction 1
  have hR : 0 < R := tangentFraction_pos zero_le_one
  have hR' : R ≤ 1 := by norm_num [R,tangentFraction]
  let m := (surfaceMeasure Plane).real (ball 0 1)
  have hm : 0 < m := white_disk_area_pos zero_lt_one
  refine ⟨(a*R)^2 * m,by positivity,?_⟩
  intro S K p t hs hstat hp hp' ht ht' hK hKS hw hq
  obtain ⟨c,τ,hτ,hst⟩ := hstat
  obtain ⟨i,u,hu⟩ := exists_uniform_tangent_disk hs hp hK hKS ht
    (ht'.trans (by norm_num)) zero_le_one (fun y hy hy' => (hw y hy hy').1)
    (fun y hy hy' => (hw y hy hy').2)
  obtain ⟨v,hn,hi,hv,hd,hX⟩ := flux_peak_chart ht hu
  let n := gapBaseNormal S p p
  let X := fun y => p + t • (i y + v y • n)
  have hpos (y) (hy : y ∈ ball (0:Plane) R) : ‖X y‖ ≤ 1/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg ht.le]
    linarith only [hp',ht',mul_le_of_le_one_right ht.le (hX y hy).2.2.2.1]
  obtain ⟨Q,x,b,r,hQ,hb',hr,hsize,hsub⟩ := hpeak (q := p) (i := i) (u := v)
    hτ hs hst hR hR' ht (ht'.trans_lt (by norm_num)) hn hi hv hd
    (fun y hy => (hX y hy).1) (fun y hy => (hX y hy).2.1)
    (fun y hy => (hX y hy).2.2.1) (fun y hy => (hX y hy).2.2.2.1) hpos
    (fun y hy => ⟨(hX y hy).2.2.2.2.1,(hX y hy).2.2.2.2.2.1⟩) hq
  have hcost := flux_peak_area (W := X '' ball 0 R) hs
    (image_subset_iff.mpr (fun y hy => (hX y hy).2.2.2.2.1)) hb' hr hQ hsub
  refine le_trans ?_ (hcost.trans (lintegral_mono_set ?_))
  · apply ENNReal.ofReal_le_ofReal
    change (a*R)^2 * m * (t * gapBaseCurvature S p)^2 ≤ (b*r)^2 * m
    rw [mul_right_comm,← mul_pow]
    have hq' : 0 < gapBaseCurvature S p := zero_lt_two.trans_le hq
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsize 2) hm.le
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨(hX y hy).2.2.2.2.1,(hX y hy).2.2.2.2.2.2⟩

end RemovableSingularityLean.IntrinsicFlux
