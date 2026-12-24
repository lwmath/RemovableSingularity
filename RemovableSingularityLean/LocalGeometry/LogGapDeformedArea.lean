/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGraphArea
public import RemovableSingularityLean.LocalGeometry.LogGapSplit
public import RemovableSingularityLean.LocalGeometry.LogGapMotion
public import RemovableSingularityLean.LocalGeometry.LogGapTubeDomain

/-!
# Geometric energy of a deformed normal graph

§2. Inside an injective normal coordinate neighborhood,
a single time interval suffices for the compact moving patch. The part
outside the patch has one fixed energy, independent of the time and of
all density and energy witnesses for the deformed sheet.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {h ψ : Plane → ℝ} {k U : Set Plane}
  {P : Set (Plane × ℝ)} {S V : Set Space}
  {G : Space × Space → ℝ} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {A : Plane → Shape}

/-- The actual density of the deformed set gives precisely the energy
identity used by `gapEulerIntegrand_of_patch`, for the induced base measure.
The original sheet need not have finite total energy. -/
theorem gap_deformed_area {a : ℝ}
    (ha : has_energy (fun y v => G (y, v)) S V a)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hk : IsCompact k) (hku : k ⊆ U) (hu : IsOpen U) (hV : IsOpen V)
    (hks : (fun x => X x + h x • n x) '' k ⊆ S ∩ V)
    (hbase : (fun x => X x + h x • n x) '' U ⊆ S)
    (hpatch : S ∩ V ⊆ (fun x => X x + h x • n x) '' U)
    (hP : IsOpen P) (hF : InjOn (fun p : Plane × ℝ => X p.1 + p.2 • n p.1) P)
    (hp : ∀ x ∈ U, (x, h x) ∈ P)
    (hreg : ∀ p ∈ P, Function.Injective
      (fderiv ℝ (fun y : Plane × ℝ => X y.1 + y.2 • n y.1) p))
    (hX : ContDiffOn ℝ 1 X U) (hn : ContDiffOn ℝ 1 n U)
    (hh : ContDiffOn ℝ 1 h U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hsupp : ∀ x ∈ U \ k, ψ x = 0)
    (hunit : ∀ x ∈ k, ‖n x‖ = 1) (hi : ∀ x ∈ k, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ k, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ k, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x) :
    let R := fun x => gapRaise (e x).symm
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b : ℝ, has_energy (fun y v => G (y, v))
      ((S \ (fun x => X x + h x • n x) '' k) ∪
        (fun x => X x + (h x + t * ψ x) • n x) '' k) V b →
      b = C + ∫ x in k, gapFrameDensity G X n i A x
        (gapTestJet R h x + t • gapTestJet R ψ x) ∂gapParamArea X := by
  intro R
  let f := fun x => X x + h x • n x
  have hc : ContinuousOn f U := hX.continuousOn.add (hh.continuousOn.smul hn.continuousOn)
  obtain ⟨C, hC⟩ := gap_energy_split hG ha (hk.image_of_continuousOn (hc.mono hku)) hks
  refine ⟨C, ?_⟩
  have hmove := gap_graph_motion hk hku hu hV hks hbase hpatch hP hF hp
    hX.continuousOn hn.continuousOn hh.continuousOn hψ.continuousOn hsupp
  filter_upwards [hmove] with t ht
  let z := fun x => h x + t * ψ x
  let g := fun x => X x + z x • n x
  have hzt : ContDiffOn ℝ 1 z U := hh.add (contDiffOn_const.mul hψ)
  have hz (x : Plane) (hx : x ∈ k) := hzt.contDiffAt (hu.mem_nhds (hku hx))
  have hg : ContinuousOn g U := hX.continuousOn.add (hzt.continuousOn.smul hn.continuousOn)
  obtain ⟨htP, htinj, hsub, hdis, hmem⟩ := ht
  have hdx (x : Plane) (hx : x ∈ k) := hX.contDiffAt (hu.mem_nhds (hku hx))
  have hdn' (x : Plane) (hx : x ∈ k) := hn.contDiffAt (hu.mem_nhds (hku hx))
  have hgi (x : Plane) (hx : x ∈ k) : Function.Injective (fderiv ℝ g x) :=
    gap_graph_regular (hdx x hx) (hdn' x hx) (hz x hx) (hreg _ (htP x hx))
  intro b hb
  obtain ⟨d, hint, hd, he⟩ := hC _ (hk.image_of_continuousOn (hg.mono hku)) hsub hdis b hb
  have hgraph := integral_gap_normal_graph hk hG hdx hdn' hunit hi hdX hdn hz htinj hgi hmem hint hd
  rw [he, hgraph.2]
  refine congrArg (C + ·) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  have hd₁ := (hh.contDiffAt (hu.mem_nhds (hku hx))).differentiableAt one_ne_zero
  have hd₂ := (hψ.contDiffAt (hu.mem_nhds (hku hx))).differentiableAt one_ne_zero
  have hj : gapTestJet R z x = gapTestJet R h x + t • gapTestJet R ψ x := by
    change gapTestJet R (h + t • ψ) x = _
    simp only [gapTestJet, fderiv_add hd₁ (hd₂.const_smul t), fderiv_const_smul hd₂ t,
      map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    rfl
  exact congrArg (gapFrameDensity G X n i A x) hj

end RemovableSingularityLean.LocalGeometry
