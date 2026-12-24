/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRaise
public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Logarithmic derivative at partial entry

§6. Hold the preceding atoms and the admitted
fraction fixed when differentiating. Raising the resulting covector
recovers the vector mean in the edge operator.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real OrderedLine Finset
open scoped Topology

local notation "Form" => E3 →L[ℝ] ℝ

@[expose] noncomputable def bandFractionMean (s : Finset ℝ) (m : ℝ → ℝ)
    (V : ℝ → Form) (y : ℝ) (u : Bias) (q : ℝ) : Form :=
  (entryMass s m 0 y u q)⁻¹ • ((∑ b ∈ preceding s 0 y u, m b • V b) + q • V y)

theorem band_fraction_mass {s : Finset ℝ} {M : ℝ → E3 → ℝ} {V : ℝ → Form}
    {x : E3} {y r : ℝ} (hm : ∀ᶠ z in 𝓝 x, ∀ b ∈ s, 0 < M b z)
    (hv : ∀ b ∈ s, HasFDerivAt (fun z => log (M b z)) (V b) x)
    (h0 : 0 ∈ s) (hy : y ∈ s) (hne : y ≠ 0) (u : Bias) (hr : 0 ≤ r) :
    let m := fun b => M b x
    HasFDerivAt (fun z => log (entryMass s (fun b => M b z) 0 y u (r * M y z)))
      (bandFractionMean s m V y u (r * m y)) x := by
  intro m
  have hm' : ∀ b ∈ s, 0 < m b := hm.self_of_nhds
  have hd (b : ℝ) (hb : b ∈ s) : HasFDerivAt (M b) (m b • V b) x := by
    have hh := (hv b hb).exp
    rw [exp_log (hm' b hb)] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [hm] with z hz
    exact (exp_log (hz b hb)).symm
  have hp := HasFDerivAt.fun_sum (fun b (hb : b ∈ preceding s 0 y u) =>
    hd b (mem_filter.mp hb).1)
  have he := (hd y hy).const_mul r
  rw [← mul_smul] at he
  exact (hp.fun_add he).log (entryMass_pos hm' h0 hne u (mul_nonneg hr (hm' y hy).le)).ne'

theorem band_fraction_center {s : Finset ℝ} {m : ℝ → ℝ} {y q : ℝ}
    (hm : ∀ b ∈ s, 0 < m b) (h0 : 0 ∈ s) (hne : y ≠ 0) (u : Bias) (hq : 0 ≤ q)
    (V : ℝ → Form) (R : Form) :
    bandFractionMean s m (fun b => V b - R) y u q = bandFractionMean s m V y u q - R := by
  unfold bandFractionMean
  simp only [smul_sub, sum_sub_distrib]
  rw [sub_add_sub_comm, ← sum_smul, ← add_smul, smul_sub]
  exact congrArg (_ - ·) (inv_smul_smul₀ (entryMass_pos hm h0 hne u hq).ne' R)

theorem band_fraction_raise (s : Finset ℝ) (m : ℝ → ℝ) (V : ℝ → Form)
    (y : ℝ) (u : Bias) (q : ℝ) (x : E3) :
    bandRaise x (bandFractionMean s m V y u q) =
      entryMean s m (fun b => bandRaise x (V b)) 0 y u q := by
  simp only [bandFractionMean, entryMean, map_smul, map_add, map_sum]

end RemovableSingularityLean.Weights
