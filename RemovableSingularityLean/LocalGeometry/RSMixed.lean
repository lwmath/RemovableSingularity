/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.RSLimit

/-!
# Leading coefficients of mixed derivatives at small scales

§2. Each position slot supplies a factor of the scale. Even
after dividing out all of these factors, the mixed derivatives
converge uniformly on compact sets of centers, evaluation points
and directions. This includes the purely vertical case.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "P" => E3 × E3
local notation "X" => E3 × P

variable {U : Set E3} {F : P → ℝ}

/-- The factor for each position derivative can be removed before
taking the limit. The limit then uses the full derivative of the
original integrand evaluated at the center. -/
theorem rs_mixed_limit (hU : IsOpen U)
    (hF : ∀ x ∈ U, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (x,z))
    {C : Set E3} (hC : IsCompact C) (hsub : C ⊆ U)
    {K : Set P} (hK : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0)
    {k : ℕ} (hk : k ≤ 3) (s : Finset (Fin k))
    {D : Set (Fin k → P)} (hD : IsCompact D)
    (hx : ∀ v ∈ D, ∀ i ∈ s, (v i).2 = 0)
    (hz : ∀ v ∈ D, ∀ i ∉ s, (v i).1 = 0) :
    TendstoUniformlyOn (fun t (r : X × (Fin k → P)) =>
      iteratedFDeriv ℝ k (chartScale F r.1.1 t) r.1.2 r.2 / t ^ s.card)
      (fun r => iteratedFDeriv ℝ k F (r.1.1,r.1.2.2) r.2)
      (𝓝[>] 0) ((C ×ˢ K) ×ˢ D) := by
  let H := fun (t : ℝ) (r : X × (Fin k → P)) =>
    iteratedFDeriv ℝ k F (r.1.1 + t • r.1.2.1,r.1.2.2) r.2
  have h : TendstoUniformlyOn H (H 0) (𝓝[>] 0) ((C ×ˢ K) ×ˢ D) := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      ((hC.prod hK).prod hD)).mp
    apply rs_local_limit
    intro r hr
    let B := fun u : ℝ × (X × (Fin k → P)) =>
      (u.2.1.1 + u.1 • u.2.1.2.1,u.2.1.2.2)
    have hB : Continuous B :=
      (continuous_snd.fst.fst.add (continuous_fst.smul continuous_snd.fst.snd.fst)).prodMk
        continuous_snd.fst.snd.snd
    have hc : ContDiffAt ℝ 3 F (B (0,r)) := by
      simpa only [B,zero_smul,add_zero] using hF _ (hsub hr.1.1) _ (hn _ hr.1.2)
    have hk' : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
    exact ((hc.continuousAt_iteratedFDeriv hk').comp (x := (0,r)) (f := B)
      hB.continuousAt).eval continuousAt_snd.snd
  have he : H 0 = fun r => iteratedFDeriv ℝ k F (r.1.1,r.1.2.2) r.2 := by
    funext r
    simp only [H,zero_smul,add_zero]
  rw [he] at h
  apply h.congr
  filter_upwards [self_mem_nhdsWithin,rs_eventually_c3 hU hF hC hsub hK hn] with t ht ht'
  intro r hr
  have hreg := hF _ (ht' _ hr.1.1 _ hr.1.2).1 _ (hn _ hr.1.2)
  dsimp only
  rw [iteratedFDeriv_chartScale_mixed hreg hk r.2 s (hx _ hr.2) (hz _ hr.2),
    mul_div_cancel_left₀ _ (pow_pos (show 0 < t from ht) s.card).ne']

end RemovableSingularityLean.LocalGeometry
