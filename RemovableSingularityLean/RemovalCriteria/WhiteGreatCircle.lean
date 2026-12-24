/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAdvance
public import RemovableSingularityLean.RemovalCriteria.WhiteReach
public import RemovableSingularityLean.RemovalCriteria.WhiteSmallBand
public import RemovableSingularityLean.RemovalCriteria.WhiteTiltLimit
public import RemovableSingularityLean.RemovalCriteria.WhiteTwoPlanes
public import RemovableSingularityLean.RemovalCriteria.WhiteChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A common approximating plane for the entire spherical section

§3. A limiting normal determines a great circle of accessible
directions in the band. Two different limiting planes would supply
samples near a common direction. Minimizing the unsquared distance
with tilt penalties gives a common approximate normal, which rules
out the transverse intersection. The argument works simultaneously
for all components and does not choose an orientation.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3} {hs : embedded_surface S} {r : ℕ → ℝ} {n p : E3}

private theorem reach_step (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0)) (hn : ‖n‖ = 1)
    {u w : E3} (hw : ‖w‖ = 1) (ho : ⟪w, n⟫ = 0)
    (huw : ‖u - w‖ < 1 / 8) (hu : whiteReach hs r n u) : whiteReach hs r n w := by
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  let C := 2 * (η ^ 2)⁻¹
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [hu (min (1 / 8) (η / 4)) (by positivity),
    white_small_band hs hp hdec hr hr0 (min η (η / C)) (by positivity)] with j hj hK
  obtain ⟨x, hx, hrx, hd, ht⟩ := hj
  have hd' : ‖(r j)⁻¹ • x - w‖ < 1 / 4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ u _).trans_lt ?_
    linarith only [(lt_min_iff.mp hd).1, huw]
  have hb (z) (hz : z ∈ {z ∈ S | ‖z‖ ∈ Icc (r j / 2) (2 * r j)}) :
      C * (r j * gapBaseCurvature S z) ≤ η ∧
        ‖(r j)⁻¹ • z - surfaceProjection hs z ((r j)⁻¹ • z)‖ ≤ η := by
    obtain ⟨ha, he⟩ := hK.2 z hz
    rw [mul_comm C]
    exact ⟨(le_div_iff₀ hc).mp (le_min_iff.mp ha).2, (le_min_iff.mp he).1⟩
  obtain ⟨z, hz, hz', hzt⟩ := white_advance hs hn hw ho hη (hr j) hK.1 hb
    (x := x) ⟨hx, hrx⟩ hd' (lt_min_iff.mp ht).2
  exact ⟨z, hz.1, hz.2, hz'.trans (by unfold η; linarith), hzt.trans (by unfold η; linarith)⟩

private theorem reach_limit (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    {x : ℕ → E3} (hx : ∀ j, x j ∈ S) (hx' : ∀ j, ‖x j‖ = r j)
    (hxlim : Tendsto (fun j => (r j)⁻¹ • x j) atTop (𝓝 p)) (hp' : ‖p‖ = 1) (hn : ‖n‖ = 1)
    (hpn : Tendsto (fun j => surfaceProjection hs (x j) n) atTop (𝓝 0)) :
    ∀ w : E3, ‖w‖ = 1 → ⟪w, n⟫ = 0 → whiteReach hs r n w := by
  have ho := white_limit_orthogonal hs hp hdec hr hr0 hx hx' hxlim hn hpn
  apply white_reach_circle hs hn hp' ho r _ (fun u w _ _ hw hw' =>
    reach_step hs hp hdec hr hr0 hn hw hw')
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hxlim ε hε, Metric.tendsto_nhds.mp hpn ε hε]
    with j hj hj'
  rw [dist_eq_norm] at hj
  rw [dist_zero_right] at hj'
  exact ⟨x j, hx j, by rw [hx']; exact ⟨by linarith [hr j], by linarith [hr j]⟩, hj, hj'⟩

/-- At each sufficiently small positive radius one unoriented plane
approximates every tangent plane, including those on other components.
The plane may vary with the radius. -/
theorem white_uniform_tilt (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ n : E3, ‖n‖ = 1 ∧
      ∀ x ∈ S ∩ sphere (0 : E3) r, ‖surfaceProjection hs x n‖ ≤ ε := by
  apply white_uniform_tilt_of_limits hs _ ε hε
  intro r x y p q n m hr hr0 hx hy hx' hy' hxp hyq hp' hq hn hm hxn hym
  obtain ⟨w, hw, hwn, hwm⟩ := white_common_perpendicular n m
  have ha := reach_limit hs hp hdec hr hr0 hx hx' hxp hp' hn hxn w hw hwn
  have hb := reach_limit hs hp hdec hr hr0 hy hy' hyq hq hm hym w hw hwm
  apply white_two_planes hs hn hm
  intro b hb0 hb1
  obtain ⟨j, ⟨a, ha₀, ha₁, ha₂, ha₃⟩, ⟨d, hd₀, hd₁, hd₂, hd₃⟩, hc, hk⟩ :=
    ((ha (b ^ 2 / 10) (by positivity)).and ((hb (b ^ 2 / 10) (by positivity)).and
      (white_small_band hs hp hdec hr hr0 b hb0))).exists
  obtain ⟨z, hz, t, ht, h⟩ := white_penalized_chord hs (white_projection_continuousOn hs)
    (hr j) hb0 hb1 hw hn hm (x₀ := a) (y₀ := d) hc (fun z h => (hk z h).1)
    ⟨ha₀, ha₁⟩ ⟨hd₀, hd₁⟩ ha₂.le hd₂.le ha₃.le hd₃.le
  exact ⟨z, hz.1, t, ht.1, h⟩

end RemovableSingularityLean.RemovalCriteria
