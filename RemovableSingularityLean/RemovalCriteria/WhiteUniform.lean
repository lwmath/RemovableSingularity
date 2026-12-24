/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLiftVelocity

/-!
# Uniform continuation neighborhoods for the projection

§2 and §3. Work on one normalized surface. Once the endpoint
of a partial lift stays in a compact part of the small-tilt region,
its local right inverse is available on a disk of uniform size.
This intermediate radius may depend on the surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S K : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3} {c : ℝ}
local notation "Q" => i.toContinuousLinearMap.adjoint

/-- An open condition relative to the surface. The normal is chosen
locally, with its sign fixed by the tilt bound. -/
@[expose] def whiteLiftRegion (S : Set E3) (n : E3) (c : ℝ) : Set E3 :=
  {x | x ∈ S ∧ ‖x‖ < c ∧ ∃ f : E3 → ℝ, defines_surface_at 2 f S x ∧
    ‖n - gapLocalNormal f x‖ < 1 / 2}

/-- A single projected radius for an arbitrary compact family of starting
points. No global section over the full projection is required. -/
theorem white_uniform_sections (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hk : IsCompact K) (hsub : K ⊆ whiteLiftRegion S n c) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∃ φ : Plane → E3, φ (Q x) = x ∧
      ∀ b ∈ ball (Q x) r, ContDiffAt ℝ 2 φ b ∧ φ b ∈ whiteLiftRegion S n c ∧ Q (φ b) = b := by
  let P := fun (r : ℝ) (x : E3) => x ∈ S → ∃ φ : Plane → E3, φ (Q x) = x ∧
    ∀ b ∈ ball (Q x) r, ContDiffAt ℝ 2 φ b ∧ φ b ∈ whiteLiftRegion S n c ∧ Q (φ b) = b
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, P r x := by
    apply hk.eventually_forall_of_forall_eventually (P := P)
    intro x hx
    obtain ⟨hS, hinside, f, hf, htilt⟩ := hsub hx
    have hg := gap_local_normal_eventually hf
    have hd := hg.self_of_nhds.1.continuousAt
    obtain ⟨φ, hφ, hleft, hright⟩ :=
      white_local_lift hn hi hS hf hd htilt (hg.mono fun _ hy v => (hy.2.2.2 v).mp)
    have hlim : Tendsto φ (𝓝 (Q x)) (𝓝 x) := by
      simpa only [hφ] using hright.self_of_nhds.1.continuousAt.tendsto
    have ht : ∀ᶠ y in 𝓝 x, ‖n - gapLocalNormal f y‖ < 1 / 2 :=
      (continuousAt_const.sub hd).norm.eventually (gt_mem_nhds htilt)
    have hc : ∀ᶠ y in 𝓝 x, ‖y‖ < c :=
      continuousAt_id.norm.eventually (gt_mem_nhds hinside)
    obtain ⟨d, hd', hball⟩ := Metric.mem_nhds_iff.mp
      (hright.and (hlim.eventually (hg.and (ht.and hc))))
    have hnear : ∀ᶠ z : ℝ × E3 in 𝓝 (0, x), z.1 + dist (Q z.2) (Q x) < d :=
      (continuous_fst.add (((Q).continuous.comp continuous_snd).dist
        continuous_const)).continuousAt.eventually (gt_mem_nhds (by simpa using hd'))
    filter_upwards [hnear, (continuousAt_snd (p := ((0 : ℝ), x))).eventually hleft] with z hz hz' h
    refine ⟨φ, hz' h, ?_⟩
    intro b hb
    have hb' : b ∈ ball (Q x) d := mem_ball.mpr
      ((dist_triangle b (Q z.2) (Q x)).trans_lt
        ((add_lt_add_left (mem_ball.mp hb) _).trans hz))
    obtain ⟨⟨h₁, h₂, h₃, _⟩, h₄, h₅, h₆⟩ := hball hb'
    exact ⟨h₁, ⟨h₂, h₆, f, h₄.2.2.1, h₅⟩, h₃⟩
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r, hr, fun x hx => hp x hx (hsub hx).1⟩

end RemovableSingularityLean.RemovalCriteria
