/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAngle
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# Uniform tilt on small spheres from agreement of limiting planes

§3. A failure of uniform approximation gives two points on each
of a sequence of spheres. Extract one subsequence for both rescaled
points and both unit normals. Agreement of the two limiting normal
lines then contradicts the separation of the tangent planes.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric FiniteGenus

variable {S : Set E3}

private theorem tilt_unit_normal (hs : embedded_surface S) {x : E3} (hx : x ∈ S) :
    ∃ n : E3, ‖n‖ = 1 ∧ surfaceProjection hs x n = 0 := by
  obtain ⟨ν, _, hν⟩ := local_projection_normal hs hx
  obtain ⟨hu, hP, _⟩ := hν.self_of_nhds hx
  refine ⟨ν x, hu, ?_⟩
  rw [hP, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self]

private theorem tilt_bad_pair (hs : embedded_surface S) {r ε : ℝ}
    (hbad : ¬∃ n : E3, ‖n‖ = 1 ∧
      ∀ x ∈ S ∩ sphere (0 : E3) r, ‖surfaceProjection hs x n‖ ≤ ε) :
    ∃ x y u v : E3, x ∈ S ∩ sphere (0 : E3) r ∧ y ∈ S ∩ sphere (0 : E3) r ∧
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ surfaceProjection hs x u = 0 ∧
      surfaceProjection hs y v = 0 ∧ ε < ‖surfaceProjection hs y u‖ := by
  push Not at hbad
  obtain ⟨e, he⟩ := (show (sphere (0 : E3) 1).Nonempty from
    NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨x, hx, _⟩ := hbad e (mem_sphere_zero_iff_norm.mp he)
  obtain ⟨u, hu, hxu⟩ := tilt_unit_normal hs hx.1
  obtain ⟨y, hy, hsep⟩ := hbad u hu
  obtain ⟨v, hv, hyv⟩ := tilt_unit_normal hs hy.1
  exact ⟨x, y, u, v, hx, hy, hu, hv, hxu, hyv, hsep⟩

private theorem tilt_projection_tendsto_zero (hs : embedded_surface S)
    {x u v : ℕ → E3} {n : E3} (hx : ∀ j, x j ∈ S)
    (hz : ∀ j, surfaceProjection hs (x j) (u j) = 0)
    (hu : Tendsto u atTop (𝓝 n)) (hv : Tendsto v atTop (𝓝 n)) :
    Tendsto (fun j => surfaceProjection hs (x j) (v j)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun j => ‖v j - u j‖)
  · intro j
    obtain ⟨f, hf⟩ := hs (x j) (hx j)
    calc
      _ = ‖surfaceProjection hs (x j) (v j - u j)‖ := by rw [map_sub, hz, sub_zero]
      _ ≤ _ := by
        rw [surfaceProjection_of_equation hs (hx j) hf]
        exact Submodule.norm_starProjection_apply_le _ _
  · simpa only [sub_self, norm_zero] using (hv.sub hu).norm

/-- If every pair of limiting planes at the same scales agrees, then a
single unit vector at each small radius approximates a normal at every
point of that sphere on the surface. No orientation is required. -/
theorem white_uniform_tilt_of_limits (hs : embedded_surface S)
    (hlim : ∀ (r : ℕ → ℝ) (x y : ℕ → E3) (p q n m : E3),
      (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
      (∀ j, x j ∈ S) → (∀ j, y j ∈ S) →
      (∀ j, ‖x j‖ = r j) → (∀ j, ‖y j‖ = r j) →
      Tendsto (fun j => (r j)⁻¹ • x j) atTop (𝓝 p) →
      Tendsto (fun j => (r j)⁻¹ • y j) atTop (𝓝 q) →
      ‖p‖ = 1 → ‖q‖ = 1 → ‖n‖ = 1 → ‖m‖ = 1 →
      Tendsto (fun j => surfaceProjection hs (x j) n) atTop (𝓝 0) →
      Tendsto (fun j => surfaceProjection hs (y j) m) atTop (𝓝 0) →
      m = n ∨ m = -n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ n : E3, ‖n‖ = 1 ∧
      ∀ x ∈ S ∩ sphere (0 : E3) r, ‖surfaceProjection hs x n‖ ≤ ε := by
  by_contra h
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hbad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually hp)
  choose x y u v hx hy hu hv hxu hyv hsep using fun j => tilt_bad_pair hs (hbad j).1
  have hrpos (j) : 0 < r j := (hbad j).2
  have hscale (j) {z : E3} (hz : z ∈ sphere (0 : E3) (r j)) :
      (r j)⁻¹ • z ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (hrpos j), mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ (hrpos j).ne']
  let z := fun j => (((r j)⁻¹ • x j, (r j)⁻¹ • y j), u j, v j)
  have hc := isCompact_sphere (0 : E3) 1
  obtain ⟨⟨⟨p, q⟩, n, m⟩, ⟨⟨hp', hq⟩, hn, hm⟩, φ, hφ, ht⟩ :=
    ((hc.prod hc).prod (hc.prod hc)).tendsto_subseq (x := z) fun j =>
      ⟨⟨hscale j (hx j).2, hscale j (hy j).2⟩, mem_sphere_zero_iff_norm.mpr (hu j),
        mem_sphere_zero_iff_norm.mpr (hv j)⟩
  have hun : Tendsto (u ∘ φ) atTop (𝓝 n) := ht.snd_nhds.fst_nhds
  have hvm : Tendsto (v ∘ φ) atTop (𝓝 m) := ht.snd_nhds.snd_nhds
  have hxs (j) : (x ∘ φ) j ∈ S := (hx (φ j)).1
  have hys (j) : (y ∘ φ) j ∈ S := (hy (φ j)).1
  have he := hlim (r ∘ φ) (x ∘ φ) (y ∘ φ) p q n m (fun j => hrpos (φ j))
    ((hr.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop) hxs hys
    (fun j => mem_sphere_zero_iff_norm.mp (hx (φ j)).2)
    (fun j => mem_sphere_zero_iff_norm.mp (hy (φ j)).2)
    ht.fst_nhds.fst_nhds ht.fst_nhds.snd_nhds
    (mem_sphere_zero_iff_norm.mp hp') (mem_sphere_zero_iff_norm.mp hq)
    (mem_sphere_zero_iff_norm.mp hn) (mem_sphere_zero_iff_norm.mp hm)
    (tilt_projection_tendsto_zero hs hxs (fun j => hxu (φ j)) hun tendsto_const_nhds)
    (tilt_projection_tendsto_zero hs hys (fun j => hyv (φ j)) hvm tendsto_const_nhds)
  have hz : Tendsto (fun j => surfaceProjection hs (y (φ j)) (u (φ j))) atTop (𝓝 0) := by
    rcases he with he | he
    · rw [he] at hvm
      exact tilt_projection_tendsto_zero hs hys (fun j => hyv (φ j)) hvm hun
    · rw [he] at hvm
      have ht' := tilt_projection_tendsto_zero hs hys (fun j => hyv (φ j)) hvm hun.neg
      simpa only [Function.comp_apply, map_neg, neg_neg, neg_zero] using ht'.neg
  exact hε.not_ge (ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mp hz)
    (Eventually.of_forall fun j => (hsep (φ j)).le))

end RemovableSingularityLean.RemovalCriteria
