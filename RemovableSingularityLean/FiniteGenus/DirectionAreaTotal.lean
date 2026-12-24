/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaWindow
public import RemovableSingularityLean.FiniteGenus.DirectionAreaSource
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum

/-!
# Total squared curvature from a spherical saddle count

§3. The directions are obtained by inverting the disk normal.
Use the local Jacobian inequality where curvature is large, and finite
surface area on the complementary set. The only counting input is the
almost everywhere bound on the number of physical critical points.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "Σ₁" => (sphere (0 : E3) 1)

variable {S : Set E3} {G : E3 → E3 → ℝ} {k : E3 → ℝ} {U : E3 × E3 → ℝ}
    {ρ R r m M : ℝ}

local notation "W₀" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "Z" => (fun e : E3 => surface_critical S 0 R (fun y => U (y, e)))
local notation "B" => (fun e : E3 => rim_critical S 0 R (fun y => U (y, e)))
local notation "Nᵤ" => (sphereDiskNormal U)

/-- The squared norm is read in any orthonormal frame of a chosen
normal graph at each point. The charts need not form a continuous
family and no globally consistent normal is required. -/
@[expose] def squared_curvature_on (S T : Set E3) (k : E3 → ℝ) : Prop :=
  ∀ x ∈ T, ∃ (n : E3) (φ ν : Plane → E3), normal_chart S x n φ ∧
    ν 0 = n ∧ ContDiffAt ℝ 1 ν 0 ∧ (∀ᶠ a in 𝓝 0, ‖ν a‖ = 1) ∧
    (∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0) ∧
    ∀ b : Frame, k x = ∑ i, ∑ j, normalMatrix φ ν b i j ^ 2

private theorem mixed_position_continuous {x n : E3}
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, n)) :
    ContinuousAt (fun p : E3 × E3 => fderiv ℝ (fun y => gradient (G y) p.2) p.1) (x, n) := by
  have ha : ContDiffAt ℝ 2 (Function.uncurry (fun p : (E3 × E3) × E3 => G p.2))
      (((x, n), x), n) :=
    hg.comp (f := fun p : ((E3 × E3) × E3) × E3 => (p.1.2, p.2)) (((x, n), x), n)
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ 1 (fun p : (E3 × E3) × E3 => fderiv ℝ (G p.2) p.1.2)
      ((x, n), x) := ha.fderiv contDiffAt_fst.snd (by norm_num)
  have hgrad : ContDiffAt ℝ 1
      (Function.uncurry (fun p : E3 × E3 => fun y => gradient (G y) p.2)) ((x, n), x) :=
    (InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp _ hd
  exact (hgrad.fderiv contDiffAt_fst (m := 0) (by norm_num)).continuousAt

private theorem uniform_mixed_trace (hR1 : R < 1)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z)) :
    ∃ H, ∀ x ∈ closedBall (0 : E3) R, ∀ n : E3, ‖n‖ = 1 → |mixedNormalTrace G x n| ≤ H := by
  have hc : ContinuousOn (fun p : E3 × E3 => fderiv ℝ (fun y => gradient (G y) p.2) p.1)
      (closedBall 0 R ×ˢ Σ₁) := by
    rintro ⟨x, n⟩ ⟨hx, hn⟩
    have hn' := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hn).trans_ne one_ne_zero)
    exact (mixed_position_continuous (hg _ (closedBall_subset_ball hR1 hx) _ hn')).continuousWithinAt
  obtain ⟨L, hL⟩ := ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  exact ⟨3 * L, fun x hx n hn => abs_mixedNormalTrace_le
    (hL (x, n) ⟨hx, mem_sphere_zero_iff_norm.mpr hn⟩)⟩

private theorem integrate_high_curvature {W : Set E3}
    (hW : MeasurableSet W) (harea : μH[2] W < ∞) (hk : ContinuousOn k W)
    {a b : ℝ} (ha : 0 < a)
    (h : ∀ T : Set E3, MeasurableSet T → T ⊆ W → (∀ x ∈ T, b < a * ‖k x‖) →
      IntegrableOn k T μH[2]) :
    IntegrableOn k W μH[2] := by
  let T := {x ∈ W | b < a * ‖k x‖}
  have ht : T ⊆ W := fun _ hx => hx.1
  have hm : MeasurableSet T := by
    have hc : ContinuousOn (fun x => a * ‖k x‖) W := continuousOn_const.mul hk.norm
    obtain ⟨V, hV, he⟩ := continuousOn_iff'.mp hc (Ioi b) isOpen_Ioi
    have he' : T = V ∩ W := (inter_comm W _).trans he
    rw [he']
    exact hV.measurableSet.inter hW
  have hlow : IntegrableOn k (W \ T) μH[2] := by
    have hc : IntegrableOn (fun _ => b / a) (W \ T) μH[2] :=
      integrableOn_const (lt_of_le_of_lt (measure_mono sdiff_subset) harea).ne
    refine Integrable.mono' hc ((hk.mono sdiff_subset).aemeasurable (hW.diff hm)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hW.diff hm)] with x hx
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact le_of_not_gt fun h' => hx.2 ⟨hx.1, h'⟩
  have hh := h T hm ht (fun _ hx => hx.2)
  exact (sdiff_union_of_subset ht) ▸ hlow.union hh

/-- §3 on the whole punctured window. A family of disks defined
in the ambient ball, its uniform angular closeness, the physical saddle
count and the area bound suffice. Neither a chartwise area formula nor
a Jacobian comparison is an input. -/
theorem integrable_squared_curvature_on_window_of_local_disks {ρU : ℝ} (hρU : R < ρU)
    (hs : embedded_surface S) (hp : proper_in S (ball 0 ρ \ {0}))
    (hρ : R < ρ) (hR : 0 < R) (hR1 : R < 1) (hreg : regular_radius S 0 R)
    (harea : μH[2] W₀ < ∞) (hk : ContinuousOn k W₀) (hshape : squared_curvature_on S W₀ k)
    (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ x ∈ W₀, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hu : ∀ e, ‖e‖ = 1 → ∀ x ∈ W₀, DifferentiableAt ℝ U (x, e))
    (hgrad : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρU, gradient (fun y => U (y, e)) x ≠ 0)
    (hN : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρU, ContDiffAt ℝ 1 Nᵤ (x, e))
    (hr : r < 1)
    (herr : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρU, directionError (Nᵤ ∘ Prod.mk x) e ≤ r)
    (g₀ : ℕ)
    (hcount : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (Z e).Finite ∧ (Z e).ncard ≤ 6 * g₀ + 6 * (B e).ncard) :
    IntegrableOn k W₀ μH[2] := by
  have hw (x) (hx : x ∈ W₀) : x ∈ ball (0 : E3) ρU := closedBall_subset_ball hρU hx.2
  have hW : MeasurableSet W₀ := by
    have he : insert (0 : E3) W₀ \ {0} = W₀ := by
      ext x
      exact ⟨fun h => h.1.elim (fun h' => (h.2 h').elim) id,
        fun h => ⟨Or.inr h, (hp.1 h.1).2⟩⟩
    exact he ▸ (compact_filled_window hp hρ).measurableSet.diff (measurableSet_singleton _)
  have hlim : ContinuousOn (fderiv ℝ Nᵤ) (closedBall 0 R ×ˢ Σ₁) := by
    rintro ⟨x, e⟩ ⟨hx, he⟩
    exact ((hN _ (mem_sphere_zero_iff_norm.mp he) _ (closedBall_subset_ball hρU hx)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  obtain ⟨L, hL⟩ := ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hlim
  obtain ⟨H, hH⟩ := uniform_mixed_trace hR1 hg
  have hrim := (rim_count_on_sphere hs hp hρ hR hreg hu
    (fun e he x hx => hgrad e he x (hw x hx)) (fun e he x hx => hN e he x (hw x hx))
    (fun e he x hx => (herr e he x (hw x hx)).trans_lt hr)).2.2.2
  have hd (e) (he : ‖e‖ = 1) (x) (hx : x ∈ W₀) :
      DifferentiableAt ℝ (fun y => U (y, e)) x :=
    ((hu e he x hx).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const e x))).differentiableAt
  let c := m / (2 * M)
  have hc : 0 < c := div_pos hm (mul_pos two_pos hM)
  refine integrate_high_curvature hW harea hk
    (b := H ^ 2 / (2 * m ^ 2) + (1 / 2 + 1 / (2 * c)) * (4 * L ^ 2))
    (a := c / 4) (by positivity) ?_
  intro T hT ht hhigh
  obtain ⟨I, P, E, A, hatlas, hcover⟩ := finite_angular_patches
  refine integrable_of_local_angular_bound hT (hk.mono ht) hatlas
    (C := 2 * (L * 2) ^ 2 / (c / 4)) («Z» := Z) ?_ g₀ hrim hcount
  intro x hx
  obtain ⟨n, φ, ν, h, hν, hcν, huν, htν, hkx⟩ := hshape x (ht hx)
  have hx' := ht hx
  have hnear : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 Nᵤ (y, e) ∧
      ‖Nᵤ (y, e)‖ = 1 ∧ directionError (Nᵤ ∘ Prod.mk y) e ≤ r := by
    filter_upwards [isOpen_ball.mem_nhds (hw x hx')] with y hy e he
    exact ⟨hN e he y hy, norm_normalize (hgrad e he y hy), herr e he y hy⟩
  obtain ⟨i, t, ho, hl, hi, hcov, hprop⟩ := h.local_angular_control hs hx ht (hk.mono ht)
    (closedBall_subset_ball hR1 hx'.2) hν hcν huν htν hkx hm hM hb hh hg
    (hP x hx' n h.1) hstat (hH x hx'.2 n h.1) hd hr hnear
    (fun e he => hL (x, e) ⟨hx'.2, mem_sphere_zero_iff_norm.mpr he⟩) hatlas hcover (hhigh x hx)
  refine ⟨φ, angularDirection Nᵤ φ ν (P i), t, ho, hl, hi, hcov, fun a ha hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hprop a ha hx
  exact ⟨h1, h2, i, h3⟩

/-- Specialization when the disk family and properness use the same ambient ball. -/
theorem integrable_squared_curvature_on_window
    (hs : embedded_surface S) (hp : proper_in S (ball 0 ρ \ {0}))
    (hρ : R < ρ) (hR : 0 < R) (hR1 : R < 1) (hreg : regular_radius S 0 R)
    (harea : μH[2] W₀ < ∞) (hk : ContinuousOn k W₀) (hshape : squared_curvature_on S W₀ k)
    (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ x ∈ W₀, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hu : ∀ e, ‖e‖ = 1 → ∀ x ∈ W₀, DifferentiableAt ℝ U (x, e))
    (hgrad : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, gradient (fun y => U (y, e)) x ≠ 0)
    (hN : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, ContDiffAt ℝ 1 Nᵤ (x, e))
    (hr : r < 1)
    (herr : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, directionError (Nᵤ ∘ Prod.mk x) e ≤ r)
    (g₀ : ℕ)
    (hcount : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (Z e).Finite ∧ (Z e).ncard ≤ 6 * g₀ + 6 * (B e).ncard) :
    IntegrableOn k W₀ μH[2] := by
  exact integrable_squared_curvature_on_window_of_local_disks hρ hs hp hρ hR hR1 hreg harea
    hk hshape hm hM hb hh hg hP hstat hu hgrad hN hr herr g₀ hcount

end RemovableSingularityLean.FiniteGenus
