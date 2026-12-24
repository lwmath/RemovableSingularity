/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellApplication
import RemovableSingularityLean.Weights.BandMomentAnnulus
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The discontinuous test on a single selected annulus

§7. Use the original count in the weak equation.
The extended field agrees with it wherever the test contributes
to a pairing or to the jump. The three tensor products are the
same integrands as in the two signed flux estimates.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "U" => ball (0:E3) 1

theorem band_moment_selected_cell {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y z (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n,v⟫ = 0 →
      l * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (F y)) n v v) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {S I I₀ P : Set E3} {R H d k L C J : ℝ}
      {A : E3 → ℝ × ℝ → E3 × E3} {τ : E3 → ℝ → ℝ}
      {χ w W₀ d₀ a q u : E3 → ℝ} {Y₀ Y : E3 → E3} {φ : ℝ → ℝ} {η t θ : ℝ},
    R ∈ Ioc (0:ℝ) 1 → d ∈ Ioc (0:ℝ) r₀ → d ≤ 1/4096 → 0 < k → 0 < L →
    ContDiff ℝ ∞ φ → Monotone φ → (∀ z, z ≤ -1 → φ z = 0) →
    (∀ z, 0 ≤ z → φ z = 1) → 0 < η →
    let O := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let T := {y : E3 | R • y ∈ S} ∩ O
    let D := T ∩ {y : E3 | R • y ∈ I}
    let G := fun y : E3 => F ((0:E3) + R • y)
    let ν := fun y => gapBaseNormal T y y
    let Q := fun y => joP G (y,ν y)
    let s := fluxRadius T P d k
    let r := fluxAdjustedRadius G T P d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun y => ψ (r y) / ψ (s y)
    let f := fun y => χ y * √(w y * ψ (s y))
    let B := {y ∈ T | f y ≠ 0}
    let g := gapBaseGradient T (fun y => log (r y))
    let Z := fun y => ‖y‖⁻¹ • bandZ T w θ y
    let H₀ := fun y => (2*√(w y * ψ (s y))) • gapBaseGradient T χ y +
      (θ*f y) • (‖y‖⁻¹ • bandR T y)
    let X := fun y => b (s y) • g y
    let D₁ := fun y => b (s y) • fluxIntrinsicTensor G T y (g y)
    let X₀ := fun y => f y^2 * ⟪D₁ y,X y⟫
    let Yp := fun y => f y^2 * ⟪D₁ y,Z y⟫
    let Zp := fun y => f y^2 * ⟪fluxIntrinsicTensor G T y (Z y),Z y⟫
    let H₁ := fun y => if f y = 0 then 0 else Q y (H₀ y) (H₀ y)
    let d' := fun y => R^2 * d₀ (R • y)
    let r₁ := fun y => d' y - a y - q y - u y
    let A₁ := fun y => f y^2*a y
    let R₁ := fun y => f y^2*(C+|r₁ y|)
    let F₀ := fun y => svAreaFactor • fluxIntrinsicTensor G T y (Y₀ y)
    let F₁ := fun y => svAreaFactor • fluxIntrinsicTensor G T y (Y y)
    let Tr := fluxTraceSum (fluxContributing T P V d k) A τ
    IsOpen O → embedded_surface T → proper_in T O → stationary (N := E3) G T O →
    (∃ n : E3 → E3, ContinuousOn n T ∧ ∀ y ∈ T, euclideanUnitNormal T y (n y)) →
    FluxTurnSelection T V K H d k P A τ →
    (∀ y ∈ T ∩ V, 0 < r y ∧ s y / L ≤ r y ∧ r y ≤ s y * L) →
    I₀ ⊆ I → (∀ x ∈ I₀, 0 < W₀ x) → LocallyLipschitzOn T χ → LocallyLipschitzOn T w →
    (∀ y ∈ closure {z ∈ T | χ z ≠ 0}, y ∈ T ∧ R • y ∈ I₀) →
    (∀ x ∈ I₀, T.indicator χ (R⁻¹ • x) ≠ 0 → w (R⁻¹ • x) = W₀ x) →
    LocallyLipschitzOn T f → (∀ y ∈ T, f y ≠ 0 → closedBall y (30*d) ⊆ V) →
    (∀ᵐ y ∂(μ).restrict T, f y ≠ 0 → DifferentiableWithinAt ℝ (fun z => log (r z)) T y) →
    ContinuousOn Z B → IntegrableOn X₀ T μ → IntegrableOn Yp T μ →
    IntegrableOn Zp T μ → IntegrableOn H₁ T μ →
    MeasurableSet D → (∀ y ∈ D, D ∈ 𝓝[T] y) → ContinuousOn F₀ D →
    (∀ v : E3 → ℝ, (∃ L, LipschitzOnWith L v D) → HasCompactSupport (D.domRestrict v) →
      let h := fun y => v y * d' y
      let z := fun y => ⟪fluxIntrinsicTensor G T y (Y₀ y),gapBaseGradient T v y⟫
      IntegrableOn h D μ ∧ IntegrableOn z D μ ∧ (∫ y in D, h y ∂μ) = (∫ y in D, z y ∂μ) ∧
        ∀ᵐ y ∂(μ).restrict D, DifferentiableWithinAt ℝ v T y) →
    (∀ y ∈ T, (∀ v, 0 ≤ Q y v v ∧ Q y v v ≤ J*‖v‖^2) ∧ ∀ v z, Q y v z = Q y z v) →
    (∀ y ∈ D, Q y (Y₀ y) (Y₀ y) ≤ a y) →
    IntegrableOn A₁ T μ → (∀ y ∈ T, f y ≠ 0 → -C ≤ q y ∧ 0 ≤ u y) →
    IntegrableOn R₁ T μ → EqOn Y Y₀ (closure B) →
    (∀ y ∈ B, ⟪ν y,Y y⟫ = 0 ∧ Q y (Y y) (Y y) ≤ a y) →
    (∀ j : E3 → ℝ, Tr (fun y => f y^2 * ‖F₁ y‖ * j y) = Tr (fun y => f y^2 * ‖F₀ y‖ * j y)) →
    let X₁ := fun y => f y^2*Q y (X y) (X y)
    let Z₁ := fun y => f y^2*Q y (Z y) (Z y)
    let P₁ := fun y => f y^2*Q y (X y) (Z y)
    let U₁ := fun y => ρ y*(A₁ y + f y^2*(q y+u y+r₁ y))
    let W₁ := fun y => ρ y*(f y^2*Q y (Y y) (Z y - b (r y) • g y) + f y*Q y (Y y) (H₀ y))
    let V₁ := fun y => f y^2*Q y (Y y) (Z y - X y)
    let J₁ := Tr (fun y => f y^2 * ‖F₁ y‖ * bandMomentJump G T P d k ψ y)
    (∀ᵐ y ∂(μ).restrict T, f y ≠ 0 → ⟪ν y,Y y⟫ = 0 ∧ ⟪ν y,Z y⟫ = 0 ∧
      ⟪ν y,H₀ y⟫ = 0 ∧ Q y (Y y) (Y y) ≤ a y ∧ -C ≤ q y ∧ 0 ≤ u y) ∧
    (IntegrableOn A₁ T μ ∧ IntegrableOn X₁ T μ ∧ IntegrableOn Z₁ T μ ∧ IntegrableOn P₁ T μ ∧
      IntegrableOn U₁ T μ ∧ IntegrableOn W₁ T μ ∧ IntegrableOn V₁ T μ ∧
      IntegrableOn R₁ T μ ∧ IntegrableOn H₁ T μ) ∧
    (∫ y in T, X₁ y ∂μ) = (∫ y in T, X₀ y ∂μ) ∧
    (∫ y in T, Z₁ y ∂μ) = (∫ y in T, Zp y ∂μ) ∧
    (∫ y in T, P₁ y ∂μ) = (∫ y in T, Yp y ∂μ) ∧
    (J₁ < ⊤ → (∫ y in T, U₁ y ∂μ) ≤ (∫ y in T, W₁ y ∂μ) + J₁.toReal) := by
  obtain ⟨r₀,hr₀,hcell⟩ := band_moment_cell_application hl hb (fun y _ => hh y) hF hell
  refine ⟨r₀,hr₀,?_⟩
  intro S I I₀ P R H d k L C J A τ χ w W₀ d₀ a q u Y₀ Y φ η t θ hR hd hd' hk hL
    hφ hmon hlow hhigh hη O V K T D G ν Q s r ψ b ρ f B g Z H₀ X D₁ X₀ Yp Zp H₁ d' r₁
    A₁ R₁ F₀ F₁ Tr ho ht hp hstat hn hsel hbound hI hW hχ hw hcore hval hf hbuf hdiff
    hZ hiX hiY hiZ hiH hm hrel hc hweak hQ ha hiA hsign hiR heq hY htr X₁ Z₁ P₁ U₁ W₁ V₁ J₁
  have hscale : ‖(0:E3)‖ + |R| / 2 ≤ 1/2 := by
    rw [norm_zero,zero_add,abs_of_pos hR.1]
    linarith only [hR.2]
  obtain ⟨_,_,hK,_,_,hmarg,_⟩ := band_moment_annulus_margins hd'
  have htv : T ∩ V ⊆ K := fun y hy => hmarg y hy.2 (mem_closedBall_self hd.1.le)
  have hw' (y) (hy : y ∈ T) (hne : χ y ≠ 0) : 0 < w y := by
    have hu := (hcore y (subset_closure ⟨hy,hne⟩)).2
    have h := hval (R • y) hu
    rw [inv_smul_smul₀ hR.1.ne',indicator_of_mem hy] at h
    rw [h hne]
    exact hW _ hu
  have hsub : closure B ⊆ D := by
    have h : B ⊆ {y ∈ T | χ y ≠ 0} := fun y hy => ⟨hy.1,left_ne_zero_of_mul hy.2⟩
    exact fun y hy => ⟨(hcore y (closure_mono h hy)).1,hI (hcore y (closure_mono h hy)).2⟩
  have hz (y) (_ : y ∈ T) (hy : y ∉ D) : f =ᶠ[𝓝[T] y] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds (mt (fun h => hsub h) hy))] with z hz hz'
    exact Classical.byContradiction fun h => hz' (subset_closure ⟨hz,h⟩)
  let D₀ := fun y => -d' y
  have hdiv : ∀ᵐ y ∂(μ).restrict T, f y ≠ 0 → -D₀ y = a y + q y + u y + r₁ y := by
    filter_upwards with y _
    unfold D₀ r₁
    ring
  have happ := hcell (H := H) hd hk {0} (fun _ => 0) (fun _ => R)
    (fun _ => T) (fun _ => V) (fun _ => K) (fun _ => P) (fun _ => O) (fun _ => D)
    (fun _ => A) (fun _ => τ) (fun _ => χ) (fun _ => w) (fun _ => a) (fun _ => q)
    (fun _ => u) (fun _ => r₁) (fun _ => Y₀) (fun _ => D₀)
    (fun _ _ => hscale) (fun _ _ => ht) (fun _ _ => hp) (fun _ _ => ho) (fun _ _ => hstat)
    (fun _ _ => hK.trans inter_subset_right) (fun _ _ => htv) (fun _ _ => hsel) (fun _ _ => hn)
    (fun _ _ _ hy => lt_trans (by norm_num) hy.2.1) (fun _ _ => inter_subset_left)
    (fun _ _ => hm) (fun _ _ => hrel) (fun _ _ => hχ) (fun _ _ => hw) (fun _ _ => hw')
    (fun _ _ => hc) (fun _ _ v hv hkv => by simpa only [D₀,neg_neg] using hweak v hv hkv)
    hφ η t θ (fun _ _ => hf) (fun _ _ => hbuf) (fun _ _ => hz) (fun _ _ => hdiff)
    (fun _ _ => hdiv) hmon hlow hhigh hη hL (fun _ _ => hbound) (fun _ _ => hZ)
    (fun _ _ y hy => ⟨fun v => ((hQ y hy.1).1 v).1,fun v => (hQ y hy.1).2 v _,ha y hy⟩)
    (fun _ _ => ⟨hiA,hiX,hiY,hiZ,hiH⟩) (fun _ => Y) (fun _ _ => heq)
    (fun _ _ => htr (bandMomentJump G T P d k ψ))
  obtain ⟨hix,hiz,hip,hiu,hiw,hiv⟩ := happ.1 0 (Finset.mem_singleton_self _)
  have hform (y : E3) (v : E3) : ⟪D₁ y,v⟫ = Q y (X y) v := by
    rw [show D₁ y = b (s y) • fluxIntrinsicTensor G T y (g y) from rfl,real_inner_smul_left,
      fluxIntrinsicTensor,fluxTensor,InnerProductSpace.toDual_symm_apply]
    change _ = joP G (y,ν y) (b (s y) • g y) v
    rw [map_smul,smul_apply,smul_eq_mul]
  refine ⟨?_,⟨hiA,hix,hiz,hip,hiu,hiw,hiv,hiR,hiH⟩,?_,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_gap_surface ht)] with y hy hne
    obtain ⟨h₁,h₂⟩ := hY y ⟨hy,hne⟩
    refine ⟨h₁,?_,?_,h₂,hsign y hy hne⟩
    all_goals
      have ht' (v : E3 → ℝ) : ⟪ν y,gapBaseGradient T v y⟫ = 0 := by
        have h := norm_gapBaseNormal ht hy
        unfold ν
        rw [gapBaseGradient,NormedSpace.normalize_eq_self_of_norm_eq_one h]
        exact tube_proj_tangent h _
    · simp only [Z,bandZ,bandR,real_inner_smul_right,inner_sub_right,ht',mul_zero,sub_zero]
    · simp only [H₀,bandR,inner_add_right,real_inner_smul_right,ht',mul_zero,add_zero]
  · simp only [X₀,hform,X₁]
  · simp only [Zp,fluxIntrinsicTensor,fluxTensor,InnerProductSpace.toDual_symm_apply,Z₁,Q,ν]
  · simp only [Yp,hform,P₁]
  intro hj
  simpa only [Finset.sum_singleton] using happ.2 (fun _ _ => hj)

end RemovableSingularityLean.Weights
