/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentVolume
public import RemovableSingularityLean.Weights.BandMomentDC
public import RemovableSingularityLean.Weights.BandMomentACL
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discontinuous test with the signed estimates and weak traces

§7. Expand the squared difference using the
same Hessian as in the two signed estimates. The sign bound also controls
the coefficient replacement error. The weak derivatives of the localized
polar components supply the trace on every contributing window. The
energy and residual estimates, the cutoffs, and cellwise integration by
parts remain explicit inputs.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem band_moment_expand {F : E3 → E3 → ℝ} {S : Set E3} {f : E3 → ℝ}
    {X Z : E3 → E3} (hs : embedded_surface S) :
    let ν := fun x => gapBaseNormal S x x
    let T := fun x => joP F (x,ν x)
    let D := fun x => Z x - X x
    let d := fun x => f x^2*T x (D x) (D x)
    let z := fun x => f x^2*T x (Z x) (Z x)
    let w := fun x => f x^2*T x (X x) (X x)
    let p := fun x => f x^2*T x (X x) (Z x)
    (∀ x ∈ S, f x ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) ∧
      ∀ v, ⟪ν x,v⟫ = 0 → 0 ≤ T x v v) →
    (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 → ⟪ν x,Z x⟫ = 0 ∧ ⟪ν x,X x⟫ = 0) →
    IntegrableOn z S μ → IntegrableOn w S μ → IntegrableOn p S μ →
      IntegrableOn d S μ ∧ 0 ≤ (∫ x in S, d x ∂μ) ∧
      (∫ x in S, d x ∂μ) = (∫ x in S, z x ∂μ) + (∫ x in S, w x ∂μ) -
        2*(∫ x in S, p x ∂μ) := by
  intro ν T D d z w p hp ht hz hw hi
  have he : ∀ᵐ x ∂(surfaceMeasure E3).restrict S,
      0 ≤ d x ∧ d x = z x + w x - 2*p x := by
    filter_upwards [ht,ae_restrict_mem (measurableSet_gap_surface hs)] with x hx hx'
    by_cases hf : f x = 0
    · simp [d,z,w,p,hf]
    obtain ⟨hF,hP⟩ := hp x hx' hf
    obtain ⟨hz',hx''⟩ := hx hf
    refine ⟨mul_nonneg (sq_nonneg _) (hP _ (by rw [inner_sub_right,hz',hx'',sub_zero])),?_⟩
    have hs' : T x (Z x) (X x) = T x (X x) (Z x) := joP_symmetric hF _ _
    simp only [d,z,w,p,D,map_sub,sub_apply,hs']
    ring
  have hz' : IntegrableOn (fun x => z x + w x) S μ := hz.add hw
  have h := hz'.sub (hi.const_mul 2)
  have he' : d =ᵐ[(surfaceMeasure E3).restrict S] fun x => z x + w x - 2*p x :=
    he.mono fun _ hx => hx.2
  refine ⟨h.congr_fun_ae he'.symm,integral_nonneg_of_ae (he.mono fun _ hx => hx.1),?_⟩
  rw [integral_congr_ae he',integral_sub hz' (hi.const_mul 2),
    integral_const_mul,integral_add hz hw]

private theorem band_moment_volume_cost {B Z D X P T Q a η β ξ C : ℝ}
    (hB : B ≤ Q) (hD : 0 ≤ D) (hT : 0 ≤ T) (ha : 0 ≤ a) (hη : 0 < η)
    (heq : D = Z + X - 2*P)
    (hZ : Z ≤ β^2*B + ξ*Q + C) (hX : 3/4*X + a*η*T ≤ P + ξ/4*Q + C) :
    B + X + D ≤ (1+2*β^2+3*ξ)*Q + 6*C := by
  linarith only [hB,hD,heq,hZ,hX,mul_nonneg (mul_nonneg ha hη.le) hT,
    mul_le_mul_of_nonneg_left hB (sq_nonneg β)]

/-- The first test with the signed estimates, the interior energies and
the interface flux on the same finite family. The boundary flux
includes the same surface area normalization as the volume integral.
No differentiability of a field at the cut endpoint is needed. -/
theorem band_moment_discontinuous_acl {F : E3 → E3 → ℝ} {l : ℝ} (hl₀ : 0 < l)
    (hb : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hreg : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r₀ A₀ L : ℝ, 0 < r₀ ∧ 0 < A₀ ∧ 0 < L ∧ ∀ {M ξ β L₁ L₂ : ℝ},
    0 < ξ → 0 ≤ L₁ → 0 ≤ L₂ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {φ : ℝ → ℝ} {η H d k B m C a C₀ C₁ C₂ C₄ C₅ : ℝ},
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) → η ∈ Ioc (0:ℝ) η₀ →
    d ∈ Ioc (0:ℝ) r₀ → 0 < k → 0 ≤ B → 0 ≤ m → 0 ≤ C → 0 ≤ a →
    ∀ (t : ℝ) (N : Finset ℕ) (c : ℕ → E3) (τ : ℕ → ℝ)
      (S V K P W : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
      (T₀ : ℕ → E3 → ℝ → ℝ) (f A q u r₁ : ℕ → E3 → ℝ)
      (Y Z H₀ : ℕ → E3 → E3) (D₁ : ℕ → E3 → ℝ),
    (∀ n ∈ N, ‖c n‖ + |τ n| / 2 ≤ 1 / 2) →
    (∀ n ∈ N, embedded_surface (S n)) → (∀ n ∈ N, proper_in (S n) (W n)) →
    (∀ n ∈ N, IsOpen (W n)) →
    (∀ n ∈ N, stationary (N := E3) (fun x => F (c n + τ n • x)) (S n) (W n)) →
    (∀ n ∈ N, K n ⊆ ball (0:E3) (1/4)) → (∀ n ∈ N, S n ∩ V n ⊆ K n) →
    (∀ n ∈ N, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n)) →
    (∀ n ∈ N, LocallyLipschitzOn (S n) (f n)) →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → closedBall x (30*d) ⊆ V n) →
    let I := fun n (x : E3) => F (c n + τ n • x)
    let s := fun n => fluxRadius (S n) (P n) d k
    let r := fun n => fluxAdjustedRadius (I n) (S n) (P n) d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun n x => ψ (r n x) / ψ (s n x)
    let ν := fun n x => gapBaseNormal (S n) x x
    let T := fun n x => joP (I n) (x,ν n x)
    let G := fun n => gapBaseGradient (S n) (fun y => log (r n y))
    let X := fun n x => b (s n x) • G n x
    let D := fun n x => Z n x - X n x
    let A₁ := fun n x => f n x^2*A n x
    let X₁ := fun n x => f n x^2*T n x (X n x) (X n x)
    let D₂ := fun n x => f n x^2*T n x (D n x) (D n x)
    let V₁ := fun n x => f n x^2*T n x (Y n x) (D n x)
    let R₁ := fun n x => f n x^2*(C+|r₁ n x|)
    let H₁ := fun n x => if f n x = 0 then 0 else T n x (H₀ n x) (H₀ n x)
    let U₁ := fun n x => ρ n x*(A₁ n x + f n x^2*(q n x+u n x+r₁ n x))
    let W₁ := fun n x => ρ n x*(f n x^2*T n x (Y n x) (Z n x - b (r n x) • G n x) +
      f n x*T n x (Y n x) (H₀ n x))
    let total := fun g : ℕ → E3 → ℝ => ∑ n ∈ N, ∫ x in S n, g n x ∂μ
    let Z₁ := fun n x => f n x^2*T n x (Z n x) (Z n x)
    let P₁ := fun n x => f n x^2*T n x (X n x) (Z n x)
    let Q := B + η^2*m
    let v := ξ/(8*(exp L + 2*(exp L)^2/ξ))
    let C₃ := 2*(η*exp L*L)*(6*C₀) + exp L*C₁ + (2*(exp L)^2/ξ)*C₂
    let F₁ := fun n x => svAreaFactor • fluxIntrinsicTensor (I n) (S n) x (Y n x)
    let E₁ := fun n x => f n x^2 * (‖F₁ n x‖^2 + s n x^2 * D₁ n x^2)
    let E₂ := fun n => fluxOrdinaryEnergy (S n) (f n)
    let centres := fun n => fluxContributing (S n) (P n) (V n) d k
    let Tr₁ := fun n => fluxTraceSum (centres n) (R n) (T₀ n)
    let Tr := ∑ n ∈ N, (Tr₁ n (fun x => f n x^2 / s n x)).toReal
    let J := fun n => Tr₁ n (fun x => f n x^2 * ‖F₁ n x‖ * bandMomentJump (I n) (S n) (P n) d k ψ x)
    let δ := η * ((A₀*exp (η*A₀))^2 / (4*ξ))
    (∀ n ∈ N, ∀ᵐ x ∂(surfaceMeasure E3).restrict (S n), f n x ≠ 0 →
      ⟪ν n x,Y n x⟫ = 0 ∧ ⟪ν n x,Z n x⟫ = 0 ∧ ⟪ν n x,H₀ n x⟫ = 0 ∧
      T n x (Y n x) (Y n x) ≤ A n x ∧ -C ≤ q n x ∧ 0 ≤ u n x) →
    (∀ n ∈ N, IntegrableOn (A₁ n) (S n) μ ∧ IntegrableOn (X₁ n) (S n) μ ∧
      IntegrableOn (Z₁ n) (S n) μ ∧ IntegrableOn (P₁ n) (S n) μ ∧
      IntegrableOn (U₁ n) (S n) μ ∧
      IntegrableOn (W₁ n) (S n) μ ∧ IntegrableOn (V₁ n) (S n) μ ∧
      IntegrableOn (R₁ n) (S n) μ ∧ IntegrableOn (H₁ n) (S n) μ) →
    total A₁ = B → total Z₁ ≤ β^2*B + ξ*Q + C₀ →
    3/4*total X₁ + a*η*Tr ≤ total P₁ + ξ/4*Q + C₀ →
    total R₁ ≤ v*Q + C₁ → total H₁ ≤ v*Q + C₂ →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → s n x * ‖F₁ n x‖ ≤ M) →
    (∀ n ∈ N, IntegrableOn (E₁ n) (S n) μ ∧ IntegrableOn (E₂ n) (S n) μ) →
    (∀ n ∈ N, ∀ p ∈ centres n, let u₀ := k * cappedRadius (S n) d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → f n (R n p (T₀ n p θ,θ)).1 ≠ 0 →
      let y := fun v => ‖F₁ n (R n p (v,θ)).1‖
      AbsolutelyContinuousOnInterval y u₀ (T₀ n p θ) ∧
      ∀ᵐ v : ℝ, v ∈ Ioo u₀ (T₀ n p θ) → |deriv y v| ≤ D₁ n (R n p (v,θ)).1) →
    total E₁ ≤ L₁*Q + C₄ → total E₂ ≤ L₂*Q + C₅ →
    ((∀ n ∈ N, J n < ⊤) → total U₁ ≤ total W₁ + (∑ n ∈ N, (J n).toReal)) →
      (∀ n ∈ N, J n < ⊤) ∧ (√(total D₂))^2 = total Z₁ + total X₁ - 2*total P₁ ∧
      B ≤ √B*√(total D₂) + ξ*(Q + η*Tr) + (δ*(64/svAreaFactor*(C₄+M^2*C₅)) + C₃) := by
  obtain ⟨r₀,A₀,hr₀,hA₀,hdc⟩ := band_moment_test_dc hl₀ hb hh hreg hell
  obtain ⟨L,hL,hvol⟩ := band_moment_volume hl₀ hb hh hreg hell
  refine ⟨r₀,A₀,L,hr₀,hA₀,hL,?_⟩
  intro M ξ β L₁ L₂ hξ hL₁ hL₂
  let L₀ := 1+2*β^2+3*ξ
  have hL₀ : 0 < L₀ := by unfold L₀; positivity
  obtain ⟨η₁,hη₁,hdc'⟩ := hdc (M := M) hξ hL₁ hL₂
  refine ⟨min η₁ (min 1 (ξ/(8*exp L*L*L₀))),by positivity,?_⟩
  intro φ η H d k B m C a C₀ C₁ C₂ C₄ C₅ hc hmon hl hr hd hη hd₀ hk hB hm hC ha
    t N c τ S V K P W R T₀ f A q u r₁ Y Z H₀ D₁ hscale hs hp ho hstat hK hv hsel hf hbuf
    I s r ψ b ρ ν T G X D A₁ X₁ D₂ V₁ R₁ H₁ U₁ W₁ total Z₁ P₁ Q v C₃ F₁ E₁ E₂ centres Tr₁ Tr J δ
    hgeom hi hA hZ hsign hR hH hM hen hpol he₁ he₂ hJ
  obtain ⟨hη',hη''⟩ := le_min_iff.mp hη.2
  obtain ⟨hη₂,hη₃⟩ := le_min_iff.mp hη''
  have hsmall : 2*(η*exp L*L)*L₀ ≤ ξ/4 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*exp L*L*L₀)).mp hη₃]
  have hD (n) (hn : n ∈ N) :
      IntegrableOn (D₂ n) (S n) μ ∧ 0 ≤ (∫ x in S n, D₂ n x ∂μ) ∧
        (∫ x in S n, D₂ n x ∂μ) = (∫ x in S n, Z₁ n x ∂μ) +
          (∫ x in S n, X₁ n x ∂μ) - 2*(∫ x in S n, P₁ n x ∂μ) := by
    obtain ⟨_,hx,hz,hi',_⟩ := hi n hn
    refine band_moment_expand (F := I n) (f := f n) (X := X n) (Z := Z n)
      (hs n hn) ?_ ?_ hz hx hi'
    · intro x hx hf'
      have hxv : x ∈ S n ∩ V n := ⟨hx,hbuf n hn x hx hf'
        (mem_closedBall_self (by have := hd₀.1; positivity))⟩
      have hx' : x ∈ ball (0:E3) 1 :=
        ball_subset_ball (by norm_num) (hK n hn (hv n hn hxv))
      obtain ⟨_,_,hreg',hell'⟩ := flux_scale_inputs hb (fun y _ => hh y) hreg hell (hscale n hn)
      have hn' := norm_gapBaseNormal (hs n hn) hx
      exact ⟨hreg' x hx' _ (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero)),fun w h =>
        (mul_nonneg hl₀.le (sq_nonneg _)).trans (hell' x hx' _ hn' w h)⟩
    filter_upwards [hgeom n hn,ae_restrict_mem (measurableSet_gap_surface (hs n hn))]
      with x hg hx hf'
    refine ⟨(hg hf').2.1,?_⟩
    have hn' := norm_gapBaseNormal (hs n hn) hx
    have hG : ⟪gapBaseNormal (S n) x x,G n x⟫ = 0 := by
      unfold G gapBaseGradient
      rw [NormedSpace.normalize_eq_self_of_norm_eq_one hn']
      exact tube_proj_tangent hn' _
    unfold X
    rw [real_inner_smul_right,hG,mul_zero]
  have hd₂ : 0 ≤ total D₂ := Finset.sum_nonneg fun n hn => (hD n hn).2.1
  have he : total D₂ = total Z₁ + total X₁ - 2*total P₁ := by
    unfold total
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n hn => (hD n hn).2.2
  have ht : 0 ≤ Tr := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq : B ≤ Q := le_add_of_nonneg_right (by positivity)
  have hcost := band_moment_volume_cost hq hd₂ ht ha hη.1 he hZ hsign
  -- Finiteness of the interface cost precedes the signed integral comparison.
  have htrace (D₀ C' : ℝ) := hdc' (D := D₀) (C₂ := C') hc hmon hl hr ⟨hη.1,hη'⟩ hd₀ hk hB hm
    t N c τ S V K P W R T₀ f F₁ D₁ hscale hs hp ho hstat hK hv hsel hf hbuf hM hen
    hpol he₁ he₂
  have hfin : ∀ n ∈ N, J n < ⊤ := (htrace 0 B (by
    rw [mul_zero,zero_add]
    exact (le_add_of_nonneg_left (mul_nonneg (by positivity) (hB.trans hq))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)))).1
  have hbulk := hvol hc hmon hl hr hd ⟨hη.1,hη₂⟩ hξ hd₀.1 hk hB hm hC hsmall
    t N c τ S V K P R T₀ f A q u r₁ Y Z H₀ (fun n => (J n).toReal)
    hscale hs hK hv hsel hbuf hgeom (fun n hn => by
      obtain ⟨ha',hx,_,_,hu⟩ := hi n hn
      exact ⟨ha',hx,(hD n hn).1,hu⟩) hA hcost hR hH (hJ hfin)
  exact ⟨hfin,(sq_sqrt hd₂).trans he,(htrace _ _ hbulk).2⟩

/-- Local weak derivatives on the polar coordinate disk are one
way to supply the absolute continuity hypothesis on the selected rays. -/
theorem band_moment_discontinuous {F : E3 → E3 → ℝ} {l : ℝ} (hl₀ : 0 < l)
    (hb : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hreg : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r₀ A₀ L : ℝ, 0 < r₀ ∧ 0 < A₀ ∧ 0 < L ∧ ∀ {M ξ β L₁ L₂ : ℝ},
    0 < ξ → 0 ≤ L₁ → 0 ≤ L₂ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {φ : ℝ → ℝ} {η H d k B m C a C₀ C₁ C₂ C₄ C₅ : ℝ},
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) → η ∈ Ioc (0:ℝ) η₀ →
    d ∈ Ioc (0:ℝ) r₀ → 0 < k → 0 ≤ B → 0 ≤ m → 0 ≤ C → 0 ≤ a →
    ∀ (t : ℝ) (N : Finset ℕ) (c : ℕ → E3) (τ : ℕ → ℝ)
      (S V K P W : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
      (T₀ : ℕ → E3 → ℝ → ℝ) (f A q u r₁ : ℕ → E3 → ℝ)
      (Y Z H₀ : ℕ → E3 → E3) (D₁ : ℕ → E3 → ℝ),
    (∀ n ∈ N, ‖c n‖ + |τ n| / 2 ≤ 1 / 2) →
    (∀ n ∈ N, embedded_surface (S n)) → (∀ n ∈ N, proper_in (S n) (W n)) →
    (∀ n ∈ N, IsOpen (W n)) →
    (∀ n ∈ N, stationary (N := E3) (fun x => F (c n + τ n • x)) (S n) (W n)) →
    (∀ n ∈ N, K n ⊆ ball (0:E3) (1/4)) → (∀ n ∈ N, S n ∩ V n ⊆ K n) →
    (∀ n ∈ N, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n)) →
    (∀ n ∈ N, LocallyLipschitzOn (S n) (f n)) →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → closedBall x (30*d) ⊆ V n) →
    let I := fun n (x : E3) => F (c n + τ n • x)
    let s := fun n => fluxRadius (S n) (P n) d k
    let r := fun n => fluxAdjustedRadius (I n) (S n) (P n) d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun n x => ψ (r n x) / ψ (s n x)
    let ν := fun n x => gapBaseNormal (S n) x x
    let T := fun n x => joP (I n) (x,ν n x)
    let G := fun n => gapBaseGradient (S n) (fun y => log (r n y))
    let X := fun n x => b (s n x) • G n x
    let D := fun n x => Z n x - X n x
    let A₁ := fun n x => f n x^2*A n x
    let X₁ := fun n x => f n x^2*T n x (X n x) (X n x)
    let D₂ := fun n x => f n x^2*T n x (D n x) (D n x)
    let V₁ := fun n x => f n x^2*T n x (Y n x) (D n x)
    let R₁ := fun n x => f n x^2*(C+|r₁ n x|)
    let H₁ := fun n x => if f n x = 0 then 0 else T n x (H₀ n x) (H₀ n x)
    let U₁ := fun n x => ρ n x*(A₁ n x + f n x^2*(q n x+u n x+r₁ n x))
    let W₁ := fun n x => ρ n x*(f n x^2*T n x (Y n x) (Z n x - b (r n x) • G n x) +
      f n x*T n x (Y n x) (H₀ n x))
    let total := fun g : ℕ → E3 → ℝ => ∑ n ∈ N, ∫ x in S n, g n x ∂μ
    let Z₁ := fun n x => f n x^2*T n x (Z n x) (Z n x)
    let P₁ := fun n x => f n x^2*T n x (X n x) (Z n x)
    let Q := B + η^2*m
    let v := ξ/(8*(exp L + 2*(exp L)^2/ξ))
    let C₃ := 2*(η*exp L*L)*(6*C₀) + exp L*C₁ + (2*(exp L)^2/ξ)*C₂
    let F₁ := fun n x => svAreaFactor • fluxIntrinsicTensor (I n) (S n) x (Y n x)
    let E₁ := fun n x => f n x^2 * (‖F₁ n x‖^2 + s n x^2 * D₁ n x^2)
    let E₂ := fun n => fluxOrdinaryEnergy (S n) (f n)
    let centres := fun n => fluxContributing (S n) (P n) (V n) d k
    let Tr₁ := fun n => fluxTraceSum (centres n) (R n) (T₀ n)
    let Tr := ∑ n ∈ N, (Tr₁ n (fun x => f n x^2 / s n x)).toReal
    let J := fun n => Tr₁ n (fun x => f n x^2 * ‖F₁ n x‖ * bandMomentJump (I n) (S n) (P n) d k ψ x)
    let δ := η * ((A₀*exp (η*A₀))^2 / (4*ξ))
    (∀ n ∈ N, ∀ᵐ x ∂(surfaceMeasure E3).restrict (S n), f n x ≠ 0 →
      ⟪ν n x,Y n x⟫ = 0 ∧ ⟪ν n x,Z n x⟫ = 0 ∧ ⟪ν n x,H₀ n x⟫ = 0 ∧
      T n x (Y n x) (Y n x) ≤ A n x ∧ -C ≤ q n x ∧ 0 ≤ u n x) →
    (∀ n ∈ N, IntegrableOn (A₁ n) (S n) μ ∧ IntegrableOn (X₁ n) (S n) μ ∧
      IntegrableOn (Z₁ n) (S n) μ ∧ IntegrableOn (P₁ n) (S n) μ ∧
      IntegrableOn (U₁ n) (S n) μ ∧
      IntegrableOn (W₁ n) (S n) μ ∧ IntegrableOn (V₁ n) (S n) μ ∧
      IntegrableOn (R₁ n) (S n) μ ∧ IntegrableOn (H₁ n) (S n) μ) →
    total A₁ = B → total Z₁ ≤ β^2*B + ξ*Q + C₀ →
    3/4*total X₁ + a*η*Tr ≤ total P₁ + ξ/4*Q + C₀ →
    total R₁ ≤ v*Q + C₁ → total H₁ ≤ v*Q + C₂ →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → s n x * ‖F₁ n x‖ ≤ M) →
    (∀ n ∈ N, IntegrableOn (E₁ n) (S n) μ ∧ IntegrableOn (E₂ n) (S n) μ) →
    (∀ n ∈ N, ∀ p ∈ centres n, let u₀ := k * cappedRadius (S n) d p / 20
      let γ := fun q => (R n p q).1
      ∃ (z : Plane → E3) (g : Fin 2 → Plane → E3),
        (∀ j, ContinuousOn (fun x => z x j) (ball 0 6)) ∧
        (∀ j i, MemLp (fun x => g i x j) 4 (volume.restrict (ball 0 6))) ∧
        (∀ j i, ∀ ψ₀ : Plane → ℝ, ContDiff ℝ 1 ψ₀ → HasCompactSupport ψ₀ →
          tsupport ψ₀ ⊆ ball 0 6 → (∫ x in ball 0 6, g i x j * ψ₀ x) =
            -(∫ x in ball 0 6, z x j * fderiv ℝ ψ₀ x (e i))) ∧
        (∀ θ ∈ Ioc (-π) π, f n (γ (T₀ n p θ,θ)) ≠ 0 →
          ∀ t ∈ Icc u₀ (T₀ n p θ), z !₂[t,θ] = F₁ n (γ (t,θ))) ∧
        (∀ᵐ q : ℝ × ℝ, q.2 ∈ Ioc (-π) π → f n (γ (T₀ n p q.2,q.2)) ≠ 0 →
          q.1 ∈ Ioo u₀ (T₀ n p q.2) → ‖g 0 !₂[q.1,q.2]‖ ≤ D₁ n (γ q))) →
    total E₁ ≤ L₁*Q + C₄ → total E₂ ≤ L₂*Q + C₅ →
    total U₁ ≤ total W₁ + (∑ n ∈ N, (J n).toReal) →
      (∀ n ∈ N, J n < ⊤) ∧ (√(total D₂))^2 = total Z₁ + total X₁ - 2*total P₁ ∧
      B ≤ √B*√(total D₂) + ξ*(Q + η*Tr) + (δ*(64/svAreaFactor*(C₄+M^2*C₅)) + C₃) := by
  obtain ⟨r₀,A₀,L,hr₀,hA₀,hL,hacl⟩ := band_moment_discontinuous_acl hl₀ hb hh hreg hell
  refine ⟨min r₀ (1/8),A₀,L,by positivity,hA₀,hL,?_⟩
  intro M ξ β L₁ L₂ hξ hL₁ hL₂
  obtain ⟨η₀,hη₀,h⟩ := hacl (M := M) (β := β) hξ hL₁ hL₂
  refine ⟨η₀,hη₀,?_⟩
  intro φ η H d k B m C a C₀ C₁ C₂ C₄ C₅ hc hmon hl hr hd hη hd₀ hk hB hm hC ha
    t N c τ S V K P W R T₀ f A q u r₁ Y Z H₀ D₁ hscale hs hp ho hstat hK hv hsel hf hbuf
    I s r ψ b ρ ν T G X D A₁ X₁ D₂ V₁ R₁ H₁ U₁ W₁ total Z₁ P₁ Q v C₃ F₁ E₁ E₂ centres Tr₁ Tr J δ
    hgeom hi hA hZ hsign hR hH hM hen hpol he₁ he₂ hJ
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd₀.2
  refine h hc hmon hl hr hd hη ⟨hd₀.1,hd₁⟩ hk hB hm hC ha t N c τ S V K P W R T₀
    f A q u r₁ Y Z H₀ D₁ hscale hs hp ho hstat hK hv hsel hf hbuf hgeom hi hA hZ hsign
    hR hH hM hen ?_ he₁ he₂ (fun _ => hJ)
  intro n hn p hp'
  obtain ⟨z,g,hz,hi',hw,hz',hg'⟩ := hpol n hn p hp'
  exact band_moment_ac (Y := F₁ n) (D := D₁ n) (f := f n) (z := z) (g := g)
    (hs n hn) hd₀.1 hd₂ hk (hsel n hn) hp' hz hi' hw hz' hg'

end RemovableSingularityLean.Weights
