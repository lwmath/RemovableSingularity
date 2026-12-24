/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDiscontinuous
public import RemovableSingularityLean.Weights.BandMomentSourceTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The four scalar inequalities for the selected moment induction

§7. The residual tolerance and coefficient of the
derivative estimate precede η. The additive bound precedes the
stopping threshold. The interface cost is taken at the same index
as the square bound and the weak equation.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

theorem band_moment_last_test {F : E3 → E3 → ℝ} {l : ℝ} (hl₀ : 0 < l)
    (hb : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hreg : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {M ξ β L₂ b₀ K₁ C J₁ P₀ C' U V₀ J₀ : ℝ},
    0 < ξ → 0 ≤ L₂ → 0 ≤ K₁ → 0 ≤ C → 0 ≤ J₁ → 0 ≤ P₀ →
    0 ≤ C' → 0 ≤ U → 0 ≤ V₀ → 0 ≤ J₀ →
    ∃ v₀ η₀ : ℝ, 0 < v₀ ∧ 0 < η₀ ∧
    ∀ {η C₀ Cc C₅ : ℝ}, η ∈ Ioc (0:ℝ) η₀ → 0 ≤ C₀ →
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧ ∀ {φ : ℝ → ℝ} {H d k B m a L₀ : ℝ},
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) →
    d ∈ Ioc (0:ℝ) r₀ → 0 < k → 0 ≤ B → 0 ≤ m → 0 ≤ a →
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
    let F₁ := fun n x => svAreaFactor • fluxIntrinsicTensor (I n) (S n) x (Y n x)
    let E₁ := fun n x => f n x^2 * (‖F₁ n x‖^2 + s n x^2 * D₁ n x^2)
    let E₂ := fun n => fluxOrdinaryEnergy (S n) (f n)
    let centres := fun n => fluxContributing (S n) (P n) (V n) d k
    let Tr₁ := fun n => fluxTraceSum (centres n) (R n) (T₀ n)
    let Tr := ∑ n ∈ N, (Tr₁ n (fun x => f n x^2 / s n x)).toReal
    let J := fun n => Tr₁ n (fun x => f n x^2 * ‖F₁ n x‖ * bandMomentJump (I n) (S n) (P n) d k ψ x)
    ∀ (V₂ R₂ R₃ E₃ : ℕ → E3 → ℝ),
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
    a*η^2*m ≤ total X₁ + L₀*η^2*Q + C₀ →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → s n x * ‖F₁ n x‖ ≤ M) →
    (∀ n ∈ N, IntegrableOn (E₁ n) (S n) μ ∧ IntegrableOn (E₂ n) (S n) μ) →
    (∀ n ∈ N, ∀ p ∈ centres n, let u₀ := k * cappedRadius (S n) d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → f n (R n p (T₀ n p θ,θ)).1 ≠ 0 →
      let y := fun v => ‖F₁ n (R n p (v,θ)).1‖
      AbsolutelyContinuousOnInterval y u₀ (T₀ n p θ) ∧
      ∀ᵐ v : ℝ, v ∈ Ioo u₀ (T₀ n p θ) → |deriv y v| ≤ D₁ n (R n p (v,θ)).1) →
    total E₂ ≤ L₂*Q + C₅ → total V₂ ≤ v₀*η^2*m + Cc →
    total R₂ ≤ v₀*η^2*m + 1 → total R₃ ≤ v₀*η^2*m + 1 →
    (∀ n ∈ N, (∫ x in S n, f n x^2 ∂μ) ≤ ∫ x in S n, V₂ n x ∂μ) →
    (∀ n ∈ N, (∫ x in S n, H₁ n x ∂μ) ≤ 8*J₀*(∫ x in S n, V₂ n x ∂μ)) →
    (∀ n ∈ N, (∫ x in S n, R₁ n x ∂μ) ≤ C*(∫ x in S n, E₂ n x ∂μ) + ∫ x in S n, R₂ n x ∂μ) →
    (∀ n ∈ N, (∫ x in S n, R₁ n x ∂μ) ≤ C*(∫ x in S n, f n x^2 ∂μ) + ∫ x in S n, R₂ n x ∂μ) →
    (∀ n ∈ N, (∫ x in S n, E₃ n x ∂μ) ≤
      4*(P₀*(∫ x in S n, A₁ n x ∂μ) + (2*b₀^2*C)*C*(∫ x in S n, E₂ n x ∂μ) +
        b₀^2*K₁*(J₁*(∫ x in S n, E₂ n x ∂μ) + ∫ x in S n, R₁ n x ∂μ) + ∫ x in S n, R₂ n x ∂μ) +
        ∫ x in S n, R₃ n x ∂μ) →
    (∀ n ∈ N, (∫ x in S n, E₁ n x ∂μ) ≤ C'*(∫ x in S n, E₃ n x ∂μ) +
      U*(∫ x in S n, A₁ n x ∂μ) + V₀*(∫ x in S n, E₂ n x ∂μ)) →
    ((∀ n ∈ N, J n < ⊤) → total U₁ ≤ total W₁ + (∑ n ∈ N, (J n).toReal)) →
    0 ≤ Tr ∧ (√(total D₂))^2 = total Z₁ + total X₁ - 2*total P₁ ∧
    total Z₁ ≤ β^2*B + ξ*Q + C₆ ∧
    3/4*total X₁ + a*η*Tr ≤ total P₁ + ξ/4*Q + C₆ ∧
    a*η^2*m ≤ total X₁ + L₀*η^2*Q + C₆ ∧
    B ≤ √B*√(total D₂) + ξ*(Q + η*Tr) + C₆ := by
  obtain ⟨r₀,A₀,L,hr₀,_,_,htest⟩ := band_moment_discontinuous_acl hl₀ hb hh hreg hell
  refine ⟨r₀,hr₀,?_⟩
  intro M ξ β L₂ b₀ K₁ C J₁ P₀ C' U V₀ J₀ hξ hL₂ hK hC hJ₁ hP₀ hC' hU hV₀ hJ₀
  let v := ξ/(8*(exp L + 2*(exp L)^2/ξ))
  let v₀ := v/(2*(1+C+8*J₀))
  have hv : 0 < v := by unfold v; positivity
  have hv₀ : 0 < v₀ := by unfold v₀; positivity
  let w₀ := 4*C'*((2*b₀^2*C)*C + b₀^2*K₁*(J₁+C)) + V₀
  let r' := C'*(4*(1+b₀^2*K₁)+1)
  let L₁ := 4*C'*P₀ + U + w₀*L₂ + r'*v₀
  have hL₁ : 0 ≤ L₁ := by unfold L₁ w₀ r'; positivity
  obtain ⟨η₀,hη₀,hdisc⟩ := htest (M := M) (β := β) hξ hL₁ hL₂
  refine ⟨v₀,η₀,hv₀,hη₀,?_⟩
  intro η C₀ Cc C₅ hη hC₀
  let C₁ := (C+1)*max Cc 1
  let C₂ := 8*J₀*Cc
  let C₃ := 2*(η*exp L*L)*(6*C₀) + exp L*C₁ + (2*(exp L)^2/ξ)*C₂
  let C₄ := w₀*C₅ + r'*max Cc 1
  let δ := η * ((A₀*exp (η*A₀))^2 / (4*ξ))
  let C₆ := max C₀ (δ*(64/svAreaFactor*(C₄+M^2*C₅)) + C₃)
  have hc₆ : C₀ ≤ C₆ := le_max_left _ _
  refine ⟨C₆,hC₀.trans hc₆,?_⟩
  intro φ H d k B m a L₀ hc hmon hl hr hd hd₀ hk hB hm ha
    t N c τ S V K P W R T₀ f A q u r₁ Y Z H₀ D₁ hscale hs hp ho hstat hK' hSV hsel hf hbuf
    I s r ψ b ρ ν T G X D A₁ X₁ D₂ V₁ R₁ H₁ U₁ W₁ total Z₁ P₁ Q F₁ E₁ E₂ centres Tr₁ Tr J
    V₂ R₂ R₃ E₃ hgeom hi hA hZ hsign hlow hM hen hpol he₂ hcut herr herr' hf₂ hH
    hR₁ hR₂ hE₃ hE₁ hJ
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hq : v₀*η^2*m ≤ v₀*Q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) hv₀.le
  have hsq : total (fun n x => f n x^2) ≤ v₀*Q + max Cc 1 :=
    (Finset.sum_le_sum hf₂).trans (hcut.trans (add_le_add hq (le_max_left _ _)))
  have he := add_le_add hq (le_max_right Cc 1)
  obtain ⟨hres,_,hder⟩ := band_moment_source_total (b := b₀) (η := η)
    (S := S) (f := f) (A := A₁) (W := E₂) (H := R₁) (L := R₂) (L' := R₃) (E := E₃) (G := E₁)
    hK hC hJ₁ hP₀ hC' hU hV₀ hL₂ hv₀.le hm hR₁ hR₂ hE₃ hE₁ hA he₂ hsq
    (herr.trans he) (herr'.trans he)
  have hv' : v₀ * (2*(1+C+8*J₀)) = v := div_mul_cancel₀ _ (by positivity)
  have hc' : (C+1)*v₀ ≤ v := by
    linarith only [hv',hv₀,mul_nonneg hJ₀ hv₀.le,mul_nonneg hC hv₀.le]
  have hj' : 8*J₀*v₀ ≤ v := by
    linarith only [hv',hv₀,mul_nonneg hJ₀ hv₀.le,mul_nonneg hC hv₀.le]
  have hR : total R₁ ≤ v*Q + C₁ := hres.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hc' hQ) _)
  have hH' : total H₁ ≤ v*Q + C₂ := by
    have hu : total H₁ ≤ 8*J₀ * total V₂ := by
      unfold total
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hH
    refine hu.trans ((mul_le_mul_of_nonneg_left
      (hcut.trans (add_le_add_left hq Cc)) (by positivity : 0 ≤ 8*J₀)).trans ?_)
    rw [mul_add,← mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hj' hQ) _
  obtain ⟨_,hsq',hbound⟩ := hdisc (C₄ := C₄) hc hmon hl hr hd hη hd₀ hk hB hm hC ha
    t N c τ S V K P W R T₀ f A q u r₁ Y Z H₀ D₁ hscale hs hp ho hstat hK' hSV hsel
    hf hbuf hgeom hi hA hZ hsign hR hH' hM hen hpol hder he₂ hJ
  exact ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,hsq',
    hZ.trans (add_le_add_right hc₆ _),hsign.trans (add_le_add_right hc₆ _),
    hlow.trans (add_le_add_right hc₆ _),hbound.trans (add_le_add_right (le_max_right _ _) _)⟩

end RemovableSingularityLean.Weights
