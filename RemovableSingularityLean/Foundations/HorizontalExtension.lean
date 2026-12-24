/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.VerticalEstimates
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel

/-!
# Independence of the normal extension in horizontal differentiation

§1. Split the derivative in a local trivialization. Applying the
same chain rule to the metric pairing identifies the varying fiber coordinate
with the difference of the two Levi-Civita derivatives.
-/

public section

open Bundle FiberBundle Filter CovariantDerivative
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace

namespace RemovableSingularityLean

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] {x : N}

private theorem section_chain {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : N × A → ℝ} {u : N → A} {v : A}
    (hH : MDifferentiableAt ((I₃).prod 𝓘(ℝ, A)) I₁ H (x, v))
    (hu : MDifferentiableAt I₃ 𝓘(ℝ, A) u x) (hv : u x = v) (a : TangentSpace I₃ x) :
    mvfderiv I₃ (fun y => H (y, u y)) x a =
      mvfderiv I₃ (fun y => H (y, v)) x a +
        fderiv ℝ (fun b => H (x, b)) v (mvfderiv I₃ u x a) := by
  have hi : MDifferentiableAt I₃ I₃ id x := mdifferentiableAt_id
  have h := mfderiv_comp_apply_of_eq x hH (hi.prodMk hu) (Prod.ext rfl hv) a
  rw [mfderiv_prodMk hi hu, mfderiv_id] at h
  let b : TangentSpace ((I₃).prod 𝓘(ℝ, A)) (x, v) := (a, mvfderiv I₃ u x a)
  have hs := mfderiv_prod_eq_add_apply (v := b) hH
  rw [mfderiv_eq_fderiv] at hs
  exact h.trans hs

private theorem component_chain {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {u : N → A}
    (L : A →L[ℝ] B) (hu : MDifferentiableAt I₃ 𝓘(ℝ, A) u x) (a : TangentSpace I₃ x) :
    mvfderiv I₃ (L ∘ u) x a = L (mvfderiv I₃ u x a) := by
  have h := mvfderiv_comp_apply x L.differentiableAt.mdifferentiableAt hu a
  rw [mvfderiv_eq_fderiv, L.hasFDerivAt.fderiv] at h
  exact h

variable [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    {V : (y : N) → TangentSpace I₃ y} {G : (y : N) → TangentSpace I₃ y → ℝ}

local notation "T" => TangentSpace I₃

private noncomputable def normalCoordinates (x : N) (V : (y : N) → T y) (y : N) : T x :=
  let e := trivializationAt E3 (fun z : N => T z) x
  e.symmL ℝ x (e ⟨y, V y⟩).2

private theorem normal_coordinates (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) x) :
    MDifferentiableAt I₃ 𝓘(ℝ, T x) (normalCoordinates x V) x ∧
      normalCoordinates x V x = V x ∧
      ∀ᶠ y in 𝓝 x, extend E3 (normalCoordinates x V y) y = V y := by
  let τ := trivializationAt E3 (fun y : N => TangentSpace I₃ y) x
  have hx : x ∈ (τ).baseSet := mem_baseSet_trivializationAt _ _ _
  refine ⟨?_, ?_, ?_⟩
  · exact ((τ).symmL ℝ x).differentiableAt.mdifferentiableAt.comp x
      ((mdifferentiableAt_section I₃ V).mp hV)
  · exact ((τ).symmL_apply hx _).trans ((τ).symm_apply_apply_mk hx (V x))
  · filter_upwards [(τ).open_baseSet.mem_nhds hx] with y hy
    change (τ).symm y ((τ) ⟨x, (τ).symmL ℝ x ((τ) ⟨y, V y⟩).2⟩).2 = _
    rw [Trivialization.symmL_apply _ hx, Trivialization.apply_mk_symm _ hx]
    exact (τ).symm_apply_apply_mk hy _

private theorem mdifferentiable_extend (v : T x) :
    MDifferentiableAt ((I₃).prod 𝓘(ℝ, T x)) (I₃).tangent
      (fun p : N × T x => (⟨p.1, extend E3 p.2 p.1⟩ : TangentBundle I₃ N)) (x, v) := by
  let τ := trivializationAt E3 (fun y : N => TangentSpace I₃ y) x
  have hx : x ∈ (τ).baseSet := mem_baseSet_trivializationAt _ _ _
  refine (mdifferentiableAt_totalSpace I₃ _).mpr ⟨mdifferentiableAt_fst, ?_⟩
  have hs : MDifferentiableAt ((I₃).prod 𝓘(ℝ, T x)) 𝓘(ℝ, T x) Prod.snd (x, v) :=
    mdifferentiableAt_snd
  apply (((τ).continuousLinearMapAt ℝ x).differentiableAt.mdifferentiableAt.comp
    (x, v) hs).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually ((τ).open_baseSet.mem_nhds hx)] with p hp
  change ((τ) ⟨p.1, (τ).symm p.1 ((τ) ⟨x, p.2⟩).2⟩).2 = (τ).continuousLinearMapAt ℝ x p.2
  rw [Trivialization.apply_mk_symm _ hp, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx]

private theorem normal_chain
    (hG : MDifferentiableAt (I₃).tangent I₁
      (fun z : TangentBundle I₃ N => G z.1 z.2) ⟨x, V x⟩)
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) x) (a : T x) :
    mvfderiv I₃ (fun y => G y (V y)) x a =
      mvfderiv I₃ (fun y => G y (extend E3 (V x) y)) x a +
        fderiv ℝ (G x) (V x) (mvfderiv I₃ (normalCoordinates x V) x a) := by
  let H := fun p : N × T x => G p.1 (extend E3 p.2 p.1)
  have hH : MDifferentiableAt ((I₃).prod 𝓘(ℝ, T x)) I₁ H (x, V x) :=
    hG.comp_of_eq (x, V x) (mdifferentiable_extend (V x)) (by simp only [extend_apply_self])
  obtain ⟨hu, hux, he⟩ := normal_coordinates hV
  have heq : (fun y => G y (V y)) =ᶠ[𝓝 x] fun y => H (y, normalCoordinates x V y) :=
    he.mono fun y hy => congrArg (G y) hy.symm
  have ha := section_chain hH hu hux a
  rw [show (fun b => H (x, b)) = G x by funext b; exact congrArg (G x) (extend_apply_self E3 b)] at ha
  exact (DFunLike.congr_fun (heq.mfderiv_eq (I := I₃) (I' := I₁)) a).trans ha

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]

private theorem normal_connection
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) x) (a : T x) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    leviCivitaConnection I₃ N V x a =
      leviCivitaConnection I₃ N (extend E3 (V x)) x a +
        mvfderiv I₃ (normalCoordinates x V) x a := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  apply ext_inner_left ℝ
  intro b
  have hb := mdifferentiableAt_extend I₃ E3 b
  have hp : MDifferentiableAt (I₃).tangent I₃
      (fun z : TangentBundle I₃ N => z.1) ⟨x, V x⟩ :=
    Bundle.mdifferentiableAt_proj (fun y : N => T y)
  have hG : MDifferentiableAt (I₃).tangent I₁
      (fun z : TangentBundle I₃ N => ⟪extend E3 b z.1, z.2⟫) ⟨x, V x⟩ :=
    MDifferentiableAt.inner_bundle (b := fun z : TangentBundle I₃ N => z.1)
      (v := fun z => extend E3 b z.1) (w := fun z => z.2)
      (hb.comp _ hp) mdifferentiableAt_id
  have hs := normal_chain (G := fun y w => ⟪extend E3 b y, w⟫) hG hV a
  have hm := isMetricCompatible_leviCivitaConnection I₃ (M := N)
  have h₁ := hm.mvfderiv_inner_eq (extend E3 a) hb hV
  have h₂ := hm.mvfderiv_inner_eq (extend E3 a) hb (mdifferentiableAt_extend I₃ E3 (V x))
  dsimp only at h₁ h₂
  simp only [extend_apply_self] at h₁ h₂ hs
  rw [show (fun w : T x => ⟪b, w⟫) = (innerSL ℝ b : T x → ℝ) from rfl,
    (innerSL ℝ b).hasFDerivAt.fderiv, innerSL_apply_apply] at hs
  rw [h₁, h₂, add_assoc] at hs
  rw [inner_add_right]
  exact add_left_cancel hs

/-- The first H2 term can be evaluated with any differentiable normal field
having the prescribed value. Only differentiability at the evaluation
point is needed, independently of any horizontal bounds. -/
theorem horizontal_first {ν : T x}
    (hd : MDifferentiableAt (I₃).tangent I₁
      (fun z : TangentBundle I₃ N => G z.1 z.2) ⟨x, ν⟩)
    (i : Fin 3) (w : Fin 3 → T x)
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) x) (hx : V x = ν) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    horizontal i (fun y v _ => G y v) x ν w =
      mvfderiv I₃ (fun y => G y (V y)) x (w i) -
        fderiv ℝ (G x) ν (leviCivitaConnection I₃ N V x (w i)) := by
  subst ν
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  have he := normal_chain (G := G) hd hV (w i)
  have hl := normal_connection hV (w i)
  have hv : DifferentiableAt ℝ (G x) (V x) := by
    let ι : T x → TangentBundle I₃ N := fun v => ⟨x,v⟩
    have hi : MDifferentiableAt 𝓘(ℝ, T x) (I₃).tangent ι (V x) := by
      let e := trivializationAt E3 (fun y : N => T y) x
      have hm : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
      refine (mdifferentiableAt_totalSpace I₃ _).mpr ⟨mdifferentiableAt_const, ?_⟩
      change MDifferentiableAt _ _ (fun v => (e (ι v)).2) _
      rw [show (fun v => (e (ι v)).2) = e.continuousLinearMapAt ℝ x from
        funext fun v => (e.continuousLinearMapAt_apply_of_mem ℝ hm v).symm]
      exact (e.continuousLinearMapAt ℝ x).differentiableAt.mdifferentiableAt
    exact (hd.comp (V x) hi).differentiableAt
  let q := (V x, w)
  have hf := (hv.hasFDerivAt.comp q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).fderiv
  unfold horizontal
  dsimp only
  rw [he, hl, map_add]
  change _ - fderiv ℝ (G x ∘ Prod.fst) q _ = _
  rw [hf, ContinuousLinearMap.comp_apply]
  exact (add_sub_add_right_eq_sub _ _ _).symm

local notation "Args" => (T x × (Fin 3 → T x))

/-- For a function of all four fiber arguments, differentiability in the
local trivialization suffices to replace all the extensions at once. -/
theorem horizontal_apply_of_extensions {f : SlotFunction N} (i : Fin 3)
    {W : Fin 3 → (y : N) → T y} {ν : T x} {w : Fin 3 → T x}
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) x) (hν : V x = ν)
    (hW : ∀ j, MDifferentiableAt I₃ (I₃).tangent (T% (W j)) x) (hw : ∀ j, W j x = w j)
    (hf : MDifferentiableAt ((I₃).prod 𝓘(ℝ, Args)) I₁
      (fun p : N × Args => f p.1 (extend E3 p.2.1 p.1) (fun j => extend E3 (p.2.2 j) p.1))
      (x, (ν, w))) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    horizontal i f x ν w =
      mvfderiv I₃ (fun y => f y (V y) (fun j => W j y)) x (w i) -
        fderiv ℝ (fun q : Args => f x q.1 q.2) (ν, w)
          (leviCivitaConnection I₃ N V x (w i), fun j => leviCivitaConnection I₃ N (W j) x (w i)) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  let H := fun p : N × Args => f p.1 (extend E3 p.2.1 p.1)
    (fun j => extend E3 (p.2.2 j) p.1)
  let u := fun y => (normalCoordinates x V y, fun j => normalCoordinates x (W j) y)
  have hu : MDifferentiableAt I₃ 𝓘(ℝ, Args) u x :=
    (normal_coordinates hV).1.prodMk_space (mdifferentiableAt_pi_space.mpr
      fun j => (normal_coordinates (hW j)).1)
  have hv : u x = (ν, w) :=
    Prod.ext ((normal_coordinates hV).2.1.trans hν)
      (funext fun j => (normal_coordinates (hW j)).2.1.trans (hw j))
  have he : (fun y => f y (V y) (fun j => W j y)) =ᶠ[𝓝 x] fun y => H (y, u y) := by
    have hnear : ∀ᶠ y in 𝓝 x, ∀ j, extend E3 (normalCoordinates x (W j) y) y = W j y :=
      eventually_all.mpr fun j => (normal_coordinates (hW j)).2.2
    filter_upwards [(normal_coordinates hV).2.2, hnear] with y hy hy'
    exact congrArg₂ (f y) hy.symm (funext fun j => (hy' j).symm)
  have hchain := section_chain (H := H) hf hu hv (w i)
  rw [show (fun b => H (x, b)) = (fun q : Args => f x q.1 q.2) by
    funext q; simp only [H, extend_apply_self]] at hchain
  let Δ := mvfderiv I₃ u x (w i)
  have hD : (leviCivitaConnection I₃ N V x (w i),
      fun j => leviCivitaConnection I₃ N (W j) x (w i)) =
      (leviCivitaConnection I₃ N (extend E3 ν) x (w i),
        fun j => leviCivitaConnection I₃ N (extend E3 (w j)) x (w i)) + Δ := by
    apply Prod.ext
    · have h := normal_connection hV (w i)
      rw [hν] at h
      exact h.trans (congrArg (_ + ·) (component_chain
        (ContinuousLinearMap.fst ℝ (T x) (Fin 3 → T x)) hu (w i)))
    · funext j
      have h := normal_connection (hW j) (w i)
      rw [hw j] at h
      let pr : Args →L[ℝ] T x := (ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ (T x) (Fin 3 → T x))
      exact h.trans (congrArg (_ + ·) (component_chain pr hu (w i)))
  have hc : mvfderiv I₃ (fun y => f y (V y) (fun j => W j y)) x (w i) =
      mvfderiv I₃ (fun y => H (y, u y)) x (w i) :=
    DFunLike.congr_fun (he.mfderiv_eq (I := I₃) (I' := I₁)) _
  rw [hc, hchain, hD, map_add]
  unfold horizontal
  dsimp only [H, Δ]
  abel

end RemovableSingularityLean
