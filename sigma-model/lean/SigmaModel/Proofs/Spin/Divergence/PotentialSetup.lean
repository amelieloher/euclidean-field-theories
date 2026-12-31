module

public import SigmaModel.Proofs.Spin.Output.ChartSmooth
public import SigmaModel.Proofs.Spin.Auxiliary.Potential
public import SigmaModel.Proofs.Spin.Output.Potential
public import SigmaModel.Proofs.Spin.Divergence.Measurable
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
import SigmaModel.Proofs.Loc.History.Transition
import SigmaModel.Proofs.Obs.Law.BlockKernel

/-!
# Smooth potential and its chart-score bounds

L3322–L3328. The small-jet estimate is used for the same auxiliary
law and does not impose rotation invariance on the scalar test or remainder.
-/

public section

open scoped Matrix

namespace SigmaModel.SpinDivergence

open Bg SpinOutput

private theorem zero_rotWord {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (w : LocWord I n) : rotWord w (0 : (I → Amb n) → ℝ) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [rotWord, ih]
    funext v
    simp [rotDeriv]

/-- Smooth extension of the folded action for arbitrary smooth remainders. -/
theorem level_action_smooth {L n : ℕ} [NeZero L] (K : StepRules) (i : ℕ)
    (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (b σ c₀ a : ℝ)
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (hR : ContDiff ℝ (⊤ : ℕ∞) R)
    (A : ℕ → ℝ) (Fc : FormClass) (c C : ℝ) (P : Lattice → Lattice → ℝ)
    (ε ε' : EdgeCoef) (hO : O.IsRegularStep (K.grid i) A Fc c₀ c C κ P ε ε')
    (_hb : 0 < b) :
    let D := spinLevelLaw L K i O κ b σ c₀ R a
    ∃ U : ((spinAux L (spinRadius a b)).Grp 0 → Amb n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) U ∧ ∀ q, U (ambientConfig q) = D.action q := by
  intro D
  let X := spinAux L (spinRadius a b)
  let T := X.per 0
  let D₀ := spinLevelLaw L K i O κ b σ c₀ (fun _ : spinActionPatch σ 0 → Amb n => 0) a
  have hD₀ : D₀.IsRealization K i A Fc c C κ O P ε ε' 0 1 := by
    apply spinLevelLaw_realization L K i O κ P ε ε' b σ A Fc c₀ c C 1 0 _ a hO
      contDiff_const (fun _ _ => rfl)
    intro w q _ _
    change spinNoise b ^ w.length * |rotWord w (0 : (spinActionPatch σ 0 → Amb n) → ℝ)
      (ambientConfig q)| ≤ _
    rw [zero_rotWord, Pi.zero_apply, abs_zero, mul_zero]
    positivity
  obtain ⟨U₀,hU₀,hU₀eq⟩ := auxiliary_action_smooth D₀ hD₀
  let U := fun p : X.Grp 0 → Amb n =>
    U₀ p + ∑ y : X.Grp 0, R (fun z => p (T.proj (T.lift y + z.1)))
  refine ⟨U, hU₀.add (ContDiff.sum fun _ _ => hR.comp (contDiff_pi.mpr fun _ => by fun_prop)), ?_⟩
  intro q
  rw [show U (ambientConfig q) = U₀ (ambientConfig q) +
    ∑ y : X.Grp 0, R (fun z => q (T.proj (T.lift y + z.1))) from rfl, hU₀eq]
  simp only [D, D₀, spinLevelLaw, spinActionFold, spinActionTranslate, add_zero,
    Finset.sum_add_distrib]
  rfl

/-- The observation cost is continuous in both spin configurations. -/
theorem auxiliary_cost_continuous {L r n : ℕ} [NeZero L] (g : StepGrid) (A : ℕ → ℝ)
    (b : ℝ) (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b) :
    Continuous (fun p : Config ((spinAux L r).Grp 1) n × Config ((spinAux L r).Grp 0) n =>
      -Real.log ((spinAux L r).locTransition (fun _ => g) (fun _ => b) 0 p.2 p.1)) := by
  let X := spinAux L r
  have ha : Continuous (fun p : Config (X.Grp 1) n × Config (X.Grp 0) n =>
      (ambientConfig p.1, ambientConfig p.2)) :=
    (continuous_pi fun y => continuous_subtype_val.comp ((continuous_apply y).comp
      continuous_fst)).prodMk (continuous_pi fun y => continuous_subtype_val.comp
        ((continuous_apply y).comp continuous_snd))
  have h := (LocDerivative.ambientTransition_smooth (n := n) X BlockKernel.proof
    hn hg hb 0).continuous
  have he (p : Config (X.Grp 1) n × Config (X.Grp 0) n) :
      LocDerivative.ambientTransition X g b 0 (ambientConfig p.1, ambientConfig p.2) =
        X.locTransition (fun _ => g) (fun _ => b) 0 p.2 p.1 := by
    classical
    unfold LocDerivative.ambientTransition TorusChain.locTransition
    apply Finset.prod_congr rfl
    intro y _
    apply LocDerivative.blockKernel_congr
    intro k hk
    rfl
  have ht : Continuous (fun p : Config (X.Grp 1) n × Config (X.Grp 0) n =>
      X.locTransition (fun _ => g) (fun _ => b) 0 p.2 p.1) := by
    simpa only [Function.comp_def, he] using h.comp ha
  exact (ht.log fun p => (LocHistoryProof.transition_pos X (fun _ => g)
    (fun _ => b) BlockKernel.proof A hn 0 hg hb p.2 p.1).ne').neg

/-- Freezing the output variables preserves the jet estimate without a dimensional factor. -/
theorem slice_jet {I : Type} [Fintype I] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : (I → ℝ) × E → ℝ) (w : E) (z : I → ℝ) {B : ℝ}
    (h : LiftFlatScore.JetAt 2 W (z,w) B) :
    LiftFlatScore.JetAt 2 (fun x => W (x,w)) z B := by
  let L := ContinuousLinearMap.inl ℝ (I → ℝ) E
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ _ _
  have he : (fun x => (0,w) + L x) = fun x => (x,w) := by
    funext x
    simp [L, ContinuousLinearMap.inl_apply]
  have hz : (0,w) + L z = (z,w) := congrFun he z
  have h' := (show LiftFlatScore.JetAt 2 W ((0,w) + L z) B from hz ▸ h).affine L (0,w)
  rw [max_eq_left hL, one_pow, mul_one] at h'
  have he' : (fun y => W ((0,w) + L y)) = fun y => W (y,w) :=
    funext fun y => congrArg W (congrFun he y)
  rw [he'] at h'
  exact h'

/-- First and second coordinate derivatives are bounded by the ordinary jet. -/
theorem coord_derivatives_of_jet {I : Type} [Fintype I] [DecidableEq I]
    (W : (I → ℝ) → ℝ) (z : I → ℝ) {B : ℝ}
    (h : LiftFlatScore.JetAt 2 W z B) :
    |W z| ≤ B ∧
    (∀ i, |coordDeriv i W z| ≤ B) ∧
    ∀ i j, |coordDeriv j (coordDeriv i W) z| ≤ B := by
  refine ⟨by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.norm_le 0 (by decide),
    fun i => ?_, fun i j => ?_⟩
  · rw [← Real.norm_eq_abs, coordDeriv]
    refine ((fderiv ℝ W z).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, ← norm_iteratedFDeriv_one]
    exact h.norm_le 1 (by decide)
  · let L : ((I → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
    have hd : DifferentiableAt ℝ (fderiv ℝ W) z :=
      (h.smooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    change |fderiv ℝ (L ∘ fderiv ℝ W) z (Pi.single j 1)| ≤ B
    rw [fderiv_comp z L.differentiableAt hd, ContinuousLinearMap.comp_apply,
      L.fderiv, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ W) z (Pi.single j 1)‖ * ‖Pi.single i (1 : ℝ)‖ :=
        (fderiv ℝ (fderiv ℝ W) z (Pi.single j 1)).le_opNorm _
      _ ≤ ‖fderiv ℝ (fderiv ℝ W) z‖ := by
        rw [Pi.norm_single, norm_one, mul_one]
        simpa only [Pi.norm_single, norm_one, mul_one] using
          (fderiv ℝ (fderiv ℝ W) z).le_opNorm (Pi.single j 1)
      _ ≤ B := by
        have he := h.norm_le 2 (by decide)
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at he
        exact he

/-- At a good output the reduced potential bounds the genuine fixed-output
potential and its input score, since the output chart reads back exactly. -/
theorem fixed_output_potential_bounds {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (g : StepGrid) (V : Config ((spinAux L r).Grp 1) n)
    (hg : 0 < spinNoise D.b) (hσ : 0 < D.σ)
    (hpos : ∀ x, 0 < inner ℝ (SpinAuxiliary.pole V : Amb n) (V x : Amb n))
    (hclip : ∀ x, (spinNoise D.b)⁻¹ * ‖project (SpinAuxiliary.pole V) (V x)‖ ≤ D.σ ^ 20)
    (B : ℝ)
    (hjet : ∀ z, LiftFlatScore.JetAt 2 (D.reducedPotential g (SpinAuxiliary.pole V))
      (z, fun i => D.coords V i.1 i.2) B) :
    ∀ z, |D.potential g V z - D.potential g V 0| ≤ B ∧
      (∀ i, |coordDeriv i (D.potential g V) z| ≤ B) ∧
      ∀ i j, |coordDeriv j (coordDeriv i (D.potential g V)) z| ≤ B := by
  let w := fun i : (spinAux L r).Grp 1 × Fin n => D.coords V i.1 i.2
  have he : D.outputAt (SpinAuxiliary.pole V) w = V :=
    outputAt_eq D V rfl hg hσ hpos hclip
  have hred : (fun z => D.reducedPotential g (SpinAuxiliary.pole V) (z,w)) =
      fun z => D.potential g V z - D.potential g V 0 := by
    funext z
    unfold SpinAuxiliary.reducedPotential
    dsimp only
    rw [he]
  have hder : ∀ i, coordDeriv i (fun z => D.potential g V z - D.potential g V 0) =
      coordDeriv i (D.potential g V) := by
    intro i
    funext z
    rw [coordDeriv, fderiv_sub_const]
    rfl
  intro z
  have H := slice_jet (D.reducedPotential g (SpinAuxiliary.pole V)) w z (hjet z)
  rw [hred] at H
  obtain ⟨hv, hd, hh⟩ := coord_derivatives_of_jet _ z H
  simp only [hder] at hd hh
  exact ⟨hv,hd,hh⟩

end SigmaModel.SpinDivergence
