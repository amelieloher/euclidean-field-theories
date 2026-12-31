module

public import SigmaModel.Proofs.Exp.Integral.Decay
public import SigmaModel.Proofs.Exp.Integral.EventIntegral

/-! Integrating the factor bounds in a tested selection, L1553 and L1660–L1675. -/

public section

namespace SigmaModel.ExpIntegral

open Classical MeasureTheory

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

/-- The event for the simultaneous failure of all optional differences in a selection. -/
@[expose] def failureEvent (C : Finset (StepLabel G G')) (V : Config G' n)
    (η : Config (X.fixed (X.selections.support C) (StepOn.patternOf C)) n) :
    Set (X.free (X.selections.support C) (StepOn.patternOf C) × Fin n → ℝ) :=
  {Z | ∀ l ∈ failures C, X.Fails
    ⟨X.selections.support C, StepOn.patternOf C, V,
      X.sample (X.selections.support C) (StepOn.patternOf C) V η Z⟩ l}

private theorem integrand_zero (hu : 0 < X.u) (hW : 0 < X.W) (hK : 0 < X.Kc)
    (C : Finset (StepLabel G G')) (V : Config G' n) (A : G' → Option Lattice)
    (q : Config G n)
    (h : ¬ ∀ l ∈ failures C, X.Fails ⟨X.selections.support C, StepOn.patternOf C, V, q⟩ l) :
    X.integrand (X.selections.support C) C V A q = 0 := by
  push Not at h
  obtain ⟨l, hl, hf⟩ := h
  obtain ⟨hl, hkind⟩ := Finset.mem_filter.mp hl
  unfold StepOn.integrand
  dsimp only
  rw [Finset.prod_eq_zero hl (failure_factor_zero X _ hu hW hK l hkind hf), mul_zero]

private theorem integrand_le (hu : 0 < X.u) (hK : 0 < X.Kc)
    {r : ℕ} {w : TermKind → G' → Finset G' → ℝ} {N : Finset G → Finset (EdgeOf G) → ℝ}
    (hw : ∀ κ, X.KindBound r κ (w κ)) (hw₁ : ∀ κ o P, w κ o P ≤ 1)
    (hN : ∀ P J q, ‖X.K P J q‖ ≤ N P J)
    (C : Finset (StepLabel G G')) (V : Config G' n) (A : G' → Option Lattice)
    (q : Config G n) (hgood : X.GoodOutput C V) (Km : ℝ)
    (hm : let B := X.selections.support C
      |X.marked ⟨B, StepOn.patternOf C, V, q⟩
        ((X.edges B).filter fun e => StepLabel.fineMark e true ∈ C) A| ≤
          Real.exp (-X.p^2/Km * (StepOn.patternOf C).card)) :
    ‖X.integrand (X.selections.support C) C V A q‖ ≤
      Real.exp (-X.p^2/Km * (StepOn.patternOf C).card) *
        ∏ l ∈ C, amplitude w N l := by
  unfold StepOn.integrand
  dsimp only
  rw [norm_mul, RCLike.norm_ofReal, norm_prod]
  apply mul_le_mul hm _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro l hl
  exact factor_le X _ hw hw₁ hN (mul_pos hK hu) l (support_subset X hl) (hgood l hl)

theorem member_value [NeZero n] (hu : 0 < X.u) (hu' : 0 < X.u')
    (hW : 0 < X.W) (hKc : 0 < X.Kc)
    {r : ℕ} {w : TermKind → G' → Finset G' → ℝ} {N : Finset G → Finset (EdgeOf G) → ℝ}
    (hw : ∀ κ, X.KindBound r κ (w κ)) (hw₁ : ∀ κ o P, w κ o P ≤ 1)
    (hN : ∀ P J, 0 ≤ N P J) (hNK : ∀ P J q, ‖X.K P J q‖ ≤ N P J)
    (C : Finset (StepLabel G G')) (V : Config G' n) (hV : X.selections.test X.T' X.u' V C)
    (Km Kf : ℝ) (hKf : 1 ≤ Kf)
    (hmarked : ∀ s act A, (∀ Y k, A Y = some k → k ∈ X.g.block) → X.IsPlaced s →
      X.IsGoodAtMarks s →
      (hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) →
        |X.marked s act A| ≤ Real.exp (-X.p ^ 2 / Km * s.m.card))
    (hfail : ∀ η, let B := X.selections.support C
      let m := StepOn.patternOf C
      MeasurableSet (failureEvent X C V η) ∧
        X.noise n B m (failureEvent X C V η) ≤
          ENNReal.ofReal (Kf * Real.exp (-X.p^2/Kf * (failures C).card))) :
    let B := X.selections.support C
    let m := StepOn.patternOf C
    ‖X.selections.weight C V‖ ≤ Kf *
      ((Fintype.card (X.drawn B m → Option X.g.block) : ℝ) *
      Real.exp (-X.p^2/Km * m.card) * Real.exp (-X.p^2/Kf * (failures C).card) *
      ∏ l ∈ C, amplitude w N l) := by
  intro B m
  let D := Real.exp (-X.p^2/Km * m.card) * ∏ l ∈ C, amplitude w N l
  let P := Kf * Real.exp (-X.p^2/Kf * (failures C).card)
  have hD : 0 ≤ D := mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun l _ =>
    amplitude_nonneg (fun k => (hw k).nonneg) hN l)
  have hP : 0 ≤ P := mul_nonneg (zero_le_one.trans hKf) (Real.exp_nonneg _)
  have hg := X.goodOutput_of_test hu' hV
  have hinner (σ : X.drawn B m → Option X.g.block) (η : Config (X.fixed B m) n) :
      ‖∫ Z, X.integrand B C V (X.choice B m σ) (X.sample B m V η Z)
        ∂X.noise n B m‖ ≤ D * P := by
    obtain ⟨he, hp⟩ := hfail η
    apply norm_integral_le_event (X.noise n B m) (failureEvent X C V η) he _ D P hD hP
      _ _ hp
    · intro Z
      let q := X.sample B m V η Z
      obtain ⟨hpl, hgood, htest, _⟩ := tested_state X hV hu' q
      have hm := hmarked ⟨B, m, V, q⟩
        ((X.edges B).filter fun e => StepLabel.fineMark e true ∈ C) (X.choice B m σ)
        (choice_mem X B m σ) hpl hgood (fun _ => htest)
      exact integrand_le X hu hKc hw hw₁ hNK C V _ q hg Km hm
    · intro Z hZ
      exact integrand_zero X hu hW hKc C V _ _ hZ
  have houter (σ : X.drawn B m → Option X.g.block) :
      ‖∫ η, ∫ Z, X.integrand B C V (X.choice B m σ) (X.sample B m V η Z)
        ∂X.noise n B m ∂productUnif (X.fixed B m) n‖ ≤ D * P := by
    let : IsProbabilityMeasure (sphUnif n) :=
      isProbabilityMeasure_sphUnif (Nat.pos_of_ne_zero (NeZero.ne n))
    let : IsProbabilityMeasure (productUnif (X.fixed B m) n) := by
      unfold productUnif
      infer_instance
    simpa using norm_integral_le_of_norm_le_const
      (μ := productUnif (X.fixed B m) n) (Filter.Eventually.of_forall (hinner σ))
  change ‖X.weightIn B C V‖ ≤ _
  rw [X.weightIn_of_test hu' hV]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : X.drawn B m → Option X.g.block, D * P :=
      Finset.sum_le_sum fun σ _ => houter σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [D, P]; ring

end SigmaModel.ExpIntegral
