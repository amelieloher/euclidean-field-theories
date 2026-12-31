module

public import SigmaModel.Statements.Exp.Assembly

/-! Uniform absolute log majorants on regular steps, used at L7062–L7071. -/

public section

namespace SigmaModel.CountRawTail

/-- A uniform log estimate at a specified derivative order, with absolute budget at most one.
Use the same site multipliers as in the assembly of p.exp.log, and then discard them. -/
theorem logEstimate_uniform {n : ℕ} {Cl : StepClass} {s : ℝ}
    {R : ∀ {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G],
      Selections 𝕜 n G Λ → Periods G → ℝ → ℕ → ℕ → ℝ → (Λ → ℝ) → Prop}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) (r₀ : ℕ)
    (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt)
    (hLog : LogEstimate s R) :
    ForDiskSteps n Cl fun m K r _ _ X => r = r₀ →
      0 < X.u' ∧ X.selections.IsLocal X.T' X.u' ∧
      (∃ a, X.selections.HasBounds X.T' X.u' r X.M' K X.big m a) ∧
      ∃ B : ℝ, B ≤ 1 ∧ R X.selections X.T' X.u' r X.M' B (fun _ => 1) := by
  classical
  obtain ⟨s₁, hs₁, hLog⟩ := hLog
  choose C N hC hLog using hLog
  have h2 : 2 ≤ n := by omega
  have hB' := (hB n Cl s₁ hn hCl (hs.trans hs₁)).atAccuracy 11
  have h := (hL n Cl hn hCl).and h2 hB' ?_ ?_
  rotate_left
  · intro m m' K K' X₀ _ _ _ hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    exact h 𝕜 G G' X r δ κ hX (hR.mono hK)
  · intro m m' K K' X₀ hN hm h1 hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    obtain ⟨a, ha, hb⟩ := h 𝕜 G G' X r δ κ hX (hR.mono hK)
    subst hX
    have hb1 : 1 ≤ X.big := hN.big
    have hpow : X.big ^ m ≤ X.big ^ m' := pow_le_pow_right₀ hb1 hm
    have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
    have hδ : 0 ≤ δ := hR.small.1
    have key : ∀ c : ℝ, 0 ≤ c → K * X.big ^ m * c ≤ K' * X.big ^ m' * c := fun c hc =>
      mul_le_mul_of_nonneg_right (mul_le_mul hK hpow (by positivity) (by linarith)) hc
    have hn0 : ∀ (l : StepLabel G G') (c : ℝ) (q : Prop) [Decidable q], 0 ≤ c →
        0 ≤ if q then c * a l else 0 := fun l c q _ hc => by
      split_ifs
      · exact mul_nonneg hc (ha.nonneg l)
      · exact le_rfl
    refine ⟨a, ha.mono hb1 (by linarith) hK hm, ?_, ?_, ?_, ?_, fun i => ?_⟩
    · exact hb.two.mono le_rfl (fun _ => le_rfl)
        (fun l => by simpa using hn0 l 1 _ zero_le_one) (key _ (by positivity))
    · exact hb.four.mono le_rfl (fun _ => le_rfl)
        (fun l => by simpa using hn0 l 1 _ zero_le_one) (key _ (by positivity))
    · exact hb.six.mono le_rfl (fun _ => le_rfl)
        (fun l => by simpa using hn0 l 1 _ zero_le_one) (key _ (by positivity))
    · exact hb.exceptional.mono le_rfl (fun _ => le_rfl)
        (fun l => hn0 l _ _ (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right hK (by positivity))
    · exact (hb.smooth i).mono le_rfl (fun _ => le_rfl)
        (fun l => by simpa using hn0 l 1 _ zero_le_one) (key _ (by positivity))
  let D (m : ℕ) := m + N r₀ m + 1
  refine h.step hS hn (fun m => 2 * D m) (fun m => m) (fun m K => 4 * C r₀ m * K ^ 2)
    (fun _ K => K) (fun _ _ h => h) ?_
  rintro m K X₀ hK hLg ⟨hL, hB⟩ 𝕜 _ G G' _ _ X r δ κ rfl hR hr
  subst r
  have hl := hL 𝕜 G G' X r₀ δ κ rfl hR
  obtain ⟨a, ha, hb⟩ := hB 𝕜 G G' X r₀ δ κ rfl hR
  have hX := hLg.normal.big
  have he : 0 < X.eps := by
    unfold StepData.eps
    exact inv_pos.2 (Real.sqrt_pos.2 (zero_lt_one.trans_le hLg.normal.strength))
  have he1 : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hLg.normal.strength)
  have hy2 : X.eps * X.big ^ (2 * D m) ≤ 1 := by
    refine le_trans ?_ hLg.small
    rw [mul_assoc, mul_comm X.eps]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hyD : X.big ^ D m ≤ X.big ^ (2 * D m) := pow_le_pow_right₀ hX (by omega)
  have hy1 : X.eps * X.big ^ D m ≤ 1 := (mul_le_mul_of_nonneg_left hyD he.le).trans hy2
  have hy0 : 0 < X.eps * X.big ^ D m := by positivity
  have hsite := siteLe_expMult hb hK hX he (D := D m) (by dsimp [D]; omega) hy1
  have ht1 := one_le_expMult (G := G) (G' := G') (p := X.p) hy0 hy1 he he1
  have hsite' : SiteLe X.T' X.M' s₁ X.supp (fun l => 1 * a l) (4 * K / X.big ^ D m) :=
    hsite.mono le_rfl (fun l => mul_le_mul_of_nonneg_right (ht1 l) (ha.nonneg l))
      (fun l => mul_nonneg (zero_le_one.trans (ht1 l)) (ha.nonneg l)) le_rfl
  have hsmall : C r₀ m * K * X.big ^ N r₀ m * (4 * K / X.big ^ D m) ≤ 1 := by
    have h1 : 4 * C r₀ m * K ^ 2 ≤ X.big := by
      have h3 := (le_max_right 1 (4 * C r₀ m * K ^ 2)).trans hLg.range.1
      have h4 := hLg.one_le_p
      unfold StepData.big
      linarith
    have h3 : X.big ^ (N r₀ m + 1) ≤ X.big ^ D m :=
      pow_le_pow_right₀ hX (by dsimp [D]; omega)
    rw [mul_div_assoc', div_le_one (by positivity)]
    calc C r₀ m * K * X.big ^ N r₀ m * (4 * K) =
        X.big ^ N r₀ m * (4 * C r₀ m * K ^ 2) := by ring
      _ ≤ X.big ^ N r₀ m * X.big := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := (pow_succ _ _).symm
      _ ≤ _ := h3
  have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  have hM1 : 1 ≤ X.M' := by
    have h3 := (le_max_left 1 (4 * C r₀ m * K ^ 2)).trans hLg.range.2
    exact_mod_cast h3
  have hMX : (X.M' : ℝ) ≤ X.big := by
    have h3 : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hLg.ratioM.1
    have h4 := hLg.one_le_p
    unfold StepData.big
    linarith
  have : Countable G := X.T.countable
  have : Countable G' := X.T'.countable
  have : Countable (StepLabel G G') := inferInstance
  refine ⟨hu, hl, ⟨a, ha⟩, _, hsmall, ?_⟩
  exact hLog r₀ m 𝕜 n G' (StepLabel G G') X.selections X.T' X.u' X.M' K
    X.big (4 * K / X.big ^ D m) a (fun _ => 1) hl hu hM1 hMX hK ha
    (fun _ => le_rfl) hsite' (by positivity) hsmall

end SigmaModel.CountRawTail

