module

public import SigmaModel.Statements.Exp.Assembly
public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Proofs.Exp.LogSmooth.Proof

/-! The order-two smooth-family budget, retaining the multiplier removed in the
proof of p.exp.log at L1722–L1741. Adapted from sigma-model,
`SigmaModel/Statements/Exp/Assembly.lean`. -/

public section

namespace SigmaModel.ChangeBudget

open Classical Bg.Polymer

private theorem square_budget (e x K : ℝ) (d : ℕ) (hx : 0 ≤ x) (hK : 1 ≤ K) :
    ((e * x^d)⁻¹ ^ 2)⁻¹ ≤ K * e^2 * x^(2*d) := by
  rw [← inv_pow, inv_inv, mul_pow, ← pow_mul, Nat.mul_comm d 2, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hK

/-- The raw background terms have their original order-two bound with a polynomial cost. -/
theorem sharp_log_of (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hB : SelectionBound.Stmt) (n : ℕ) (Cl : StepClass)
    (s : ℝ) (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ForDiskSteps n Cl fun m K r _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' s (K * X.eps^2 * X.big^m) := by
  obtain ⟨sE, hsE, hE⟩ := LogSmoothBounds.proof s hs
  choose CE NE hCE hE using hE
  have h2 : 2 ≤ n := by omega
  have hB' := (hB n Cl sE hn hCl (hs.trans hsE)).atAccuracy 11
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
    · exact hb.two.mono le_rfl (fun _ => le_rfl) (fun l => by simpa using hn0 l 1 _ zero_le_one)
        (key _ (by positivity))
    · exact hb.four.mono le_rfl (fun _ => le_rfl) (fun l => by simpa using hn0 l 1 _ zero_le_one)
        (key _ (by positivity))
    · exact hb.six.mono le_rfl (fun _ => le_rfl) (fun l => by simpa using hn0 l 1 _ zero_le_one)
        (key _ (by positivity))
    · exact hb.exceptional.mono le_rfl (fun _ => le_rfl) (fun l => hn0 l _ _ (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right hK (by positivity))
    · exact (hb.smooth i).mono le_rfl (fun _ => le_rfl)
        (fun l => by simpa using hn0 l 1 _ zero_le_one) (key _ (by positivity))
  let C : ℕ → ℝ := fun m => ∑ r ∈ Finset.range 9, CE r m
  let N : ℕ → ℕ := fun m => ∑ r ∈ Finset.range 9, NE r m
  have hC : ∀ r ≤ 8, ∀ m, CE r m ≤ C m := by
    intro r hr m
    exact Finset.single_le_sum (f := fun i => CE i m)
      (fun i _ => zero_le_one.trans (hCE i m)) (Finset.mem_range.2 (by omega))
  have hNN : ∀ r ≤ 8, ∀ m, NE r m ≤ N m := by
    intro r hr m
    exact Finset.single_le_sum (f := fun i => NE i m)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  let D : ℕ → ℕ := fun m => m + N m + 1
  refine h.step hS hn (fun m => 2 * D m) (fun m => 2 * D m) (fun m K => 4 * C m * K ^ 2)
    (fun _ K => K) (fun _ _ h => h) ?_
  rintro m K X₀ hK hLg ⟨hL, hB⟩ 𝕜 _ G G' _ _ X r δ κ rfl hR
  have hL := hL 𝕜 G G' X r δ κ rfl hR
  obtain ⟨a, ha, hb⟩ := hB 𝕜 G G' X r δ κ rfl hR
  have hX : 1 ≤ X.big := hLg.normal.big
  have hb1 : 1 ≤ X.b := hLg.normal.strength
  have he : 0 < X.eps := by unfold StepData.eps; positivity
  have he1 : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hb1)
  have hy2 : X.eps * X.big ^ (2 * D m) ≤ 1 := by
    refine le_trans ?_ hLg.small
    rw [mul_assoc, mul_comm X.eps]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hyD : X.big ^ D m ≤ X.big ^ (2 * D m) := pow_le_pow_right₀ hX (by omega)
  have hy1 : X.eps * X.big ^ D m ≤ 1 := (mul_le_mul_of_nonneg_left hyD he.le).trans hy2
  have hy0 : 0 < X.eps * X.big ^ D m := by positivity
  have hey : X.eps ≤ X.eps * X.big ^ D m := le_mul_of_one_le_right he.le (one_le_pow₀ hX)
  have hsite := siteLe_expMult hb hK hX he (D := D m) (by simp only [D]; omega) hy1
  -- smallness
  have hsmall : C m * K * X.big ^ N m * (4 * K / X.big ^ D m) ≤ 1 := by
    have h1 : 4 * C m * K ^ 2 ≤ X.big := by
      have h3 := (le_max_right 1 (4 * C m * K ^ 2)).trans hLg.range.1
      have h4 := hLg.one_le_p
      unfold StepData.big
      linarith
    have h3 : X.big ^ (N m + 1) ≤ X.big ^ D m := pow_le_pow_right₀ hX (by simp only [D]; omega)
    have h4 : 0 < X.big ^ D m := by positivity
    rw [mul_div_assoc', div_le_one h4]
    refine le_trans ?_ h3
    calc C m * K * X.big ^ N m * (4 * K) = X.big ^ N m * (4 * C m * K ^ 2) := by ring
      _ ≤ X.big ^ N m * X.big := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := (pow_succ _ _).symm
  have hr := hR.order
  have hε : 0 ≤ 4 * K / X.big ^ D m := by positivity
  have hC1 : 1 ≤ C m := (hCE 0 m).trans (hC 0 (by norm_num) m)
  have hsm : ∀ c : ℝ, ∀ N' : ℕ, 1 ≤ c → c ≤ C m → N' ≤ N m →
      c * K * X.big ^ N' * (4 * K / X.big ^ D m) ≤ 1 := by
    intro c N' h0 h1 h3
    refine le_trans ?_ hsmall
    refine mul_le_mul_of_nonneg_right ?_ hε
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith)) (pow_le_pow_right₀ hX h3)
      (by positivity) (by positivity)
  have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  have hM1 : 1 ≤ X.M' := by
    have h3 := (le_max_left 1 (4 * C m * K ^ 2)).trans hLg.range.2
    exact_mod_cast h3
  have hMX : (X.M' : ℝ) ≤ X.big := by
    have h3 : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hLg.ratioM.1
    have h4 := hLg.one_le_p
    unfold StepData.big
    linarith
  have : Countable G := X.T.countable
  have : Countable G' := X.T'.countable
  set t : StepLabel G G' → ℝ := expMult (X.eps * X.big ^ D m) X.eps X.p with ht
  have ht1 : ∀ l, 1 ≤ t l := one_le_expMult hy0 hy1 he he1
  have hsmooth := hE r m 𝕜 n G' (StepLabel G G') X.selections X.T' X.u' X.M' K
    X.big (4 * K / X.big ^ D m) a t hL hu hM1 hMX hK ha ht1 hsite hε
    (hsm _ _ (hCE r m) (hC r hr m) (hNN r hr m))
  have hamp : ∀ θ : ℝ, 0 < θ →
      CE r m * K * X.big ^ NE r m * (4 * K / X.big ^ D m) / θ ≤ θ⁻¹ := by
    intro θ hθ
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (hsm _ _ (hCE r m) (hC r hr m) (hNN r hr m))
  have hprod : ∀ c : Tuple (Finset (StepLabel G G')), ∏ i, ∏ l ∈ c.2 i, t l =
      ∏ x ∈ Finset.univ.sigma c.2, t x.2 := fun c => by
    rw [Finset.prod_sigma]
  refine (hsmooth (fun _ => True) ((X.eps * X.big ^ D m)⁻¹ ^ 2) (by positivity) ?_).mono ?_
  · intro c hc _
    obtain ⟨⟨l, hl⟩⟩ : Nonempty _ := (hc 0).1.nonempty
    rw [hprod, ← Finset.mul_prod_erase _ _
      (show (⟨0, l⟩ : Σ _ : Fin (c.1 + 1), StepLabel G G') ∈ Finset.univ.sigma c.2 by
        simpa using hl)]
    exact (sq_le_expMult hy0 hy1 he he1 hey l).trans (le_mul_of_one_le_right
      (zero_le_one.trans (ht1 l)) (Finset.one_le_prod₀ fun x _ => ht1 _))
  · exact (hamp _ (by positivity)).trans (square_budget X.eps X.big K (D m)
      (zero_le_one.trans hX) hK)

end SigmaModel.ChangeBudget


