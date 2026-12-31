module

public import SigmaModel.Statements.Exp.Assembly
public import SigmaModel.Defs.Step.Over
public import SigmaModel.Proofs.Exp.LogSmooth.Proof

/-! Smoothness of the restricted low-order selection lists (L1729–L1741, L2008–L2010).
The thresholds use the multipliers and the scale combination of
SigmaModel/Statements/Exp/Assembly.lean in the sigma-model repository. -/

public section

namespace SigmaModel.RawAway

open Bg.Polymer

private theorem selectionBound_mono {n : ℕ} {s : ℝ} :
    IsMonotoneBound (Stepwise true n fun m K r δ _ X =>
      ∃ a, X.selections.HasBounds X.T' X.u' r X.M' K X.big m a ∧
        X.HasSiteBounds m 11 K s δ a) := by
  classical
  intro m m' K K' X₀ hN hm h1 hK h 𝕜 _ G G' _ _ X r δ κ hX hR
  obtain ⟨a, ha, hb⟩ := h 𝕜 G G' X r δ κ hX (hR.mono hK)
  subst hX
  have hb1 : 1 ≤ X.big := hN.big
  have hpow : X.big ^ m ≤ X.big ^ m' := pow_le_pow_right₀ hb1 hm
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hδ : 0 ≤ δ := hR.small.1
  have key : ∀ c : ℝ, 0 ≤ c → K * X.big ^ m * c ≤ K' * X.big ^ m' * c :=
    fun c hc => mul_le_mul_of_nonneg_right
      (mul_le_mul hK hpow (by positivity) (by linarith)) hc
  have hn0 : ∀ (l : StepLabel G G') (c : ℝ) (q : Prop) [Decidable q],
      0 ≤ c → 0 ≤ if q then c * a l else 0 := by
    intro l c q _ hc
    split_ifs
    · exact mul_nonneg hc (ha.nonneg l)
    · exact le_rfl
  refine ⟨a, ha.mono hN.big (by linarith) hK hm, ?_, ?_, ?_, ?_, fun i => ?_⟩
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

/-- Smoothness of every background subseries holds at common step thresholds.
This is the regularity part of the logarithm estimate, at multiplier threshold one. -/
theorem backgroundSmooth (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hB : SelectionBound.Stmt) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hc : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ r _ _ X =>
      ∀ sel, (X.selections.smoothPart X.T' X.u' sel).IsLocal X.T' r X.u' := by
  classical
  obtain ⟨s₁, hs₁, hE⟩ := LogSmoothBounds.proof 0 le_rfl
  choose C₀ N₀ hC₀ hE using hE
  have hn2 : 2 ≤ n := by omega
  have hB' := (hB n Cl s₁ hn hc hs₁).atAccuracy 11
  have h := (hL n Cl hn hc).and hn2 hB' ?_ ?_
  rotate_left
  · intro m m' K K' X₀ _ _ _ hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    exact h 𝕜 G G' X r δ κ hX (hR.mono hK)
  · exact selectionBound_mono
  let C : ℕ → ℝ := fun m => ∑ r ∈ Finset.range 9, C₀ r m
  let N : ℕ → ℕ := fun m => ∑ r ∈ Finset.range 9, N₀ r m
  have hC : ∀ r ≤ 8, ∀ m, C₀ r m ≤ C m := by
    intro r hr m
    exact Finset.single_le_sum (f := fun i => C₀ i m) (fun i _ => zero_le_one.trans (hC₀ i m))
      (Finset.mem_range.2 (by omega))
  have hN : ∀ r ≤ 8, ∀ m, N₀ r m ≤ N m := by
    intro r hr m
    exact Finset.single_le_sum (f := fun i => N₀ i m) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  let D : ℕ → ℕ := fun m => m + N m + 1
  refine h.step hS hn (fun m => 2 * D m) id (fun m K => 4 * C m * K ^ 2)
    (fun _ K => K) (fun _ _ h => h) ?_
  rintro m K X₀ hK hLg ⟨hL, hB⟩ 𝕜 _ G G' _ _ X r δ κ rfl hR sel
  have hLoc := hL 𝕜 G G' X r δ κ rfl hR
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
  have hsite := siteLe_expMult hb hK hX he (D := D m) (by simp only [D]; omega) hy1
  have hsmall : C m * K * X.big ^ N m * (4 * K / X.big ^ D m) ≤ 1 := by
    have h1 : 4 * C m * K ^ 2 ≤ X.big := by
      have h3 := (le_max_right 1 (4 * C m * K ^ 2)).trans hLg.range.1
      have h4 := hLg.one_le_p
      unfold StepData.big
      linarith
    have h3 : X.big ^ (N m + 1) ≤ X.big ^ D m :=
      pow_le_pow_right₀ hX (by simp only [D]; omega)
    rw [mul_div_assoc', div_le_one (by positivity)]
    refine le_trans ?_ h3
    calc C m * K * X.big ^ N m * (4 * K) = X.big ^ N m * (4 * C m * K ^ 2) := by ring
      _ ≤ X.big ^ N m * X.big := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := (pow_succ _ _).symm
  have hr := hR.order
  have hsm : C₀ r m * K * X.big ^ N₀ r m * (4 * K / X.big ^ D m) ≤ 1 := by
    refine le_trans ?_ hsmall
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hC r hr m) (by linarith))
      (pow_le_pow_right₀ hX (hN r hr m)) (by positivity)
      (mul_nonneg (zero_le_one.trans ((hC₀ r m).trans (hC r hr m))) (by linarith))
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
  let t : StepLabel G G' → ℝ := expMult (X.eps * X.big ^ D m) X.eps X.p
  have ht1 : ∀ l, 1 ≤ t l := one_le_expMult hy0 hy1 he he1
  have hreg := hE r m 𝕜 n G' (StepLabel G G') X.selections X.T' X.u' X.M' K X.big
    (4 * K / X.big ^ D m) a t hLoc hu hM1 hMX hK ha ht1 hsite (by positivity) hsm
  have hsel := hreg sel 1 zero_lt_one fun c _ _ =>
    Finset.one_le_prod₀ fun i _ => Finset.one_le_prod₀ fun l _ => ht1 l
  exact ((TermFamily.isRegular_iff _).mp hsel).2.1

end SigmaModel.RawAway

