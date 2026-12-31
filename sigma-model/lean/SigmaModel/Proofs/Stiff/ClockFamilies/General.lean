module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Statements.Moves.Rules
public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Statements.Compact.Profiles
public import SigmaModel.Proofs.Lift.Chart.Fourier
public import SigmaModel.Proofs.Compact.Truncation.Truncation
public import SigmaModel.Proofs.Compact.Profiles.Truncation

/-!
# General facts used for `ClockFamilies` (P2:L901–904)

Truncation of the cutoff energy for all large radii and all small chord levels, monotonicity of
`IncrementMatch`, `IsQuadratic` and `SparseDefect` in their constants, and two facts on folded
plane kernels. None of them uses the rules of the clock.
-/

public section

open SigmaModel.Compact SigmaModel.Pred

namespace SigmaModel.ClockFamilies

/-- The truncation error of the cutoff energy is small beyond a radius and below a chord level,
both chosen from the level and the rate. P2:L901–904. -/
theorem exists_moveTruncation :
    ∀ T rate : ℝ, 0 < T → 0 < rate → rate < 1 →
    ∃ (r₁ : ℕ) (u₁ : ℝ), 0 < u₁ ∧ ∀ t : Tests, t.Valid → t.T = T → t.rate = rate →
      r₁ ≤ t.rcut → t.ε ≤ u₁ → ∀ n R : ℕ, 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
      MoveTruncation (R := R) (n := n) t := by
  intro T rate hT hrate hrate1
  obtain ⟨C, hC, htr⟩ := CompactTruncation.proof
  obtain ⟨r₁, u₁, hu, hsmall⟩ := CompactTruncationChoice.proof C T rate hC hT hrate hrate1
  refine ⟨r₁, u₁, hu, fun t ht htT htr' hr hε n R hn hR _ q x => ?_⟩
  subst htT htr'
  refine (htr t ht n R hn hR q x).2.trans (le_trans (add_le_add ?_ ?_) hsmall.le)
  · have hsum : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) * Real.exp (-t.rate * j) := by
      have h₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 hrate
      have h₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 hrate
      refine (h₁.add h₀).congr fun j => ?_
      push_cast
      ring
    have hnn : ∀ j : ℕ, 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.exp (-t.rate * j) :=
      fun j => mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
    have htail : ∀ m : ℕ, Summable fun j : ℕ =>
        if m < j then ((j + 1 : ℕ) : ℝ) * Real.exp (-t.rate * j) else 0 := by
      refine fun m => hsum.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      · split <;> first | exact hnn j | exact le_rfl
      · split <;> first | exact le_rfl | exact hnn j
    refine mul_le_mul_of_nonneg_left ((htail _).tsum_le_tsum (fun j => ?_) (htail _)) hC.le
    by_cases h : t.rcut < j
    · rw [ite_eq_left h, ite_eq_left (hr.trans_lt h)]
    · rw [ite_eq_right h]
      split <;> first | exact hnn j | exact le_rfl
  · have hε0 : 0 < t.ε := ht.2.2.2.2.2.2.2.2.2.2.2.1
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (sq_nonneg _))
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [Compact.p])

/-- The constant of an increment match may be increased. -/
theorem match_mono {R R' n : ℕ} [NeZero R] [NeZero R'] {same : Bool} {τ C C' η : ℝ} {s₀ : ℕ}
    {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ} (hC : C ≤ C')
    (hm : IncrementMatch same τ C η s₀ U U') : IncrementMatch same τ C' η s₀ U U' := by
  intro A A' s hs m hsame q₀ q₁ v₀ v₁ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine (hm A A' s hs m hsame q₀ q₁ v₀ v₁ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
    (Real.exp_nonneg _)

/-- The ellipticity constant of a quadratic form may be decreased. -/
theorem quadratic_mono {R : ℕ} [NeZero R] {c c' B rate : ℝ}
    {K : Matrix (Site R R) (Site R R) ℝ} (h : c' ≤ c) (hK : IsQuadratic c B rate K) :
    IsQuadratic c' B rate K := by
  refine ⟨hK.1, hK.2.1, fun f => le_trans ?_ (hK.2.2.1 f), hK.2.2.2⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The sparse defect may be increased. -/
theorem sparse_mono {R : ℕ} [NeZero R] {ε ε' rate : ℝ}
    {K K' : Matrix (Site R R) (Site R R) ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε')
    (hK : SparseDefect ε rate K K') : SparseDefect ε' rate K K' := fun x l hl hlR =>
  (hK x l hl hlR).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε h 2) (Nat.cast_nonneg _))

/-- A folded convolution is invariant under translations of the torus. -/
theorem planeFold_translate {R : ℕ} [NeZero R] (κ : Lattice → ℝ) (v x y : Site R R) :
    planeFold R (convKer κ) (x + v) (y + v) = planeFold R (convKer κ) x y := by
  unfold planeFold
  rw [LiftChartBounds.fold_conv_displacement, LiftChartBounds.fold_conv_displacement,
    add_sub_add_right_eq_sub]

/-- A kernel has no strip discrepancy against itself. -/
theorem stripBound_self {R : ℕ} {L : ℕ} {α A D rate : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (K : Matrix (Site R R) (Site R R) ℝ) : StripBound L α A D rate K K := by
  intro x y
  rw [sub_self, abs_zero]
  unfold stripWeight
  positivity

end SigmaModel.ClockFamilies
