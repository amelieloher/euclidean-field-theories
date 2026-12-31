module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S18A.HeatBath.Schur
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Lower.Spins

/-!
# The induction over the blocks

Paper `paper/phi44eps.tex`, proof of Proposition 20.1, lines 8767–8778. `block B j` is the block with `r_{-1} = R e^{-jK}`, where `R` is the length `r_{-1}` of the first block `B`, and `trial B j` is the function `F_j`: `F_0 = 0` and
`F_{j+1} = F_j⁺`. `StepBound B C₁ C₂ q` is what Proposition 20.4 gives for one block, with `𝒩⁺ = q 𝒩`.

* `isAdmissible_zero`: `F_0 = 0` is admissible with the bound one, if `C₁` is at least the constant of e.lower.size (line 8769).
* `isAdmissible_trial`: `F_j` is admissible with the bound `q^j`.
* `integral_trial_sq_le`: `E[F_j²] ≤ 4 r_0^α`, if `q ≤ 1` (line 8776). The norms of the functions that are added are at most `r_0^{α/2} e^{-jKα/2}`, and `e^{-Kα/2} ≤ ½`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerExponent

/-- The block with the number `j`: its length `r_0` is `e^{-jK}` times that of `B`. -/
@[expose] noncomputable def block (B : LowerBlock) (j : ℕ) : LowerBlock := { B with r₀ := B.r₀ * Real.exp (-(j * B.K)) }

/-- The functions `F_j` (line 8767). -/
@[expose] noncomputable def trial (B : LowerBlock) : ℕ → B.Fld → ℝ
  | 0 => fun _ => 0
  | j + 1 => (block B j).next (trial B j)

/-- The conclusion of Proposition 20.4 for the block `B`, with `𝒩⁺ = q 𝒩`. -/
@[expose] def StepBound (B : LowerBlock) (C₁ C₂ q : ℝ) : Prop :=
  ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 → B.IsAdmissible C₁ C₂ B.last (B.next F) (q * 𝒩) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
      Integrable (fun ω => B.added F (B.path H ω) ^ 2) P ∧ ∫ ω, B.added F (B.path H ω) ^ 2 ∂P ≤ B.ε * B.r₀ ^ B.α * 𝒩

variable {B : LowerBlock}

theorem block_len (j : ℕ) (t : ℝ) : (block B j).len t = B.len (j * B.K + t) := by
  rw [LowerBlock.len, LowerBlock.len, block, mul_assoc, ← Real.exp_add, neg_add]

theorem block_r_pos (hr : 0 < B.r₀) (j : ℕ) : 0 < (block B j).r₀ := mul_pos hr (Real.exp_pos _)

private theorem block_succ (j : ℕ) : block B (j + 1) = (block B j).nextBlock := by
  have h : B.r₀ * Real.exp (-(((j + 1 : ℕ) : ℝ) * B.K)) = (block B j).len (block B j).K := by
    rw [block_len, LowerBlock.len]
    change _ = B.r₀ * Real.exp (-(j * B.K + B.K))
    push_cast
    ring_nf
  exact congrArg (fun r => ({ B with r₀ := r } : LowerBlock)) h

/-! ### The first function -/

private theorem grad_const (t a : ℝ) (k : B.Fld) (y : TorusSite B.N) : B.grad t (fun _ => a) k y = 0 := by
  rw [LowerBlock.grad, obsGradient, lineDeriv]
  exact deriv_const _ _

private theorem tilde_zero (t : ℝ) (k : B.Fld) : B.tilde t (fun _ => 0) k = zeroWave B.N := by
  funext x
  rw [LowerBlock.tilde, grad_const, add_zero]

private theorem sqGrad_zeroWave : B.sqGrad (zeroWave B.N) = 0 := by
  simp [LowerBlock.sqGrad, sqNorm, torusDiff, zeroWave]

/-- `F_0 = 0` is admissible with the bound one (line 8769). -/
theorem isAdmissible_zero (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {C₁ C₂ : ℝ}
    (hρ : ∀ x, Integrable (fun k => B.ρ (-1) k x) (B.obsLaw (-1)) ∧ ∫ k, B.ρ (-1) k x ∂B.obsLaw (-1) ≤ C₁) : B.IsAdmissible C₁ C₂ (-1) (fun _ => 0) 1 := by
  have hP : IsProbabilityMeasure (B.obsLaw (-1)) := ObsLaws.isProbabilityMeasure_obsLaw hg.1 _ _ _
  have h1 : sqNorm (zeroWave B.N) = 1 := IsingResponse.sqNorm_zeroWave
  have hΞ : 0 ≤ B.Ξ ^ C₂ := Real.rpow_nonneg (Real.rpow_nonneg hε.le _) _
  refine ⟨(LowerIdentity.isTame_const 0).isTrialFunction, one_pos, ?_, ?_, ?_, ?_⟩
  · simp only [tilde_zero, h1, integral_const, probReal_univ, one_smul, le_refl]
  · simp only [tilde_zero]
    rw [integral_finsetSum _ fun x _ => (hρ x).1.mul_const _]
    simp only [integral_mul_const]
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hρ x).2 (sq_nonneg _)).trans_eq ?_
    rw [← Finset.mul_sum, ← sqNorm, h1]
  · simp only [tilde_zero, sqGrad_zeroWave, integral_zero, mul_zero]
    positivity
  · have h2 (x y : TorusSite B.N) (k : B.Fld) : B.grad (-1) (fun k' => B.tilde (-1) (fun _ => 0) k' x) k y = 0 := by
      simp only [tilde_zero, grad_const]
    simp only [h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, integral_zero, mul_one]
    exact (LowerKernel.d_pos hε hε1 hr _).le

/-! ### The induction -/

/-- `F_j` is admissible with the bound `q^j` (line 8771). -/
theorem isAdmissible_trial {C₁ C₂ q : ℝ} (h0 : B.IsAdmissible C₁ C₂ (-1) (fun _ => 0) 1) {J : ℕ} (h : ∀ j < J, StepBound (block B j) C₁ C₂ q) :
    ∀ j ≤ J, (block B j).IsAdmissible C₁ C₂ (-1) (trial B j) (q ^ j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have e : block B 0 = B := by
      have h1 : B.r₀ * Real.exp (-(((0 : ℕ) : ℝ) * B.K)) = B.r₀ := by simp
      exact congrArg (fun r => ({ B with r₀ := r } : LowerBlock)) h1
    have h2 : ∀ r, r = B.r₀ → ({ B with r₀ := r } : LowerBlock).IsAdmissible C₁ C₂ (-1) (fun _ => 0) 1 := by
      rintro r rfl
      exact h0
    rw [pow_zero]
    exact h2 _ (by simp)
  | succ j ih =>
    intro hj
    have h1 := ((h j hj) _ _ (ih (Nat.le_of_succ_le hj))).1
    have h2 := (block B j).isAdmissible_nextBlock_iff.2 h1
    have h3 : ∀ r, r = (block B j).nextBlock.r₀ → ({ B with r₀ := r } : LowerBlock).IsAdmissible C₁ C₂ (-1) (trial B (j + 1)) (q * q ^ j) := by
      rintro r rfl
      exact h2
    rw [pow_succ']
    exact h3 _ (congrArg LowerBlock.r₀ (block_succ j))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- One block increases the norm by at most the norm of the function that is added: conditional means do not increase second moments. -/
private theorem norm_next_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (hch : B.IsChain φ H P) {F : B.Fld → ℝ} (hF : IsTrialFunction F) {M : ℝ}
    (h : Integrable (fun ω => B.added F (B.path H ω) ^ 2) P ∧ ∫ ω, B.added F (B.path H ω) ^ 2 ∂P ≤ M) :
    √(∫ ω, B.next F (H (B.len B.last) ω) ^ 2 ∂P) ≤ √(∫ ω, F (H (B.len (-1)) ω) ^ 2 ∂P) + √M := by
  have hP := hch.isProbabilityMeasure
  obtain ⟨-, -, -, ⟨-, h1, h2⟩, -⟩ := blockIdentity B hε hε1 hg hr F hF Ω P φ H hch
  have hF' := LowerIdentity.isTame_of_isTrialFunction hF
  have h3 : MemLp (fun ω => F (H (B.len (-1)) ω)) 2 P := by
    obtain ⟨_, _, hF1⟩ := id hF'
    exact memLp_obs hε hε1 hg hr hch (-1) hF'.continuous.measurable hF1.growth
  have h4 : MemLp (fun ω => B.added F (B.path H ω)) 2 P := (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 h.1
  exact (Real.sqrt_le_sqrt (condExp_sq_le _ (h3.add h4) h2).2).trans ((sqrt_integral_add_sq_le h3 h4).trans (add_le_add_right (Real.sqrt_le_sqrt h.2) _))

private theorem exp_half {a K : ℝ} (ha : 3 / 2 ≤ a) (hK : 1 ≤ K) : Real.exp (-(K * a / 2)) ≤ 1 / 2 := by
  have h1 : (3 / 4 : ℝ) ≤ K * a / 2 := by nlinarith
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ two_pos (by linarith [Real.exp_le_exp.2 h1])

/-- The norms of the functions `F_j` (line 8776): the sum over the blocks is geometric. -/
theorem integral_trial_sq_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (hch : B.IsChain φ H P) {C₁ C₂ q : ℝ} (hq : q ≤ 1)
    (h0 : B.IsAdmissible C₁ C₂ (-1) (fun _ => 0) 1) {J : ℕ} (h : ∀ j < J, StepBound (block B j) C₁ C₂ q) : ∫ ω, trial B J (H ((block B J).len (-1)) ω) ^ 2 ∂P ≤ 4 * B.r₀ ^ B.α := by
  have hα : 3 / 2 ≤ B.α := (LowerKernel.alpha_bounds hε hε1).1
  have hK : (1 : ℝ) ≤ B.K := by
    have := LowerIdentity.last_nonneg (B := B) hε
    rw [LowerBlock.last] at this
    linarith
  set s : ℕ → ℝ := fun j => √((block B j).r₀ ^ B.α) with hs
  have hs1 (j : ℕ) : s (j + 1) ≤ s j / 2 := by
    have e : (block B (j + 1)).r₀ = (block B j).r₀ * Real.exp (-B.K) := by rw [block_succ]; rfl
    have h1 : s (j + 1) = s j * Real.exp (-(B.K * B.α / 2)) := by
      simp only [hs]
      rw [e, Real.mul_rpow (block_r_pos hr j).le (Real.exp_pos _).le, Real.sqrt_mul (Real.rpow_nonneg (block_r_pos hr j).le _), ← Real.exp_mul, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
      ring_nf
    rw [h1, div_eq_mul_one_div (s j) 2]
    exact mul_le_mul_of_nonneg_left (exp_half hα hK) (Real.sqrt_nonneg _)
  have key : ∀ j ≤ J, √(∫ ω, trial B j (H ((block B j).len (-1)) ω) ^ 2 ∂P) + 2 * s j ≤ 2 * s 0 := by
    intro j
    induction j with
    | zero => intro _; simp [trial]
    | succ j ih =>
      intro hj
      have h1 := isAdmissible_trial h0 h j (Nat.le_of_succ_le hj)
      have hN : q ^ j ≤ 1 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp
        · have h2 := (isAdmissible_trial h0 h 1 (hj0.trans_le (Nat.le_of_succ_le hj))).pos
          rw [pow_one] at h2
          exact pow_le_one₀ h2.le hq
      have h2 := (h j hj _ _ h1).2 Ω P φ H hch
      have h3 : (block B j).ε * (block B j).r₀ ^ (block B j).α * q ^ j ≤ (block B j).r₀ ^ B.α := by
        change B.ε * (block B j).r₀ ^ B.α * q ^ j ≤ _
        have h4 : 0 ≤ (block B j).r₀ ^ B.α := Real.rpow_nonneg (block_r_pos hr j).le _
        have h5 : B.ε * (block B j).r₀ ^ B.α ≤ (block B j).r₀ ^ B.α := mul_le_of_le_one_left h4 (by linarith)
        exact (mul_le_of_le_one_right (mul_nonneg hε.le h4) hN).trans h5
      have h4 := norm_next_le (B := block B j) hε hε1 hg (block_r_pos hr j) hch h1.trial ⟨h2.1, h2.2.trans h3⟩
      have e : (block B (j + 1)).len (-1) = (block B j).len (block B j).last := by
        rw [block_len, block_len]
        congr 1
        change _ = (j : ℝ) * B.K + (B.K - 1)
        push_cast
        ring
      rw [e]
      have h5 := ih (Nat.le_of_succ_le hj)
      have h6 := hs1 j
      change √(∫ ω, (block B j).next (trial B j) (H ((block B j).len (block B j).last) ω) ^ 2 ∂P) + _ ≤ _
      have h7 : √((block B j).r₀ ^ B.α) = s j := rfl
      rw [h7] at h4
      linarith
  have h1 := key J le_rfl
  have h2 : s 0 = √(B.r₀ ^ B.α) := by simp [hs, block]
  have h3 : √(∫ ω, trial B J (H ((block B J).len (-1)) ω) ^ 2 ∂P) ≤ 2 * √(B.r₀ ^ B.α) := by
    have : 0 ≤ s J := Real.sqrt_nonneg _
    linarith
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rw [Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _), mul_pow, Real.sq_sqrt (Real.rpow_nonneg hr.le _)] at h4
  linarith

end Phi44Eps.Proofs.LowerExponent
