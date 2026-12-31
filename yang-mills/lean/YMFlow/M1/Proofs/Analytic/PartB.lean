module

public import YMFlow.M1.Proofs.Analytic.Trig
public import YMFlow.M1.Proofs.Analytic.Sigma
public import YMFlow.M1.Proofs.Analytic.Holo
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus01

/-!
# Part (b) of Statement 4.11 (helper of Analytic)

On `Δ_1`: `|σ_{ℓ,0}(w) - 1| ≤ |w|²/4`, products of numbers close to `1`, and
`|ℓ²·4 sin²(w/2ℓ) - w²| ≤ |w|⁴/8`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- The bound `5/4` on `|σ_{ℓ,0}|` on `Δ_1`. -/
def Bq : ℝ := 5 / 4

theorem one_le_Bq : 1 ≤ Bq := by norm_num [Bq]

theorem sig_b {b : ℕ} (hb : Odd b) (m : ℕ) {k : Dir → ℂ} (hk : ‖k‖ ≤ 1) (α : Dir) :
    ‖sigmaA (b ^ m) 0 (k α)‖ ≤ Bq ∧ ‖sigmaA (b ^ m) 0 (k α) - 1‖ ≤ ‖k‖ ^ 2 / 4 := by
  obtain ⟨h, hh⟩ := Lib.Torus.odd_half (hb.pow (n := m))
  have hα : ‖k α‖ ≤ ‖k‖ := norm_le_pi_norm k α
  have h1 : ‖sigmaA (b ^ m) 0 (k α) - 1‖ ≤ ‖k‖ ^ 2 / 4 := by
    rw [hh]
    refine (sigma0_sub_one h (k α) (by linarith)).trans ?_
    have := norm_nonneg (k α)
    gcongr
  refine ⟨?_, h1⟩
  have h2 : ‖sigmaA (b ^ m) 0 (k α)‖ ≤ ‖sigmaA (b ^ m) 0 (k α) - 1‖ + 1 := by
    have := norm_add_le (sigmaA (b ^ m) 0 (k α) - 1) 1
    simpa using this
  have : ‖k‖ ^ 2 ≤ 1 := by have := norm_nonneg k; nlinarith
  unfold Bq; linarith

/-- The constant for `ŵ_m(k_0)`. -/
def Xw (r : ℕ) : ℝ := 4 * (Bq ^ r) ^ 4 * (r * Bq ^ r)

theorem Xw_nonneg (r : ℕ) : 0 ≤ Xw r := by unfold Xw Bq; positivity

theorem what0_b {b : ℕ} (hb : Odd b) (r m : ℕ) {k : Dir → ℂ} (hk : ‖k‖ ≤ 1) :
    ‖what0 b r m k - 1‖ ≤ Xw r * (‖k‖ ^ 2 / 4) := by
  have he : 0 ≤ ‖k‖ ^ 2 / 4 := by positivity
  have hp : ∀ α ∈ (Finset.univ : Finset Dir), ‖sigmaA (b ^ m) 0 (k α) ^ r‖ ≤ Bq ^ r ∧
      ‖sigmaA (b ^ m) 0 (k α) ^ r - 1‖ ≤ r * Bq ^ r * (‖k‖ ^ 2 / 4) := fun α _ =>
    norm_pow_sub_one _ r one_le_Bq he (sig_b hb m hk α).1 (sig_b hb m hk α).2
  have := (norm_prod_sub_one Finset.univ (fun α => sigmaA (b ^ m) 0 (k α) ^ r)
    (one_le_pow₀ one_le_Bq) (by have := Bq ^ r; unfold Bq; positivity)
    (fun α hα => (hp α hα).1) (fun α hα => (hp α hα).2)).2
  rw [Lib.Misc.card_dir] at this
  unfold what0 Xw
  refine this.trans (le_of_eq ?_)
  push_cast; ring

/-- The constant for `ℓ_m² t_{m,0}`. -/
def Xt (r : ℕ) : ℝ :=
  Bq ^ 2 * (4 * (Bq ^ (2 * r)) ^ 4 * (((2 * r : ℕ) : ℝ) * Bq ^ (2 * r))) + 2 * Bq ^ 2

theorem Xt_nonneg (r : ℕ) : 0 ≤ Xt r := by unfold Xt Bq; positivity

theorem ellC_ne {b : ℕ} (hb : Odd b) (m : ℕ) : ellC b m ≠ 0 := by
  have : b ≠ 0 := by rintro rfl; simp at hb
  unfold ellC; exact_mod_cast pow_ne_zero m this

theorem tjz_b {b : ℕ} (hb : Odd b) (r m : ℕ) {k : Dir → ℂ} (hk : ‖k‖ ≤ 1) :
    mnorm (ellC b m ^ 2 • tjz b r m 0 k - 1) ≤ Xt r * (‖k‖ ^ 2 / 4) := by
  have he : 0 ≤ ‖k‖ ^ 2 / 4 := by positivity
  have hX := Xt_nonneg r
  refine Lib.Misc.mnorm_le (by positivity) fun i j => ?_
  have hl := ellC_ne hb m
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, tjz, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, smul_eq_mul, Pi.zero_apply]
    have e : ellC b m ^ 2 * ((ellC b m)⁻¹ ^ 2 * sigmaA (b ^ m) 0 (k i) ^ 2 *
        ∏ α, sigmaA (b ^ m) 0 (k α) ^ (2 * r)) =
        sigmaA (b ^ m) 0 (k i) ^ 2 * ∏ α, sigmaA (b ^ m) 0 (k α) ^ (2 * r) := by
      field_simp
    rw [e]
    refine (norm_mul_sub_one _ _).trans ?_
    obtain ⟨ha, ha1⟩ := norm_pow_sub_one _ 2 one_le_Bq he (sig_b hb m hk i).1 (sig_b hb m hk i).2
    have hp : ∀ α ∈ (Finset.univ : Finset Dir), ‖sigmaA (b ^ m) 0 (k α) ^ (2 * r)‖ ≤
        Bq ^ (2 * r) ∧ ‖sigmaA (b ^ m) 0 (k α) ^ (2 * r) - 1‖ ≤
          ((2 * r : ℕ) : ℝ) * Bq ^ (2 * r) * (‖k‖ ^ 2 / 4) := fun α _ =>
      norm_pow_sub_one _ (2 * r) one_le_Bq he (sig_b hb m hk α).1 (sig_b hb m hk α).2
    have hb2 := (norm_prod_sub_one Finset.univ (fun α => sigmaA (b ^ m) 0 (k α) ^ (2 * r))
      (one_le_pow₀ one_le_Bq) (by unfold Bq; positivity)
      (fun α hα => (hp α hα).1) (fun α hα => (hp α hα).2)).2
    rw [Lib.Misc.card_dir] at hb2
    have hB2 : 0 ≤ Bq ^ 2 := by unfold Bq; positivity
    calc _ ≤ Bq ^ 2 * (((4 : ℕ) : ℝ) * (Bq ^ (2 * r)) ^ 4 *
            (((2 * r : ℕ) : ℝ) * Bq ^ (2 * r) * (‖k‖ ^ 2 / 4))) +
          ((2 : ℕ) : ℝ) * Bq ^ 2 * (‖k‖ ^ 2 / 4) :=
          add_le_add (mul_le_mul ha hb2 (norm_nonneg _) hB2) ha1
      _ = Xt r * (‖k‖ ^ 2 / 4) := by unfold Xt; push_cast; ring
  · simp [Matrix.sub_apply, tjz, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    positivity

theorem Pm_eq (b m : ℕ) (k : Dir → ℂ) : Pm b m k =
    ∑ i, ((((b ^ m : ℕ) : ℝ)) : ℂ) ^ 2 *
      (4 * Complex.sin (k i / (2 * ((((b ^ m : ℕ) : ℝ)) : ℂ))) ^ 2) := by
  unfold Pm Dz ellC; rw [Finset.mul_sum]; simp

theorem Pm_b {b : ℕ} (hb : Odd b) (m : ℕ) {k : Dir → ℂ} (hk : ‖k‖ ≤ 1) :
    ‖Pm b m k - qform k‖ ≤ ‖k‖ ^ 4 / 2 ∧ ‖Pm b m k‖ ≤ 5 * ‖k‖ ^ 2 := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hL : (1 : ℝ) ≤ ((b ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero m hb0)
  have h1 : ‖Pm b m k - qform k‖ ≤ ‖k‖ ^ 4 / 2 := by
    rw [Pm_eq, qform, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _i : Dir, ‖k‖ ^ 4 / 8 := Finset.sum_le_sum fun i _ =>
          (four_ell_sin_sq _ hL (k i) ((norm_le_pi_norm k i).trans hk)).trans
            (by have := norm_le_pi_norm k i; have := norm_nonneg (k i); gcongr)
      _ = ‖k‖ ^ 4 / 2 := by rw [Finset.sum_const, Lib.Misc.card_dir]; ring
  refine ⟨h1, ?_⟩
  have hq : ‖qform k‖ ≤ 4 * ‖k‖ ^ 2 := by
    unfold qform
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _i : Dir, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [norm_pow]; have := norm_le_pi_norm k i; have := norm_nonneg (k i); gcongr
      _ = 4 * ‖k‖ ^ 2 := by rw [Finset.sum_const, Lib.Misc.card_dir]; ring
  have h3 : ‖Pm b m k‖ ≤ ‖Pm b m k - qform k‖ + ‖qform k‖ := norm_le_norm_sub_add _ _
  have hk0 := norm_nonneg k
  have : ‖k‖ ^ 4 ≤ ‖k‖ ^ 2 := by
    have : ‖k‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖k‖]
  calc ‖Pm b m k‖ ≤ ‖k‖ ^ 4 / 2 + 4 * ‖k‖ ^ 2 := h3.trans (add_le_add h1 hq)
    _ ≤ 5 * ‖k‖ ^ 2 := by nlinarith [sq_nonneg ‖k‖]

/-- The constant of (b). -/
def CB (r : ℕ) : ℝ := Xt r / 4 + Xw r / 4 + 5

theorem partB {b : ℕ} (hb : Odd b) (r m : ℕ) {C : ℝ} (hC : CB r ≤ C) :
    _root_.YMFlow.Analytic.HoloOn (fun k => ellC b m ^ 2 • tjz b r m 0 k) (DeltaR 1) ∧
    DifferentiableOn ℂ (what0 b r m) (DeltaR 1) ∧ DifferentiableOn ℂ (Pm b m) (DeltaR 1) ∧
    (∀ k ∈ DeltaR 1, mnorm (ellC b m ^ 2 • tjz b r m 0 k - 1) ≤ C * ‖k‖ ^ 2 ∧
      ‖what0 b r m k - 1‖ ≤ C * ‖k‖ ^ 2 ∧ ‖Pm b m k‖ ≤ C * ‖k‖ ^ 2 ∧
      ‖Pm b m k - qform k‖ ≤ C * ‖k‖ ^ 4) := by
  have ht := Xt_nonneg r
  have hw := Xw_nonneg r
  refine ⟨holoOn_of_holoAt fun k _ => HoloAt.smul (differentiableAt_const _) (holoAt_tjz _ _ _ _),
    (differentiable_what0 b r m).differentiableOn, (Lib.Misc.differentiable_Pm b m).differentiableOn,
    fun k hk => ?_⟩
  have hk1 : ‖k‖ ≤ 1 := le_of_lt hk
  have h2 : 0 ≤ ‖k‖ ^ 2 := by positivity
  have h4 : 0 ≤ ‖k‖ ^ 4 := by positivity
  obtain ⟨p1, p2⟩ := Pm_b hb m hk1
  refine ⟨(tjz_b hb r m hk1).trans ?_, (what0_b hb r m hk1).trans ?_, p2.trans ?_, p1.trans ?_⟩
  · have : Xt r / 4 ≤ C := by unfold CB at hC; linarith
    nlinarith
  · have : Xw r / 4 ≤ C := by unfold CB at hC; linarith
    nlinarith
  · have : 5 ≤ C := by unfold CB at hC; linarith
    nlinarith
  · have : 5 ≤ C := by unfold CB at hC; linarith
    nlinarith

end YMFlow.M1.Analytic
