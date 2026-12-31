module

public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The expansion of moments about the Gaussian, for `GaussianFreeEnergy` (P2:L2717–2727)

A law which satisfies the integration by parts of the potential `S₀ + t S₂ + t² S₄` up to an
error `t³` has the moments of the Gaussian up to `O(t)`, and those of the first order
expression up to `O(t²)`. The constants see only the coefficient sums of the derivatives.
-/

public section

open Finset MvPolynomial MeasureTheory SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel.GaussianFreeEnergy

/-- The data of the integration by parts recursion. -/
structure Setting (E : Type) [Fintype E] [DecidableEq E] (Λ : ℝ) where
  μ : Measure (E → ℝ)
  γ : Measure (E → ℝ)
  probμ : IsProbabilityMeasure μ
  probγ : IsProbabilityMeasure γ
  allμ : ∀ c (s : ℝ≥0), MemLp (fun y => y c) s μ
  allγ : ∀ c (s : ℝ≥0), MemLp (fun y => y c) s γ
  C : Matrix E E ℝ
  row : ∀ i, ∑ j, |C i j| ≤ Λ
  t : ℝ
  t0 : 0 ≤ t
  t1 : t ≤ 1
  p : ℝ≥0
  hp : 36 ≤ p
  mom : ∀ c, euclidLp μ p (fun y => y c) ≤ Λ
  s₂ : MvPolynomial E ℝ
  s₄ : MvPolynomial E ℝ
  deg₂ : s₂.totalDegree ≤ 4
  deg₄ : s₄.totalDegree ≤ 6
  sum₂ : ∀ i, coefficientSum (pderiv i s₂) ≤ Λ
  sum₄ : ∀ i, coefficientSum (pderiv i s₄) ≤ Λ
  r : E → (E → ℝ) → ℝ
  memr : ∀ i, MemLp (r i) p μ
  boundr : ∀ i, euclidLp μ p (r i) ≤ Λ * t ^ 3
  ibpμ : ∀ i (F : MvPolynomial E ℝ),
    ∫ y, y i * eval y F ∂μ = ∑ j, C i j * ((∫ y, eval y (pderiv j F) ∂μ) -
      ∫ y, eval y F * (t * eval y (pderiv j s₂) + t ^ 2 * eval y (pderiv j s₄) + r j y) ∂μ)
  ibpγ : ∀ i (F : MvPolynomial E ℝ),
    ∫ y, y i * eval y F ∂γ = ∑ j, C i j * ∫ y, eval y (pderiv j F) ∂γ

/-- The constant of the remainder terms. -/
@[expose] def constK (Λ : ℝ) : ℝ :=
  max Λ 1 ^ 8 * (Λ * max Λ 1 ^ 4 + Λ * max Λ 1 ^ 6 + Λ)

/-- The constants of the first order comparison. -/
@[expose] def constA (Λ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Λ * (n * constA Λ n + constK Λ)

/-- The constants of the second order comparison. -/
@[expose] def constB (Λ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Λ * (n * constB Λ n + Λ * constA Λ 8 + constK Λ)

theorem constK_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ constK Λ := by
  have h : (0 : ℝ) ≤ max Λ 1 := zero_le_one.trans (le_max_right _ _)
  unfold constK
  positivity

theorem constA_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ) : 0 ≤ constA Λ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := constK_nonneg hΛ
    simp only [constA]
    positivity

theorem constB_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ) : 0 ≤ constB Λ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := constK_nonneg hΛ
    have := constA_nonneg hΛ 8
    simp only [constB]
    positivity

namespace Setting

variable {E : Type} [Fintype E] [DecidableEq E] {Λ : ℝ} (S : Setting E Λ)

theorem intμ (F : MvPolynomial E ℝ) : Integrable (fun y => eval y F) S.μ := by
  have := S.probμ
  exact integrable_eval S.allμ F

theorem intγ (F : MvPolynomial E ℝ) : Integrable (fun y => eval y F) S.γ := by
  have := S.probγ
  exact integrable_eval S.allγ F

/-- Integration of polynomials, as a linear map. -/
noncomputable def Iμ : MvPolynomial E ℝ →ₗ[ℝ] ℝ where
  toFun F := ∫ y, eval y F ∂S.μ
  map_add' F G := by
    simp only [map_add]
    exact integral_add (S.intμ F) (S.intμ G)
  map_smul' c F := by
    simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul _ _

noncomputable def Iγ : MvPolynomial E ℝ →ₗ[ℝ] ℝ where
  toFun F := ∫ y, eval y F ∂S.γ
  map_add' F G := by
    simp only [map_add]
    exact integral_add (S.intγ F) (S.intγ G)
  map_smul' c F := by
    simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul _ _

theorem Iμ_apply (F : MvPolynomial E ℝ) : S.Iμ F = ∫ y, eval y F ∂S.μ := by rfl

theorem Iγ_apply (F : MvPolynomial E ℝ) : S.Iγ F = ∫ y, eval y F ∂S.γ := by rfl

theorem Iμ_one : S.Iμ 1 = 1 := by
  have := S.probμ
  simp [Iμ_apply]

theorem Iγ_one : S.Iγ 1 = 1 := by
  have := S.probγ
  simp [Iγ_apply]

/-- The difference of the two integrals. -/
noncomputable def D1 : MvPolynomial E ℝ →ₗ[ℝ] ℝ := S.Iμ - S.Iγ

/-- The error of the first order expression. -/
noncomputable def D2 : MvPolynomial E ℝ →ₗ[ℝ] ℝ :=
  S.D1 + S.t • (S.Iγ ∘ₗ LinearMap.mulRight ℝ S.s₂ - S.Iγ S.s₂ • S.Iγ)

theorem D1_apply (F : MvPolynomial E ℝ) : S.D1 F = S.Iμ F - S.Iγ F := by rfl

theorem D2_apply (F : MvPolynomial E ℝ) :
    S.D2 F = S.D1 F + S.t * (S.Iγ (F * S.s₂) - S.Iγ F * S.Iγ S.s₂) := by
  simp only [D2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, smul_eq_mul]
  ring

omit [DecidableEq E] in
private theorem linear_le (Φ : MvPolynomial E ℝ →ₗ[ℝ] ℝ) {k : ℕ} {M K : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : E →₀ ℕ, ∑ c, a c ≤ k → |Φ (monomial a 1)| ≤ M)
    (F : MvPolynomial E ℝ) (hF : F.totalDegree ≤ k) (hK : coefficientSum F ≤ K) :
    |Φ F| ≤ K * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hM)
  have he : Φ F = ∑ a ∈ F.support, F.coeff a * Φ (monomial a 1) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [he, coefficientSum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (h a ?_) (abs_nonneg _)
  have h1 := (le_totalDegree ha).trans hF
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1

theorem L1 : (1 : ℝ) ≤ max Λ 1 := le_max_right _ _

theorem momL (c : E) : euclidLp S.μ S.p (fun y => y c) ≤ max Λ 1 :=
  (S.mom c).trans (le_max_left _ _)

/-- Bound for the norm of a polynomial under the law. -/
theorem norm_eval {s : ℝ≥0} (hs : 1 ≤ s) (F : MvPolynomial E ℝ) (k : ℕ)
    (hk : F.totalDegree ≤ k) (hks : (k : ℝ≥0) * s ≤ S.p) {K : ℝ} (hK : coefficientSum F ≤ K) :
    euclidLp S.μ s (fun y => eval y F) ≤ K * max Λ 1 ^ k := by
  have := S.probμ
  exact euclidLp_eval_le L1 S.allμ S.momL F k hk hs hks hK

private theorem two_le_p {k : ℕ} (hk : k ≤ 18) : (k : ℝ≥0) * 2 ≤ S.p := by
  refine le_trans ?_ S.hp
  have : (k : ℝ≥0) ≤ 18 := by exact_mod_cast hk
  calc (k : ℝ≥0) * 2 ≤ 18 * 2 := by gcongr
    _ = 36 := by norm_num

private theorem mono_two : (2 : ℝ≥0) ≤ S.p := le_trans (by norm_num) S.hp

private theorem memr2 (j : E) : MemLp (S.r j) 2 S.μ := by
  have := S.probμ
  exact (S.memr j).mono_exponent (by exact_mod_cast S.mono_two)

private theorem normr2 (j : E) : euclidLp S.μ 2 (S.r j) ≤ Λ * S.t ^ 3 := by
  have := S.probμ
  exact (euclidLp_mono' S.mono_two (S.memr j)).trans (S.boundr j)

private theorem memE (F : MvPolynomial E ℝ) : MemLp (fun y => eval y F) 2 S.μ := by
  have := S.probμ
  exact memLp_eval S.allμ F 2

private theorem mon_norm (b : E →₀ ℕ) (hb : ∑ c, b c ≤ 8) :
    euclidLp S.μ 2 (fun y => eval y (monomial b 1)) ≤ max Λ 1 ^ 8 := by
  have := S.probμ
  exact euclidLp_monomial_le L1 (fun c => S.allμ c S.p) S.momL b 8 hb
    (by simpa using S.two_le_p (k := 8) (by norm_num))

private theorem prod_le (b : E →₀ ℕ) (hb : ∑ c, b c ≤ 8)
    (Q : MvPolynomial E ℝ) (k : ℕ) (hk : k ≤ 6) (hQ : Q.totalDegree ≤ k)
    (hsum : coefficientSum Q ≤ Λ) :
    |∫ y, eval y (monomial b 1) * eval y Q ∂S.μ| ≤ max Λ 1 ^ 8 * (Λ * max Λ 1 ^ k) := by
  have := S.probμ
  have h := (abs_integral_mul_le (S.memE (monomial b 1)) (S.memE Q)).2
  refine h.trans (mul_le_mul (S.mon_norm b hb) ?_ (euclidLp_nonneg' _ _)
    (pow_nonneg (zero_le_one.trans L1) _))
  exact S.norm_eval (by norm_num) Q k hQ (S.two_le_p (by omega)) hsum

private theorem rest_le (b : E →₀ ℕ) (hb : ∑ c, b c ≤ 8) (j : E) :
    Integrable (fun y => eval y (monomial b 1) * S.r j y) S.μ ∧
    |∫ y, eval y (monomial b 1) * S.r j y ∂S.μ| ≤ max Λ 1 ^ 8 * (Λ * S.t ^ 3) := by
  have := S.probμ
  have h := abs_integral_mul_le (S.memE (monomial b 1)) (S.memr2 j)
  exact ⟨h.1, h.2.trans (mul_le_mul (S.mon_norm b hb) (S.normr2 j) (euclidLp_nonneg' _ _)
    (pow_nonneg (zero_le_one.trans L1) _))⟩

private theorem deg_pderiv₂ (j : E) : (pderiv j S.s₂).totalDegree ≤ 4 :=
  (totalDegree_pderiv_le' _ _).trans S.deg₂

private theorem deg_pderiv₄ (j : E) : (pderiv j S.s₄).totalDegree ≤ 6 :=
  (totalDegree_pderiv_le' _ _).trans S.deg₄

private theorem int_prod (F G : MvPolynomial E ℝ) :
    Integrable (fun y => eval y F * eval y G) S.μ := by
  simpa only [map_mul] using S.intμ (F * G)

/-- The remainder in the recursion, split into the part of order t and the rest. -/
private theorem split (hΛ : 0 ≤ Λ) (b : E →₀ ℕ) (hb : ∑ c, b c ≤ 8) (j : E) :
    ∃ R : ℝ, |R| ≤ S.t ^ 2 * constK Λ ∧
      (∫ y, eval y (monomial b 1) * (S.t * eval y (pderiv j S.s₂) +
          S.t ^ 2 * eval y (pderiv j S.s₄) + S.r j y) ∂S.μ) =
        S.t * S.Iμ (monomial b 1 * pderiv j S.s₂) + R ∧
      |S.Iμ (monomial b 1 * pderiv j S.s₂)| ≤ max Λ 1 ^ 8 * (Λ * max Λ 1 ^ 4) := by
  have h2 := S.prod_le b hb (pderiv j S.s₂) 4 (by norm_num) (S.deg_pderiv₂ j) (S.sum₂ j)
  have h4 := S.prod_le b hb (pderiv j S.s₄) 6 le_rfl (S.deg_pderiv₄ j) (S.sum₄ j)
  have hr := S.rest_le b hb j
  refine ⟨S.t ^ 2 * (∫ y, eval y (monomial b 1) * eval y (pderiv j S.s₄) ∂S.μ) +
    ∫ y, eval y (monomial b 1) * S.r j y ∂S.μ, ?_, ?_, ?_⟩
  · have ht2 : (0 : ℝ) ≤ S.t ^ 2 := sq_nonneg _
    have ht3 : S.t ^ 3 ≤ S.t ^ 2 := pow_le_pow_of_le_one S.t0 S.t1 (by norm_num)
    have hL8 : (0 : ℝ) ≤ max Λ 1 ^ 8 := pow_nonneg (zero_le_one.trans L1) _
    have hr' : |∫ y, eval y (monomial b 1) * S.r j y ∂S.μ| ≤ S.t ^ 2 * (max Λ 1 ^ 8 * Λ) := by
      refine hr.2.trans ?_
      calc max Λ 1 ^ 8 * (Λ * S.t ^ 3) ≤ max Λ 1 ^ 8 * (Λ * S.t ^ 2) := by gcongr
        _ = _ := by ring
    have h4' : |S.t ^ 2 * ∫ y, eval y (monomial b 1) * eval y (pderiv j S.s₄) ∂S.μ| ≤
        S.t ^ 2 * (max Λ 1 ^ 8 * (Λ * max Λ 1 ^ 6)) := by
      rw [abs_mul, abs_of_nonneg ht2]
      exact mul_le_mul_of_nonneg_left h4 ht2
    refine (abs_add_le _ _).trans ((add_le_add h4' hr').trans ?_)
    have h0 : 0 ≤ S.t ^ 2 * (max Λ 1 ^ 8 * (Λ * max Λ 1 ^ 4)) :=
      mul_nonneg ht2 (mul_nonneg hL8 (mul_nonneg hΛ (pow_nonneg (zero_le_one.trans L1) _)))
    unfold constK
    linarith
  · have i2 := (S.int_prod (monomial b 1) (pderiv j S.s₂)).const_mul S.t
    have i4 := (S.int_prod (monomial b 1) (pderiv j S.s₄)).const_mul (S.t ^ 2)
    have hfun : (fun y => eval y (monomial b 1) * (S.t * eval y (pderiv j S.s₂) +
        S.t ^ 2 * eval y (pderiv j S.s₄) + S.r j y)) = fun y =>
        S.t * (eval y (monomial b 1) * eval y (pderiv j S.s₂)) +
          (S.t ^ 2 * (eval y (monomial b 1) * eval y (pderiv j S.s₄)) +
            eval y (monomial b 1) * S.r j y) := by
      funext y
      ring
    rw [hfun, integral_add i2, integral_add i4 hr.1, integral_const_mul, integral_const_mul,
      Iμ_apply]
    · simp only [map_mul]
    · exact i4.add hr.1
  · simpa only [Iμ_apply, map_mul] using h2

omit [Fintype E] [DecidableEq E] in
private theorem monomial_X (i : E) (b : E →₀ ℕ) :
    monomial (Finsupp.single i 1 + b) (1 : ℝ) = X i * monomial b 1 := by
  rw [X, monomial_mul_monomial, one_mul]

private theorem exists_split {a : E →₀ ℕ} (ha : a ≠ 0) :
    ∃ i b, a = Finsupp.single i 1 + b ∧ ∑ c, a c = (∑ c, b c) + 1 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha
  have hle : Finsupp.single i 1 ≤ a :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (by simpa using hi))
  refine ⟨i, a - Finsupp.single i 1, (add_tsub_cancel_of_le hle).symm, ?_⟩
  conv_lhs => rw [← add_tsub_cancel_of_le hle]
  simp only [Finsupp.add_apply, sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [Finsupp.single_apply]

omit [DecidableEq E] in
/-- The derivative of a monomial under a linear functional. -/
private theorem deriv_le (Φ : MvPolynomial E ℝ →ₗ[ℝ] ℝ) {n : ℕ} {M : ℝ}
    (h : ∀ a : E →₀ ℕ, ∑ c, a c ≤ n → |Φ (monomial a 1)| ≤ M)
    (b : E →₀ ℕ) (hb : ∑ c, b c ≤ n) (j : E) :
    |Φ (pderiv j (monomial b 1))| ≤ n * M := by
  have he : monomial (b - Finsupp.single j 1) ((b j : ℝ)) =
      (b j : ℝ) • monomial (b - Finsupp.single j 1) 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hsub : ∑ c, (b - Finsupp.single j 1 : E →₀ ℕ) c ≤ n := by
    refine le_trans (sum_le_sum fun c _ => ?_) hb
    rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  have hj : b j ≤ n := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hb
  rw [pderiv_monomial, one_mul, he, map_smul, smul_eq_mul, abs_mul, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast hj) (h _ hsub) (abs_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq E] in
private theorem sum_row_le {Λ : ℝ} (C : Matrix E E ℝ) (i : E) (hrow : ∑ j, |C i j| ≤ Λ)
    (v : E → ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j, |v j| ≤ M) :
    |∑ j, C i j * v j| ≤ Λ * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun j _ => ?_) (le_trans (sum_mul ..).symm.le
    (mul_le_mul_of_nonneg_right hrow hM))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

private theorem step1 (i : E) (b : E →₀ ℕ) :
    S.D1 (X i * monomial b 1) = ∑ j, S.C i j * (S.D1 (pderiv j (monomial b 1)) -
      ∫ y, eval y (monomial b 1) * (S.t * eval y (pderiv j S.s₂) +
        S.t ^ 2 * eval y (pderiv j S.s₄) + S.r j y) ∂S.μ) := by
  simp only [D1_apply, Iμ_apply, Iγ_apply, map_mul (eval _), eval_X]
  rw [S.ibpμ, S.ibpγ, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem first_monomial (hΛ : 0 ≤ Λ) (n : ℕ) (hn : n ≤ 9) (a : E →₀ ℕ) (ha : ∑ c, a c ≤ n) :
    |S.D1 (monomial a 1)| ≤ constA Λ n * S.t := by
  induction n generalizing a with
  | zero =>
    have h0 : a = 0 := by
      ext c
      exact Nat.le_zero.mp ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)).trans ha)
    rw [h0, monomial_zero', C_1, D1_apply, Iμ_one, Iγ_one]
    simp [constA]
  | succ n ih =>
    have hA := constA_nonneg hΛ n
    have hK := constK_nonneg hΛ
    by_cases h0 : a = 0
    · rw [h0, monomial_zero', C_1, D1_apply, Iμ_one, Iγ_one, sub_self, abs_zero]
      exact mul_nonneg (constA_nonneg hΛ _) S.t0
    obtain ⟨i, b, rfl, hdeg⟩ := exists_split h0
    have hb : ∑ c, b c ≤ n := by omega
    rw [monomial_X, step1]
    have hstep : ∀ j, |S.D1 (pderiv j (monomial b 1)) -
        ∫ y, eval y (monomial b 1) * (S.t * eval y (pderiv j S.s₂) +
          S.t ^ 2 * eval y (pderiv j S.s₄) + S.r j y) ∂S.μ| ≤
        (n * constA Λ n + constK Λ) * S.t := by
      intro j
      have h1 := deriv_le S.D1 (ih (by omega)) b hb j
      obtain ⟨R, hR, he, h2⟩ := S.split hΛ b (by omega) j
      have h3 : |S.t * S.Iμ (monomial b 1 * pderiv j S.s₂) + R| ≤ constK Λ * S.t := by
        have hL8 : (0 : ℝ) ≤ max Λ 1 ^ 8 := pow_nonneg (zero_le_one.trans L1) _
        have ht2 : S.t ^ 2 ≤ S.t := by
          simpa using pow_le_pow_of_le_one S.t0 S.t1 (show 1 ≤ 2 by norm_num)
        have h4 : |S.t * S.Iμ (monomial b 1 * pderiv j S.s₂)| ≤
            S.t * (max Λ 1 ^ 8 * (Λ * max Λ 1 ^ 4)) := by
          rw [abs_mul, abs_of_nonneg S.t0]
          exact mul_le_mul_of_nonneg_left h2 S.t0
        have h5 : |R| ≤ S.t * (max Λ 1 ^ 8 * (Λ * max Λ 1 ^ 6 + Λ)) := by
          have h6 := S.prod_le b (by omega) (pderiv j S.s₄) 6 le_rfl (S.deg_pderiv₄ j)
            (S.sum₄ j)
          have h7 := (S.rest_le b (by omega) j).2
          have ht3 : S.t ^ 3 ≤ S.t := by
            simpa using pow_le_pow_of_le_one S.t0 S.t1 (show 1 ≤ 3 by norm_num)
          have hR' : R = S.t ^ 2 * (∫ y, eval y (monomial b 1) * eval y (pderiv j S.s₄) ∂S.μ) +
              ∫ y, eval y (monomial b 1) * S.r j y ∂S.μ := by
            have i2 := (S.int_prod (monomial b 1) (pderiv j S.s₂)).const_mul S.t
            have i4 := (S.int_prod (monomial b 1) (pderiv j S.s₄)).const_mul (S.t ^ 2)
            have i5 := (S.rest_le b (by omega) j).1
            have hfun : (fun y => eval y (monomial b 1) * (S.t * eval y (pderiv j S.s₂) +
                S.t ^ 2 * eval y (pderiv j S.s₄) + S.r j y)) = fun y =>
                S.t * (eval y (monomial b 1) * eval y (pderiv j S.s₂)) +
                  (S.t ^ 2 * (eval y (monomial b 1) * eval y (pderiv j S.s₄)) +
                    eval y (monomial b 1) * S.r j y) := by
              funext y
              ring
            have h8 : Integrable (fun y => S.t ^ 2 * (eval y (monomial b 1) *
                eval y (pderiv j S.s₄)) + eval y (monomial b 1) * S.r j y) S.μ := i4.add i5
            rw [hfun, integral_add i2 h8, integral_add i4 i5, integral_const_mul,
              integral_const_mul] at he
            simp only [Iμ_apply, map_mul (eval _)] at he
            exact (add_left_cancel he).symm
          rw [hR']
          have h9 : |S.t ^ 2 * ∫ y, eval y (monomial b 1) * eval y (pderiv j S.s₄) ∂S.μ| ≤
              S.t * (max Λ 1 ^ 8 * (Λ * max Λ 1 ^ 6)) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul ht2 h6 (abs_nonneg _) S.t0
          have h10 : |∫ y, eval y (monomial b 1) * S.r j y ∂S.μ| ≤ S.t * (max Λ 1 ^ 8 * Λ) := by
            refine h7.trans ?_
            calc max Λ 1 ^ 8 * (Λ * S.t ^ 3) ≤ max Λ 1 ^ 8 * (Λ * S.t) := by gcongr
              _ = _ := by ring
          refine (abs_add_le _ _).trans ((add_le_add h9 h10).trans_eq ?_)
          ring
        refine (abs_add_le _ _).trans ((add_le_add h4 h5).trans_eq ?_)
        unfold constK
        ring
      rw [he]
      refine (abs_sub _ _).trans ((add_le_add h1 h3).trans_eq ?_)
      ring
    have hM : 0 ≤ (n * constA Λ n + constK Λ) * S.t :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) hK) S.t0
    refine (sum_row_le S.C i (S.row i) _ hM hstep).trans_eq ?_
    simp only [constA]
    ring

/-- Moments of polynomials of degree at most eight are Gaussian up to order t. -/
theorem first_order (hΛ : 0 ≤ Λ) (F : MvPolynomial E ℝ) (hF : F.totalDegree ≤ 8) {K : ℝ}
    (hK : coefficientSum F ≤ K) : |S.D1 F| ≤ K * (constA Λ 8 * S.t) :=
  linear_le S.D1 (mul_nonneg (constA_nonneg hΛ _) S.t0)
    (fun a ha => S.first_monomial hΛ 8 (by norm_num) a ha) F hF hK

private theorem step2 (i : E) (b : E →₀ ℕ) :
    S.D2 (X i * monomial b 1) = ∑ j, S.C i j * (S.D2 (pderiv j (monomial b 1)) +
      S.t * S.Iγ (monomial b 1 * pderiv j S.s₂) -
      ∫ y, eval y (monomial b 1) * (S.t * eval y (pderiv j S.s₂) +
        S.t ^ 2 * eval y (pderiv j S.s₄) + S.r j y) ∂S.μ) := by
  have hγ (F : MvPolynomial E ℝ) :
      S.Iγ (X i * F) = ∑ j, S.C i j * S.Iγ (pderiv j F) := by
    simp only [Iγ_apply, map_mul (eval _), eval_X]
    exact S.ibpγ i F
  have h1 := S.step1 i b
  rw [D2_apply, h1, mul_assoc, hγ, hγ, sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [D2_apply, pderiv_mul, map_add]
  ring

/-- Moments of polynomials of degree at most four, with the first order correction. -/
theorem second_order (hΛ : 0 ≤ Λ) (F : MvPolynomial E ℝ) (hF : F.totalDegree ≤ 4) {K : ℝ}
    (hK : coefficientSum F ≤ K) : |S.D2 F| ≤ K * (constB Λ 4 * S.t ^ 2) := by
  refine linear_le S.D2 (mul_nonneg (constB_nonneg hΛ _) (sq_nonneg _)) ?_ F hF hK
  suffices h : ∀ n ≤ 4, ∀ a : E →₀ ℕ, ∑ c, a c ≤ n →
      |S.D2 (monomial a 1)| ≤ constB Λ n * S.t ^ 2 from h 4 le_rfl
  have hone : S.D2 1 = 0 := by
    rw [D2_apply, D1_apply, Iμ_one, Iγ_one, one_mul, one_mul, sub_self, sub_self, mul_zero,
      add_zero]
  intro n
  induction n with
  | zero =>
    intro _ a ha
    have h0 : a = 0 := by
      ext c
      exact Nat.le_zero.mp ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)).trans ha)
    rw [h0, monomial_zero', C_1, hone]
    simp [constB]
  | succ n ih =>
    intro hn a ha
    have hB := constB_nonneg hΛ n
    have hA := constA_nonneg hΛ 8
    have hK := constK_nonneg hΛ
    by_cases h0 : a = 0
    · rw [h0, monomial_zero', C_1, hone, abs_zero]
      exact mul_nonneg (constB_nonneg hΛ _) (sq_nonneg _)
    obtain ⟨i, b, rfl, hdeg⟩ := exists_split h0
    have hb : ∑ c, b c ≤ n := by omega
    have hbdeg : (monomial b (1 : ℝ)).totalDegree ≤ 3 := by
      refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change ∑ c, b c ≤ 3
      omega
    rw [monomial_X, step2]
    have hstep : ∀ j, |S.D2 (pderiv j (monomial b 1)) +
        S.t * S.Iγ (monomial b 1 * pderiv j S.s₂) -
        ∫ y, eval y (monomial b 1) * (S.t * eval y (pderiv j S.s₂) +
          S.t ^ 2 * eval y (pderiv j S.s₄) + S.r j y) ∂S.μ| ≤
        (n * constB Λ n + Λ * constA Λ 8 + constK Λ) * S.t ^ 2 := by
      intro j
      have h1 := deriv_le S.D2 (ih (by omega)) b hb j
      obtain ⟨R, hR, he, _⟩ := S.split hΛ b (by omega) j
      have hdeg' : (monomial b 1 * pderiv j S.s₂).totalDegree ≤ 8 := by
        refine (totalDegree_mul _ _).trans ?_
        have := S.deg_pderiv₂ j
        omega
      have hsum : coefficientSum (monomial b 1 * pderiv j S.s₂) ≤ Λ := by
        refine (csum_monomial_mul_le _ _ _).trans ?_
        rw [abs_one, one_mul]
        exact S.sum₂ j
      have h2 := S.first_order hΛ _ hdeg' hsum
      have h3 : |S.t * S.D1 (monomial b 1 * pderiv j S.s₂)| ≤ Λ * constA Λ 8 * S.t ^ 2 := by
        rw [abs_mul, abs_of_nonneg S.t0]
        refine (mul_le_mul_of_nonneg_left h2 S.t0).trans_eq ?_
        ring
      have h4 : S.D2 (pderiv j (monomial b 1)) + S.t * S.Iγ (monomial b 1 * pderiv j S.s₂) -
          (S.t * S.Iμ (monomial b 1 * pderiv j S.s₂) + R) =
          S.D2 (pderiv j (monomial b 1)) - S.t * S.D1 (monomial b 1 * pderiv j S.s₂) - R := by
        rw [S.D1_apply (monomial b 1 * pderiv j S.s₂)]
        ring
      have hR' : |R| ≤ constK Λ * S.t ^ 2 := by rwa [mul_comm]
      rw [he, h4]
      refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h3))
        hR').trans_eq ?_)
      ring
    have hM : 0 ≤ (n * constB Λ n + Λ * constA Λ 8 + constK Λ) * S.t ^ 2 :=
      mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (mul_nonneg hΛ hA))
        hK) (sq_nonneg _)
    refine (sum_row_le S.C i (S.row i) _ hM hstep).trans_eq ?_
    simp only [constB]
    ring

end Setting

end SigmaModel.GaussianFreeEnergy
