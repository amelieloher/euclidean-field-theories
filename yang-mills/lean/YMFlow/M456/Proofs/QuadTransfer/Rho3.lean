module

public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.M1.Statements.Facts
public import YMFlow.M456.Proofs.QuadTransfer.Plaq
public import YMFlow.M456.Proofs.QuadTransfer.Phi

/-!
# l.quadtransfer: `ρ(V) = ½|pr V|² + O(|V|³)`

With the logarithm `V = exp A`, `|A| ≤ C|V|` of x.facts, `exp A = 1 + A + ½A² + O(|A|³)`; since `tr A = 0` and
`⟨A, A⟩ = -N⁻¹ Re tr A²`, both `ρ(V)` and `½ Σ_a ⟨pr V, u_a⟩²` are `½|A|² + O(|A|³)` (`rho_taylor`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Nat

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

variable {N : ℕ}

/-- The exponential series after its first three terms. -/
theorem exp_rem3 (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖NormedSpace.exp X - (1 + X + (2⁻¹ : ℝ) • X ^ 2)‖ ≤ ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  have hs : Summable fun n : ℕ => ((n ! : ℝ)⁻¹) • X ^ n := NormedSpace.expSeries_summable' X
  have hsn : Summable fun n : ℕ => ‖((n ! : ℝ)⁻¹) • X ^ n‖ := NormedSpace.norm_expSeries_summable' X
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) X, ← hs.sum_add_tsum_nat_add 3]
  have h3 : ∑ i ∈ Finset.range 3, ((i ! : ℝ)⁻¹) • X ^ i = 1 + X + (2⁻¹ : ℝ) • X ^ 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [h3, add_sub_cancel_left]
  have hb : ∀ n : ℕ, ‖(((n + 3) ! : ℝ)⁻¹) • X ^ (n + 3)‖ ≤ ‖X‖ ^ 3 * (‖X‖ ^ n / n !) := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have hf : (n ! : ℝ) ≤ ((n + 3) ! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have hp : ‖X ^ (n + 3)‖ ≤ ‖X‖ ^ (n + 3) := norm_pow_le' X (by omega)
    have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc ((((n + 3) ! : ℕ) : ℝ))⁻¹ * ‖X ^ (n + 3)‖ ≤ ((n ! : ℝ))⁻¹ * ‖X‖ ^ (n + 3) := by
          gcongr
      _ = ‖X‖ ^ 3 * (‖X‖ ^ n / n !) := by rw [pow_add]; field_simp
  have hsn3 : Summable fun n : ℕ => ‖(((n + 3) ! : ℝ)⁻¹) • X ^ (n + 3)‖ := (summable_nat_add_iff 3).2 hsn
  have hsr : Summable fun n : ℕ => ‖X‖ ^ n / n ! := Real.summable_pow_div_factorial _
  calc ‖∑' n : ℕ, (((n + 3) ! : ℝ)⁻¹) • X ^ (n + 3)‖ ≤ ∑' n : ℕ, ‖(((n + 3) ! : ℝ)⁻¹) • X ^ (n + 3)‖ :=
        norm_tsum_le_tsum_norm hsn3
    _ ≤ ∑' n : ℕ, ‖X‖ ^ 3 * (‖X‖ ^ n / n !) := hsn3.tsum_le_tsum hb (hsr.mul_left _)
    _ = ‖X‖ ^ 3 * Real.exp ‖X‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div ‖X‖]

theorem exists_trace_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : Matrix (Fin N) (Fin N) ℂ, ‖M.trace‖ ≤ C * ‖M‖ := by
  let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Fin N) ℂ ℂ
  obtain ⟨C, hC, h⟩ := SemilinearMapClass.bound_of_continuous f (LinearMap.continuous_of_finiteDimensional f)
  exact ⟨C, hC, fun M => h M⟩

theorem exists_mat_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ A : Lie N, ‖A.mat‖ ≤ C * ‖A‖ := by
  obtain ⟨C, hC, h⟩ := SemilinearMapClass.bound_of_continuous (YMFlow.Lib.SUChart.iota N)
    (YMFlow.Lib.SUChart.iota N).continuous
  exact ⟨C, hC, fun A => h A⟩

theorem abs_re_trace_le {C : ℝ} (hC : ∀ M : Matrix (Fin N) (Fin N) ℂ, ‖M.trace‖ ≤ C * ‖M‖)
    (M : Matrix (Fin N) (Fin N) ℂ) : |M.trace.re| ≤ C * ‖M‖ :=
  (Complex.abs_re_le_norm _).trans (hC M)

/-- The plaquette error `ρ(V) - ½ Σ_a ⟨pr V, u_a⟩²`. -/
def rhoErr (V : SU N) : ℝ :=
  rho V - (1 / 2) * ∑ a, inner ℝ (skewPart (V : Matrix (Fin N) (Fin N) ℂ)) (lieBasis N a) ^ 2

/-- **`ρ(V) - ½|pr V|² = O(|V|³)`.** -/
theorem rho_taylor (hSU : Facts.SU.Stmt N) (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : SU N, |rhoErr V| ≤ C * absSU V ^ 3 := by
  obtain ⟨C0, hC0, hlog⟩ := (hSU hN).2.2.2.2.1
  obtain ⟨Ct, hCt, htr⟩ := exists_trace_bound N
  obtain ⟨Ci, hCi, hmat⟩ := exists_mat_bound N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set C1 := Ci * C0 with hC1
  set E := Real.exp (2 * C1) with hE
  set P := Ct / N with hP
  set Q := P * (2⁻¹ + 2 * C1 * E) with hQ
  set B := cB N with hB
  have hC1p : 0 < C1 := mul_pos hCi hC0
  have hEp : 0 < E := Real.exp_pos _
  have hPp : 0 < P := div_pos hCt hNpos
  have hQp : 0 < Q := mul_pos hPp (by positivity)
  have hBn : 0 ≤ B := cB_nonneg N
  refine ⟨P * E * C1 ^ 3 + C0 * Q * C1 ^ 2 * B + Q ^ 2 * C1 ^ 4 * B ^ 2 + 1, by positivity, fun V => ?_⟩
  obtain ⟨A, hAV, hA⟩ := hlog V
  set s := absSU V with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ≤ 2 := YMFlow.Lib.Misc.absSU_le_two V
  set a := A.mat with ha
  set t := ‖a‖ with ht
  have hAn : ‖A‖ ≤ C0 * s := hA
  have hts : t ≤ C1 * s := by
    calc t ≤ Ci * ‖A‖ := hmat A
      _ ≤ Ci * (C0 * s) := by gcongr
      _ = C1 * s := by ring
  have ht2 : t ≤ 2 * C1 := hts.trans (by nlinarith)
  have ht0 : 0 ≤ t := norm_nonneg _
  -- the matrix of `V` and the remainder
  have hM : (V : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp a := by
    rw [← hAV]; rfl
  set Rm := (V : Matrix (Fin N) (Fin N) ℂ) - (1 + a + (2⁻¹ : ℝ) • a ^ 2) with hRm
  have hR : ‖Rm‖ ≤ t ^ 3 * E := by
    rw [hRm, hM]
    refine (exp_rem3 a).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht2) (pow_nonneg ht0 3)
  have hVeq : (V : Matrix (Fin N) (Fin N) ℂ) = 1 + a + (2⁻¹ : ℝ) • a ^ 2 + Rm := by rw [hRm]; abel
  have htrA : a.trace = 0 := (A : ↥(lieSub N)).2.2
  -- `ρ(V) = ½|A|² - N⁻¹ Re tr R`
  have hAA : ‖A‖ ^ 2 = -(a * a).trace.re / N := by
    rw [← real_inner_self_eq_norm_sq]; rfl
  have hrho : rho V = (1 / 2) * ‖A‖ ^ 2 - Rm.trace.re / N := by
    unfold rho
    rw [hVeq, hAA]
    simp only [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, htrA, Complex.add_re,
      Fintype.card_fin, Complex.natCast_re, add_zero, pow_two]
    rw [Complex.real_smul, Complex.re_ofReal_mul]
    field_simp
    ring
  -- the components of `pr V`
  have hG : ∀ b, inner ℝ (skewPart (V : Matrix (Fin N) (Fin N) ℂ)) (lieBasis N b) =
      inner ℝ A (lieBasis N b) - (1 / (N : ℝ)) * ((((2⁻¹ : ℝ) • a ^ 2 + Rm) * (lieBasis N b).mat).trace.re) := by
    intro b
    have htb : (lieBasis N b).mat.trace = 0 := ((lieBasis N b : Lie N) : ↥(lieSub N)).2.2
    have hi : inner ℝ A (lieBasis N b) = _root_.YMFlow.lieInner A (lieBasis N b) := rfl
    rw [inner_skewPart, hVeq, hi, _root_.YMFlow.lieInner]
    simp only [add_mul, one_mul, Matrix.trace_add, Complex.add_re, htb, Complex.zero_re]
    field_simp
    ring
  obtain ⟨Eb, hEbd⟩ : ∃ Eb : LieIdx N → ℝ, ∀ b, Eb b =
      (1 / (N : ℝ)) * ((((2⁻¹ : ℝ) • a ^ 2 + Rm) * (lieBasis N b).mat).trace.re) := ⟨_, fun _ => rfl⟩
  have hG' : ∀ b, inner ℝ (skewPart (V : Matrix (Fin N) (Fin N) ℂ)) (lieBasis N b) =
      inner ℝ A (lieBasis N b) - Eb b := fun b => by rw [hG b, hEbd b]
  have hEbB : ∀ b, |Eb b| ≤ Q * t ^ 2 * ‖(lieBasis N b).mat‖ := by
    intro b
    have h1 : ‖((2⁻¹ : ℝ) • a ^ 2 + Rm) * (lieBasis N b).mat‖ ≤
        (2⁻¹ * t ^ 2 + t ^ 3 * E) * ‖(lieBasis N b).mat‖ := by
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ?_ hR)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      gcongr
      exact norm_pow_le' a (by norm_num)
    have h2 : 2⁻¹ * t ^ 2 + t ^ 3 * E ≤ (2⁻¹ + 2 * C1 * E) * t ^ 2 := by
      have h3 : t ^ 3 * E ≤ 2 * C1 * E * t ^ 2 := by
        have e3 : t ^ 3 * E = t * (t ^ 2 * E) := by ring
        have e4 : 2 * C1 * E * t ^ 2 = 2 * C1 * (t ^ 2 * E) := by ring
        rw [e3, e4]
        exact mul_le_mul_of_nonneg_right ht2 (mul_nonneg (sq_nonneg t) hEp.le)
      linarith
    rw [hEbd b, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    calc 1 / (N : ℝ) * |(((2⁻¹ : ℝ) • a ^ 2 + Rm) * (lieBasis N b).mat).trace.re|
        ≤ 1 / (N : ℝ) * (Ct * ((2⁻¹ * t ^ 2 + t ^ 3 * E) * ‖(lieBasis N b).mat‖)) := by
          gcongr
          exact (abs_re_trace_le htr _).trans (by gcongr)
      _ ≤ 1 / (N : ℝ) * (Ct * ((2⁻¹ + 2 * C1 * E) * t ^ 2 * ‖(lieBasis N b).mat‖)) := by gcongr
      _ = Q * t ^ 2 * ‖(lieBasis N b).mat‖ := by rw [hQ, hP]; ring
  have hGbB : ∀ b, |inner ℝ A (lieBasis N b)| ≤ C0 * s := fun b => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 b, mul_one]
    exact hAn
  have hsumG : ∑ b, inner ℝ A (lieBasis N b) ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (lieBasis N).sum_inner_mul_inner A A]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm A (lieBasis N b)]; ring
  have herr : rhoErr V = -(Rm.trace.re / N) + ∑ b, inner ℝ A (lieBasis N b) * Eb b -
      (1 / 2) * ∑ b, Eb b ^ 2 := by
    have hsq : ∑ b, (inner ℝ A (lieBasis N b) - Eb b) ^ 2 = ∑ b, inner ℝ A (lieBasis N b) ^ 2 -
        2 * ∑ b, inner ℝ A (lieBasis N b) * Eb b + ∑ b, Eb b ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    unfold rhoErr
    simp only [hG']
    rw [hsq, hrho, hsumG]
    ring
  have hBb : ∀ b, ‖(lieBasis N b).mat‖ ≤ B := fun b => norm_mat_le_cB b
  have hS : ∑ b, ‖(lieBasis N b).mat‖ = B := by rw [hB]; rfl
  have hT1 : |Rm.trace.re / N| ≤ P * E * C1 ^ 3 * s ^ 3 := by
    rw [abs_div, abs_of_pos hNpos]
    calc |Rm.trace.re| / N ≤ Ct * (t ^ 3 * E) / N := by
          gcongr
          exact (abs_re_trace_le htr Rm).trans (by gcongr)
      _ = P * E * t ^ 3 := by rw [hP]; ring
      _ ≤ P * E * (C1 * s) ^ 3 := by gcongr
      _ = P * E * C1 ^ 3 * s ^ 3 := by ring
  have hT2 : |∑ b, inner ℝ A (lieBasis N b) * Eb b| ≤ C0 * Q * C1 ^ 2 * B * s ^ 3 := by
    calc |∑ b, inner ℝ A (lieBasis N b) * Eb b| ≤ ∑ b, |inner ℝ A (lieBasis N b) * Eb b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, C0 * s * (Q * t ^ 2 * ‖(lieBasis N b).mat‖) := Finset.sum_le_sum fun b _ => by
          rw [abs_mul]
          exact mul_le_mul (hGbB b) (hEbB b) (abs_nonneg _) (by positivity)
      _ = C0 * s * Q * t ^ 2 * B := by
          rw [← hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ C0 * s * Q * (C1 * s) ^ 2 * B := by gcongr
      _ = C0 * Q * C1 ^ 2 * B * s ^ 3 := by ring
  have hT3 : |(1 / 2) * ∑ b, Eb b ^ 2| ≤ Q ^ 2 * C1 ^ 4 * B ^ 2 * s ^ 3 := by
    have hnn : 0 ≤ (1 / 2) * ∑ b, Eb b ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    calc (1 / 2) * ∑ b, Eb b ^ 2 ≤ (1 / 2) * ∑ b, (Q * t ^ 2 * B) * (Q * t ^ 2 * ‖(lieBasis N b).mat‖) := by
          gcongr with b
          rw [pow_two]
          have h1 := hEbB b
          have h2 : |Eb b| ≤ Q * t ^ 2 * B := h1.trans (by gcongr; exact hBb b)
          calc Eb b * Eb b = |Eb b| * |Eb b| := (abs_mul_abs_self _).symm
            _ ≤ (Q * t ^ 2 * B) * (Q * t ^ 2 * ‖(lieBasis N b).mat‖) :=
              mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = (1 / 2) * ((Q * t ^ 2 * B) * (Q * t ^ 2 * ∑ b, ‖(lieBasis N b).mat‖)) := by
          congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      _ = (1 / 2) * Q ^ 2 * B ^ 2 * t ^ 4 := by rw [hS]; ring
      _ ≤ (1 / 2) * Q ^ 2 * B ^ 2 * (C1 * s) ^ 4 := by gcongr
      _ = (1 / 2) * Q ^ 2 * B ^ 2 * C1 ^ 4 * s * s ^ 3 := by ring
      _ ≤ (1 / 2) * Q ^ 2 * B ^ 2 * C1 ^ 4 * 2 * s ^ 3 := by gcongr
      _ = Q ^ 2 * C1 ^ 4 * B ^ 2 * s ^ 3 := by ring
  rw [herr]
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  calc |-(Rm.trace.re / N) + ∑ b, inner ℝ A (lieBasis N b) * Eb b - (1 / 2) * ∑ b, Eb b ^ 2|
      ≤ |Rm.trace.re / N| + |∑ b, inner ℝ A (lieBasis N b) * Eb b| + |(1 / 2) * ∑ b, Eb b ^ 2| := by
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
        rw [abs_neg]
    _ ≤ P * E * C1 ^ 3 * s ^ 3 + C0 * Q * C1 ^ 2 * B * s ^ 3 + Q ^ 2 * C1 ^ 4 * B ^ 2 * s ^ 3 := by
        gcongr
    _ ≤ (P * E * C1 ^ 3 + C0 * Q * C1 ^ 2 * B + Q ^ 2 * C1 ^ 4 * B ^ 2 + 1) * s ^ 3 := by nlinarith

end YMFlow.M456.Proofs.QuadTransfer
