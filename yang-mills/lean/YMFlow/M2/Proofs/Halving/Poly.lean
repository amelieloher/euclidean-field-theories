module

public import YMFlow.M2.Proofs.Halving.Setup
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Laplace.Laplace02

/-!
# x.halving: polynomial bounds in `log β` and the levels `m' = m - j`

`IsPoly P`: `0 ≤ P(L) ≤ K L^a` for `L ≥ 1`; closed under sums and products. A polynomial in
`L = log β` is at most `K β^η` for every `η > 0`, and `P(L) e^{wL - cL⁴}` is bounded. The facts on the
levels: `L^{100} ≤ ℓ ≤ bL^{100}`, `C^j ≤ max(C,1) L^{a_C}`, `β ≤ β' ≤ Cβ β`, `L' ≤ (1 + log Cβ) L`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

/-- `0 ≤ P(L) ≤ K L^a` for `L ≥ 1`. -/
@[expose] def IsPoly (P : ℝ → ℝ) : Prop :=
  (∀ L, 1 ≤ L → 0 ≤ P L) ∧ ∃ K a : ℝ, ∀ L, 1 ≤ L → P L ≤ K * L ^ a

namespace IsPoly

theorem const {k : ℝ} (hk : 0 ≤ k) : IsPoly fun _ => k :=
  ⟨fun _ _ => hk, k, 0, fun L _ => by simp⟩

theorem rpow (a : ℝ) : IsPoly fun L => L ^ a :=
  ⟨fun L hL => Real.rpow_nonneg (by linarith) _, 1, a, fun L _ => by simp⟩

theorem npow (n : ℕ) : IsPoly fun L => L ^ n :=
  ⟨fun L hL => by have : 0 ≤ L := by linarith
                  positivity, 1, n, fun L _ => by rw [one_mul, Real.rpow_natCast]⟩

/-- The bound with `K, a ≥ 0`. -/
theorem bound {P : ℝ → ℝ} (h : IsPoly P) : ∃ K a : ℝ, 0 ≤ K ∧ 0 ≤ a ∧ ∀ L, 1 ≤ L → P L ≤ K * L ^ a := by
  obtain ⟨h0, K, a, hK⟩ := h
  have hK0 : 0 ≤ K := by have := (h0 1 le_rfl).trans (hK 1 le_rfl); simpa using this
  refine ⟨K, max a 0, hK0, le_max_right _ _, fun L hL => (hK L hL).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)) hK0

theorem add {P Q : ℝ → ℝ} (hP : IsPoly P) (hQ : IsPoly Q) : IsPoly fun L => P L + Q L := by
  obtain ⟨K1, a1, hK1, -, h1⟩ := hP.bound
  obtain ⟨K2, a2, hK2, -, h2⟩ := hQ.bound
  refine ⟨fun L hL => add_nonneg (hP.1 L hL) (hQ.1 L hL), K1 + K2, max a1 a2, fun L hL => ?_⟩
  have e1 : L ^ a1 ≤ L ^ max a1 a2 := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
  have e2 : L ^ a2 ≤ L ^ max a1 a2 := Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)
  nlinarith [h1 L hL, h2 L hL, mul_le_mul_of_nonneg_left e1 hK1, mul_le_mul_of_nonneg_left e2 hK2]

theorem mul {P Q : ℝ → ℝ} (hP : IsPoly P) (hQ : IsPoly Q) : IsPoly fun L => P L * Q L := by
  obtain ⟨K1, a1, -, -, h1⟩ := hP.bound
  obtain ⟨K2, a2, hK2, -, h2⟩ := hQ.bound
  refine ⟨fun L hL => mul_nonneg (hP.1 L hL) (hQ.1 L hL), K1 * K2, a1 + a2, fun L hL => ?_⟩
  exact (poly_mul (by linarith) (hP.1 L hL) (h1 L hL) (h2 L hL) (hQ.1 L hL)).trans le_rfl

theorem mono {P Q : ℝ → ℝ} (hP : IsPoly P) (h0 : ∀ L, 1 ≤ L → 0 ≤ Q L)
    (h : ∀ L, 1 ≤ L → Q L ≤ P L) : IsPoly Q := by
  obtain ⟨-, K, a, hK⟩ := hP
  exact ⟨h0, K, a, fun L hL => (h L hL).trans (hK L hL)⟩

/-- `P(log β) ≤ K β^η`. -/
theorem absorb {P : ℝ → ℝ} (hP : IsPoly P) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℝ, 3 ≤ β → P (Real.log β) ≤ K * β ^ η := by
  obtain ⟨K0, a, hK0, ha, h⟩ := hP.bound
  set δ := η / (a + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hδa : δ * a ≤ η := by
    have : δ * (a + 1) = η := by simp only [δ]; field_simp
    nlinarith
  refine ⟨K0 * (1 / δ) ^ a, by positivity, fun β hβ => ?_⟩
  have hL := Lib.Gaussian.one_le_log hβ
  refine (h _ hL).trans ?_
  have h1 := Lib.Laplace.log_rpow_le (by linarith : (1 : ℝ) ≤ β) ha hδ
  have h2 : β ^ (δ * a) ≤ β ^ η := Real.rpow_le_rpow_of_exponent_le (by linarith) hδa
  have h3 : 0 ≤ (1 / δ) ^ a := by positivity
  calc K0 * Real.log β ^ a ≤ K0 * ((1 / δ) ^ a * β ^ (δ * a)) := mul_le_mul_of_nonneg_left h1 hK0
    _ ≤ K0 * ((1 / δ) ^ a * β ^ η) := by gcongr
    _ = _ := by ring

/-- `P(L) e^{wL - cL⁴} ≤ K`. -/
theorem quartic {P : ℝ → ℝ} (hP : IsPoly P) {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L, 1 ≤ L → P L * Real.exp (w * L - c * L ^ 4) ≤ K := by
  obtain ⟨K0, a, hK0, ha, h⟩ := hP.bound
  obtain ⟨K1, hK1, h1⟩ := quartic_exp_le hc hw ha
  refine ⟨K0 * K1, by positivity, fun L hL => ?_⟩
  calc P L * Real.exp (w * L - c * L ^ 4) ≤ K0 * L ^ a * Real.exp (w * L - c * L ^ 4) :=
        mul_le_mul_of_nonneg_right (h L hL) (Real.exp_pos _).le
    _ = K0 * (L ^ a * Real.exp (w * L - c * L ^ 4)) := by ring
    _ ≤ K0 * K1 := mul_le_mul_of_nonneg_left (h1 L hL) hK0

end IsPoly

/-! ## The levels -/

section Levels

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

theorem ell_ge {β : ℝ} {j : ℕ} (hj : IsHalvingDepth K.b β j) : Real.log β ^ 100 ≤ (K.b : ℝ) ^ j := hj.1

theorem ell_le {β : ℝ} (hβ : 3 ≤ β) {j : ℕ} (hj : IsHalvingDepth K.b β j) :
    (K.b : ℝ) ^ j ≤ K.b * Real.log β ^ 100 := by
  have hb : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  have hL := Lib.Gaussian.one_le_log hβ
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have : (1 : ℝ) ≤ Real.log β ^ 100 := one_le_pow₀ hL
    simp only [pow_zero]; nlinarith
  · have h1 := hj.2 (j - 1) (by omega)
    have e : (K.b : ℝ) ^ j = K.b * (K.b : ℝ) ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; exact mul_le_mul_of_nonneg_left h1.le (by linarith)

theorem one_le_ell {β : ℝ} (hβ : 3 ≤ β) {j : ℕ} (hj : IsHalvingDepth K.b β j) : 1 ≤ (K.b : ℝ) ^ j :=
  le_trans (one_le_pow₀ (Lib.Gaussian.one_le_log hβ)) (ell_ge hj)

/-- `C^j ≤ max(C,1) L^{a_C}`. -/
theorem pow_le_aC {β : ℝ} (hβ : 3 ≤ β) {j : ℕ} (hj : IsHalvingDepth K.b β j) {C : ℝ} (hC : 0 < C) :
    C ^ j ≤ max C 1 * Real.log β ^ aCof K C := by
  refine (pow_le_pow_left₀ hC.le (le_max_left C 1) j).trans ?_
  exact Lib.Laplace.pow_halving_le K.three_le_b hβ hj (le_max_right _ _)

/-- `1 + log Cβ`. -/
@[expose] def cB (K : Construction N ε) : ℝ := 1 + Real.log (Lib.Laplace.Cbeta K)

theorem one_le_cB (K : Construction N ε) : 1 ≤ cB K := by
  unfold cB; have := Real.log_nonneg (Lib.Laplace.one_le_Cbeta K); linarith

/-- `β_m ≤ β_{m-j} ≤ Cβ β_m` and `log β_{m-j} ≤ (1 + log Cβ) log β_m`, for `j ≤ m`. -/
theorem level_down (Dt : ContractionData K u cdec Cdec C2 C3) {m j : ℕ} (hm : m ≤ Dt.M)
    (hj : IsHalvingDepth K.b (Dt.βs m) j) (hjm : j ≤ m) :
    Dt.βs m ≤ Dt.βs (m - j) ∧ Dt.βs (m - j) ≤ Lib.Laplace.Cbeta K * Dt.βs m ∧
      Real.log (Dt.βs (m - j)) ≤ cB K * Real.log (Dt.βs m) := by
  have e : m - j + j = m := by omega
  have hj' : IsHalvingDepth K.b (Dt.βs (m - j + j)) j := by rw [e]; exact hj
  have h := Lib.Laplace.levels_between Dt (m' := m - j) (n := j) (by omega) hj' le_rfl (k := 0) (Nat.zero_le _)
  rw [e, add_zero] at h
  refine ⟨h.1, h.2, ?_⟩
  have hβ := Dt.hyp.three_le m hm
  have hL := Lib.Gaussian.one_le_log hβ
  have hC := Lib.Laplace.one_le_Cbeta K
  have h1 : Real.log (Dt.βs (m - j)) ≤ Real.log (Lib.Laplace.Cbeta K) + Real.log (Dt.βs m) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) h.2
  have h2 : 0 ≤ Real.log (Lib.Laplace.Cbeta K) := Real.log_nonneg hC
  unfold cB; nlinarith

end Levels

end YMFlow.M2.Proofs.Halving
