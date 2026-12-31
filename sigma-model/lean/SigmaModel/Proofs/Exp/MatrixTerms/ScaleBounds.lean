module

public import SigmaModel.Proofs.Exp.MatrixTerms.Envelope
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Exp.MatrixTerms.TailEnvelope

/-!
# Absorbing the regular-step scales (L1614, L1630–L1634)

The two insertion ratios are small for sufficiently large H. The orders
two, four and six are obtained by removing the corresponding powers of
the common ratio; the remaining powers of X_* are fixed before L.
-/

public section

namespace SigmaModel.ExpMatrixTerms

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

theorem scale_controls (m : ℕ) (D t K Q H : ℝ) (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hQ : 0 ≤ Q) (hH : 1 ≤ H) (hHC : 4 * ratioConstant n D t K Q ≤ H)
    (hHK : 1024 * K ≤ H) (h : X.toStepData.IsLarge (m + 6) H) :
    let B := 32 * X.big * X.u
    let Z := Q * X.big ^ m * X.u
    let q := ratioConstant n D t K Q * X.big ^ (2 * m + 12) * X.eps ^ 2
    0 ≤ q ∧ q ≤ 1 / 4 ∧ traceRatio X D t K B ≤ q ∧ tangentRatio X D t K B Z ≤ q ∧
      K ^ 2 * B ^ 2 ≤ 1 / 8 ∧ X.u' ≤ 1 := by
  let C := ratioConstant n D t K Q
  let v := X.big ^ (m + 6) * X.eps
  have hC : 1 ≤ C := ratioConstant_ge n hD (by linarith)
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hv : 0 ≤ v := by dsimp [v]; exact mul_nonneg (pow_nonneg (by linarith [h.normal.big]) _) he
  have hvH : H * v ≤ 1 := by dsimp [v]; linarith [h.small]
  have hv₁ : v ≤ 1 := (le_mul_of_one_le_left hv hH).trans hvH
  have hCv : C * v ≤ 1 / 4 := by
    calc
      _ ≤ (H / 4) * v := mul_le_mul_of_nonneg_right (by linarith) hv
      _ = (H * v) / 4 := by ring
      _ ≤ _ := by linarith
  have hqeq : C * X.big ^ (2 * m + 12) * X.eps ^ 2 = C * v ^ 2 := by
    dsimp [v]
    rw [show 2 * m + 12 = (m + 6) * 2 by omega, pow_mul, mul_pow]
    ring
  have hbig := h.normal.big
  have hu : 0 ≤ X.u := h.ratioU.1.le
  have hq₀ : 0 ≤ C * X.big ^ (2 * m + 12) * X.eps ^ 2 := by positivity
  have hq₁ : C * X.big ^ (2 * m + 12) * X.eps ^ 2 ≤ 1 / 4 := by
    rw [hqeq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv hv₁ (by norm_num : 1 ≤ 2))
      (by linarith : 0 ≤ C)).trans (by simpa using hCv)
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hB : 32 * X.big * X.u ≤ 64 * v := by
    calc
      _ ≤ 32 * X.big * (2 * (X.eps * X.p)) :=
        mul_le_mul_of_nonneg_left h.window.2 (by positivity)
      _ ≤ 32 * X.big * (2 * (X.eps * X.big)) := by gcongr
      _ = 64 * (X.big ^ 2 * X.eps) := by ring
      _ ≤ _ := by
        dsimp [v]
        gcongr
        omega
  have hKB : K * (32 * X.big * X.u) ≤ 1 / 16 := by
    calc
      _ ≤ K * (64 * v) := mul_le_mul_of_nonneg_left hB (by linarith)
      _ = (64 * K) * v := by ring
      _ ≤ (H / 16) * v := mul_le_mul_of_nonneg_right (by linarith) hv
      _ = (H * v) / 16 := by ring
      _ ≤ _ := by linarith
  have hrow : K ^ 2 * (32 * X.big * X.u) ^ 2 ≤ 1 / 8 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ K * (32 * X.big * X.u)) hKB 2).trans
      (by norm_num)
  have hu' : X.u' ≤ 1 := by
    calc
      _ ≤ 2 * X.u := h.ratioU.2.2
      _ ≤ 4 * (X.eps * X.big) := by
        have := mul_le_mul_of_nonneg_left hp he
        linarith [h.window.2]
      _ ≤ 4 * v := by
        dsimp [v]
        rw [mul_comm X.eps X.big]
        have hpow : X.big ≤ X.big ^ (m + 6) := by
          calc
            _ = X.big ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ hbig (by omega)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow he) (by norm_num)
      _ ≤ H * v := mul_le_mul_of_nonneg_right (by linarith) hv
      _ ≤ _ := hvH
  obtain ⟨ht, hn⟩ := ratios_small X hD (by linarith : 0 ≤ K) hQ m h.normal.strength
    (by linarith [h.one_le_p]) h.ratioU.1.le h.window.2
  exact ⟨hq₀, hq₁, ht, hn, hrow, hu'⟩

theorem absorb_envelope (m : ℕ) (D t K Q Kfinal Bcard : ℝ)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hbig : 1 ≤ X.big) (heps : 0 ≤ X.eps)
    (hcard : (X.g.block.card : ℝ) ≤ Bcard)
    (hfinal : tailBudgetConstant * (loadFactor t * D * 101 ^ 2 * Bcard) *
      ratioConstant n D t K Q ^ 3 ≤ Kfinal) (j : Fin 3) :
    tailBudgetConstant * countPrefactor X D t *
        (ratioConstant n D t K Q * X.big ^ (2 * m + 12) * X.eps ^ 2) ^ ((j : ℕ) + 1) ≤
      Kfinal * X.big ^ (2 + 3 * (2 * m + 12)) * X.eps ^ (2 * ((j : ℕ) + 1)) := by
  let C := ratioConstant n D t K Q
  have hC : 1 ≤ C := ratioConstant_ge n hD hK
  have hF : 0 ≤ loadFactor t := (Real.exp_pos _).le
  have ht : 0 ≤ tailBudgetConstant := by linarith [tailBudgetConstant_ge]
  have hBcard : 0 ≤ Bcard := (Nat.cast_nonneg _).trans hcard
  have hj : (j : ℕ) + 1 ≤ 3 := by omega
  have hcount : countPrefactor X D t ≤ (loadFactor t * D * 101 ^ 2 * Bcard) * X.big ^ 2 := by
    unfold countPrefactor
    calc
      _ ≤ loadFactor t * D * (101 * X.big) ^ 2 * Bcard := by gcongr
      _ = _ := by ring
  have hcount₀ : 0 ≤ countPrefactor X D t := by unfold countPrefactor; positivity
  have hKfinal : 0 ≤ Kfinal := (show 0 ≤ tailBudgetConstant *
    (loadFactor t * D * 101 ^ 2 * Bcard) * C ^ 3 by positivity).trans hfinal
  let i := (j : ℕ) + 1
  calc
    _ ≤ tailBudgetConstant * ((loadFactor t * D * 101 ^ 2 * Bcard) * X.big ^ 2) *
        (C * X.big ^ (2 * m + 12) * X.eps ^ 2) ^ i := by gcongr
    _ = (tailBudgetConstant * (loadFactor t * D * 101 ^ 2 * Bcard) * C ^ i) *
        X.big ^ (2 + (2 * m + 12) * i) * X.eps ^ (2 * i) := by
      simp only [mul_pow, pow_mul, pow_add]
      ring
    _ ≤ _ := by
      have hcoeff : tailBudgetConstant * (loadFactor t * D * 101 ^ 2 * Bcard) * C ^ i ≤ Kfinal :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hj) (by positivity)).trans hfinal
      have hpower : 2 + (2 * m + 12) * i ≤ 2 + 3 * (2 * m + 12) := by
        rw [Nat.mul_comm 3]
        gcongr
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hcoeff (pow_le_pow_right₀ hbig hpower)
          (pow_nonneg (by linarith) _) hKfinal) (pow_nonneg heps _)

end SigmaModel.ExpMatrixTerms
