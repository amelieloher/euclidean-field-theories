module

public import YMFlow.M1.Proofs.Lift.Pij
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.Misc.Misc11

/-!
# Lift: the one-step identity (helper of Lift)

For `B` at level `n + 1` and `B' = J_n B`: `K̂_n(q) B̂'(q) = T̂_1(q)* K̂_{n+1}(bq) B̂(bq)` at every `q` with
`h(q) ≠ 0`; with `T̂_{j+1}(k) = T̂_1(ℓ_jk) T̂_j(k)` this is `longlift m j B' = longlift m (j+1) B`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

theorem proj_dual {b r : ℕ} (hP : Symbols.Proj b r 1) (q : Dir → ℝ) :
    piK q * (That b r 1 (realK q))ᴴ * piK (((b : ℝ) ^ 1) • q) =
      (That b r 1 (realK q))ᴴ * piK (((b : ℝ) ^ 1) • q) := by
  have h := congrArg Matrix.conjTranspose (hP q)
  simpa [Matrix.conjTranspose_mul, Lib.Misc.piK_herm, Matrix.mul_assoc] using h

/-- The one-step identity at a single point. -/
theorem step_alg {η η' : ℝ} {p : BlockParams} {n : ℕ} (hK : Legendre.Concl η (Kseq p n))
    (hK' : Legendre.Concl η' (Kseq p (n + 1))) (hP : Symbols.Proj p.b p.r 1) (B : Field ℤ ℝ)
    (q : Dir → ℝ) (hq : hvec q ≠ 0) (hbq : hvec (((p.b : ℝ) ^ 1) • q) ≠ 0)
    (hPij : PijAt p n B q) :
    (Kseq p n).symbolK q *ᵥ fourierField ((Jseq p n).act B) q =
      (That p.b p.r 1 (realK q))ᴴ *ᵥ ((Kseq p (n + 1)).symbolK (((p.b : ℝ) ^ 1) • q) *ᵥ
        fourierField B (((p.b : ℝ) ^ 1) • q)) := by
  obtain ⟨-, -, -, hKC⟩ := leg_all hK q hq
  have hKP := (leg_proj hK q hq).1
  have hPK' := (leg_proj hK' _ hbq).2
  have h1 : (Kseq p n).symbolK q *ᵥ fourierField ((Jseq p n).act B) q =
      (Kseq p n).symbolK q *ᵥ (piK q *ᵥ fourierField ((Jseq p n).act B) q) := by
    rw [mulVec_mulVec, hKP]
  rw [h1]
  unfold PijAt at hPij
  rw [hPij, mulVec_mulVec, hKC]
  set y := (Kseq p (n + 1)).symbolK (((p.b : ℝ) ^ 1) • q) *ᵥ fourierField B (((p.b : ℝ) ^ 1) • q)
  have h2 : y = piK (((p.b : ℝ) ^ 1) • q) *ᵥ y := by
    simp only [y, mulVec_mulVec, hPK']
  rw [h2, mulVec_mulVec, mulVec_mulVec, proj_dual hP q, ← mulVec_mulVec, ← h2]

theorem hvec_nsmul_zero (c : ℕ) (q : Dir → ℝ) (h : hvec q = 0) : hvec ((c : ℝ) • q) = 0 := by
  funext i
  have hi : Complex.exp (Complex.I * q i) - 1 = 0 := congrFun h i
  have h1 : Complex.exp (Complex.I * q i) = 1 := sub_eq_zero.1 hi
  have h2 : Complex.exp (Complex.I * (((c : ℝ) • q) i : ℝ)) = 1 := by
    have : Complex.I * (((c : ℝ) • q) i : ℝ) = (c : ℂ) * (Complex.I * q i) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [this, Complex.exp_nat_mul, h1, one_pow]
  unfold hvec
  simp only [Pi.zero_apply]
  rw [h2]
  simp

theorem smul_pow_succ (b : ℕ) (j : ℕ) (k : Dir → ℝ) :
    ((b : ℝ) ^ (j + 1)) • k = ((b : ℝ) ^ 1) • (((b : ℝ) ^ j) • k) := by
  rw [smul_smul, pow_one, ← pow_succ']

theorem realK_smul (b j : ℕ) (k : Dir → ℝ) :
    realK (((b : ℝ) ^ j) • k) = fun i => ((b ^ j : ℕ) : ℂ) * realK k i := by
  funext i
  simp [realK]

/-- `longlift m j (J_{m+j} B) = longlift m (j+1) B` at every `k` with `h(ℓ_{j+1}k) ≠ 0`. -/
theorem longlift_step {η η' : ℝ} {p : BlockParams} (hb : Odd p.b) {m j : ℕ}
    (hK : Legendre.Concl η (Kseq p (m + j))) (hK' : Legendre.Concl η' (Kseq p (m + j + 1)))
    (hP : Symbols.Proj p.b p.r 1) (B : Field ℤ ℝ)
    (hPij : ∀ q, hvec q ≠ 0 → PijAt p (m + j) B q) (k : Dir → ℝ)
    (hk : hvec (((p.b : ℝ) ^ (j + 1)) • k) ≠ 0) :
    _root_.YMFlow.Lift.longlift p m j ((Jseq p (m + j)).act B) k =
      _root_.YMFlow.Lift.longlift p m (j + 1) B k := by
  have hbq : hvec (((p.b : ℝ) ^ 1) • (((p.b : ℝ) ^ j) • k)) ≠ 0 := by
    rw [← smul_pow_succ]; exact hk
  have hq : hvec (((p.b : ℝ) ^ j) • k) ≠ 0 := fun h => hbq (by
    have := hvec_nsmul_zero p.b _ h
    simpa using this)
  have h1 := step_alg hK hK' hP B _ hq hbq (hPij _ hq)
  unfold _root_.YMFlow.Lift.longlift
  have hT : That p.b p.r (j + 1) (realK k) =
      That p.b p.r 1 (realK (((p.b : ℝ) ^ j) • k)) * That p.b p.r j (realK k) := by
    rw [That_succ hb, realK_smul]
  rw [h1, hT, conjTranspose_mul, ← smul_pow_succ]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  rfl

end YMFlow.M1.Lift

end
