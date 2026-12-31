module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# t.xi.cov, helper: the numerics of Step 2 (05:234, 05:241-243, 05:248)

The choice of `R` (a multiple of four with `R ≥ R_*` and `R ≥ 6R₀ + 24`, so that `Rℓ_M/4` exceeds the
locality radius of l.realise plus one), `4h = Rℓ_M` for `h = xiHeight K R M`, the side `L₃ = ℓ_M(2R+1)` of
"the torus is large" (`2R < L/ℓ_M`), and the point `4y = Rℓ_M e₄`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.XiCov

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- **The choice of `R`** (05:234): a multiple of four, at least `R_*` and `6R₀ + 24`. -/
theorem exists_R (Rs : ℝ) (R₀ : ℕ) : ∃ R : ℕ, 4 ≤ R ∧ 4 ∣ R ∧ Rs ≤ R ∧ 6 * R₀ + 24 ≤ R := by
  refine ⟨4 * (⌈Rs⌉₊ + 6 * R₀ + 24), by omega, dvd_mul_right 4 _, ?_, by omega⟩
  have h1 : Rs ≤ (⌈Rs⌉₊ : ℝ) := Nat.le_ceil Rs
  have h2 : ((⌈Rs⌉₊ : ℕ) : ℝ) ≤ ((4 * (⌈Rs⌉₊ + 6 * R₀ + 24) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : ⌈Rs⌉₊ ≤ 4 * (⌈Rs⌉₊ + 6 * R₀ + 24))
  exact h1.trans h2

/-- `4h = Rℓ_M` for `h = Rℓ_M/4` and `4 ∣ R` (05:248). -/
theorem four_xiHeight (K : Construction N ε) {R : ℕ} (h4 : 4 ∣ R) (M : ℕ) :
    4 * M2.xiHeight K R M = R * K.b ^ M := by
  obtain ⟨R', rfl⟩ := h4
  unfold M2.xiHeight
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), ← mul_assoc]

/-- **The torus is large** (05:243): `L ≥ ℓ_M(2R+1)` gives `2R < L/ℓ_M`. -/
theorem two_R_lt_side {K : Construction N ε} {F : Flow K} {M : ℕ} (hM : F.Def M) {R : ℕ}
    (hL : K.b ^ M * (2 * R + 1) ≤ (F.side 0 : ℕ)) : 2 * R < (F.side M : ℕ) := by
  rw [YMFlow.Lib.LatticeSym.side_zero F hM] at hL
  have hb : 0 < K.b ^ M := Nat.pow_pos K.b_pos
  exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left hL hb)

/-- The point `4y = 4h e₄` of M1 `CondExp.y4` is the one of the statement. -/
theorem y4_eq (h : ℕ) : CondExp.y4 h = Pi.single 3 (4 * (h : ℤ)) := by
  unfold CondExp.y4
  push_cast
  rfl

end YMFlow.M2.Proofs.XiCov
