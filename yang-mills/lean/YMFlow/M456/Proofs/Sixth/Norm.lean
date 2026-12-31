module

public import YMFlow.M1.Defs.Common
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart06

/-!
# x.sixth: the projection `pr` onto the Lie algebra (13:199)

`pr` is M1 `skewPart`. It commutes with conjugation by `SU(N)` (`skewPart_conj`), and `|pr(V)| ≤ |V|` for
`V ∈ SU(N)` (`norm_skewPart_le`): with `M = V`, `a = tr M`, `b = tr M²`,
`4N tr(pr(V)²) = N(b - 2N + b̄) - (a - ā)²`, and `6N - 4(a + ā) + (b + b̄) = tr(Q*Q) ≥ 0` for
`Q = 2 - M - M*`; so `N‖pr V‖² = (N - Re b)/2 - (Im a)²/N ≤ 2N - 2 Re a = N|V|²`.
-/

public section

noncomputable section

open Matrix

namespace YMFlow.M456.Proofs.Sixth

open YMFlow

variable {N : ℕ}

private theorem skewPart_mat_eq (X : Matrix (Fin N) (Fin N) ℂ) :
    (skewPart X).mat = (2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) • 1 :=
  rfl

/-- `pr(gXg⁻¹) = Ad_g pr(X)` (13:199, "It commutes with conjugation by unitary matrices"). -/
theorem skewPart_conj (g : SU N) (X : Matrix (Fin N) (Fin N) ℂ) :
    skewPart ((g : Matrix (Fin N) (Fin N) ℂ) * X * star (g : Matrix (Fin N) (Fin N) ℂ)) =
      adSU g (skewPart X) := by
  set G := (g : Matrix (Fin N) (Fin N) ℂ) with hG
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have h1 : star G * G = 1 := Unitary.star_mul_self_of_mem hu
  have h2 : G * star G = 1 := Unitary.mul_star_self_of_mem hu
  apply Subtype.ext
  change (skewPart (G * X * star G)).mat = G * (skewPart X).mat * star G
  have hs : star (G * X * star G) = G * star X * star G := by
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  have ht : (G * X * star G - G * star X * star G).trace = (X - star X).trace := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
  rw [skewPart_mat_eq, skewPart_mat_eq, hs, ht]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, h2, Matrix.mul_sub, Matrix.sub_mul]

private theorem trace_star' (A : Matrix (Fin N) (Fin N) ℂ) : (star A).trace = star A.trace := by
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

/-- The trace of `pr(M)²` for a unitary `M`. -/
private theorem trace_sq_skew {M : Matrix (Fin N) (Fin N) ℂ} (h1 : star M * M = 1) (h2 : M * star M = 1) :
    (4 * N : ℂ) * ((skewPart M).mat * (skewPart M).mat).trace =
      N * ((M * M).trace - 2 * N + star (M * M).trace) - (M.trace - star M.trace) ^ 2 := by
  have hss : (star M * star M).trace = star (M * M).trace := by
    rw [← star_mul, trace_star']
  rw [skewPart_mat_eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, h1, h2,
    hss, trace_star', smul_eq_mul, smul_sub]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp [Matrix.trace]
  · have hN : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
    ring

/-- `tr(Q*Q) = 6N - 4(a + ā) + (b + b̄)` for `Q = 2 - M - M*`, `M` unitary. -/
private theorem trace_Q {M : Matrix (Fin N) (Fin N) ℂ} (h1 : star M * M = 1) (h2 : M * star M = 1) :
    (star ((2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M - star M) *
        ((2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M - star M)).trace =
      6 * N - 4 * (M.trace + star M.trace) + ((M * M).trace + star (M * M).trace) := by
  have hss : (star M * star M).trace = star (M * M).trace := by
    rw [← star_mul, trace_star']
  simp only [star_sub, star_smul, star_one, star_star, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, h1, h2, hss, trace_star', smul_eq_mul,
    smul_sub, RCLike.star_def, map_ofNat]
  ring

open scoped ComplexOrder in
private theorem re_trace_Q_nonneg {M : Matrix (Fin N) (Fin N) ℂ} (h1 : star M * M = 1)
    (h2 : M * star M = 1) :
    0 ≤ 6 * (N : ℝ) - 8 * M.trace.re + 2 * (M * M).trace.re := by
  set Q : Matrix (Fin N) (Fin N) ℂ := (2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M - star M
  have hpos : 0 ≤ (Qᴴ * Q).trace := (Matrix.posSemidef_conjTranspose_mul_self Q).trace_nonneg
  have hre := (Complex.nonneg_iff.mp hpos).1
  rw [← Matrix.star_eq_conjTranspose, trace_Q h1 h2] at hre
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] at hre
  linarith

/-- `|pr(V)| ≤ |V|` for `V ∈ SU(N)` (13:199). -/
theorem norm_skewPart_le (hN : 0 < N) (V : SU N) :
    ‖skewPart (V : Matrix (Fin N) (Fin N) ℂ)‖ ≤ absSU V := by
  set M := (V : Matrix (Fin N) (Fin N) ℂ) with hM
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  have h1 : star M * M = 1 := Unitary.star_mul_self_of_mem hu
  have h2 : M * star M = 1 := Unitary.mul_star_self_of_mem hu
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ := re_trace_Q_nonneg h1 h2
  have hT := congrArg Complex.re (trace_sq_skew h1 h2)
  have e4 : ((4 * N : ℂ) * ((skewPart M).mat * (skewPart M).mat).trace).re =
      4 * N * ((skewPart M).mat * (skewPart M).mat).trace.re := by
    rw [show (4 * N : ℂ) = ((4 * N : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [e4] at hT
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, sq,
    Complex.sub_im] at hT
  have hS := YMFlow.Lib.SUChart.lie_norm_sq_F2_6 (skewPart M)
  have hA := YMFlow.Lib.SUChart.absSU_sq hN V
  have hsq : ‖skewPart M‖ ^ 2 ≤ absSU V ^ 2 := by
    rw [hS, hA]
    change -((skewPart M).mat * (skewPart M).mat).trace.re / N ≤ 2 - 2 * M.trace.re / N
    rw [div_le_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
    nlinarith [sq_nonneg (M.trace.im)]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

end YMFlow.M456.Proofs.Sixth
