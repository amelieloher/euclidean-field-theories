module

public import YMFlow.M1.Statements.Energy

/-!
# Statement 5.11 (CubeGauge): `|V|` against the entries of `V - 1`

For `V ∈ SU(N)` with `|V_{st} - δ_{st}| ≤ r` for all entries, `|V| ≤ N^{1/2} r`: `2 N ρ(V) = ∑ |V_{st} - δ_{st}|²`.
-/

public section

namespace YMFlow.M1.CubeGauge

open YMFlow

variable {N : ℕ}

private theorem sum_normSq_col (W : SU N) (t : Fin N) :
    ∑ s, ‖(W : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 = 1 := by
  have hU : star (W : Matrix (Fin N) (Fin N) ℂ) * (W : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M t t) hU
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
  have h2 := congrArg Complex.re this
  rw [Complex.re_sum] at h2
  rw [Complex.one_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private theorem sum_dev (W : SU N) :
    ∑ s, ∑ t, ‖(W : Matrix (Fin N) (Fin N) ℂ) s t - (1 : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 =
      2 * N - 2 * ((W : Matrix (Fin N) (Fin N) ℂ).trace).re := by
  have key : ∀ s t : Fin N, ‖(W : Matrix (Fin N) (Fin N) ℂ) s t - (1 : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 =
      ‖(W : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 +
        (if s = t then (1 - 2 * ((W : Matrix (Fin N) (Fin N) ℂ) s s).re) else 0) := by
    intro s t
    by_cases h : s = t
    · subst h
      simp only [Matrix.one_apply_eq, if_true, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    · simp [h, Matrix.one_apply_ne h]
  simp only [key, Finset.sum_add_distrib]
  have h1 : ∑ s : Fin N, ∑ t : Fin N, ‖(W : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 = N := by
    rw [Finset.sum_comm]
    simp [sum_normSq_col]
  have h2 : ∑ s : Fin N, ∑ t : Fin N,
      (if s = t then (1 - 2 * ((W : Matrix (Fin N) (Fin N) ℂ) s s).re) else 0) =
        N - 2 * ((W : Matrix (Fin N) (Fin N) ℂ).trace).re := by
    simp [Matrix.trace, Complex.re_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

/-- `|V| ≤ N^{1/2} r` if every entry of `V - 1` has absolute value at most `r`. -/
theorem absSU_le_entries (hN : 0 < N) (W : SU N) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ s t, ‖(W : Matrix (Fin N) (Fin N) ℂ) s t - (1 : Matrix (Fin N) (Fin N) ℂ) s t‖ ≤ r) :
    absSU W ≤ Real.sqrt N * r := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : ∑ s : Fin N, ∑ t : Fin N,
      ‖(W : Matrix (Fin N) (Fin N) ℂ) s t - (1 : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 ≤
        ∑ s : Fin N, ∑ t : Fin N, r ^ 2 :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h s t) 2
  rw [sum_dev] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h2 : 2 * rho W ≤ N * r ^ 2 := by
    unfold rho
    have : (N : ℝ) * (2 * (1 - ((W : Matrix (Fin N) (Fin N) ℂ).trace).re / N)) ≤ N * (N * r ^ 2) := by
      have e : (N : ℝ) * (2 * (1 - ((W : Matrix (Fin N) (Fin N) ℂ).trace).re / N)) =
          2 * N - 2 * ((W : Matrix (Fin N) (Fin N) ℂ).trace).re := by field_simp
      rw [e]; nlinarith
    exact le_of_mul_le_mul_left this hNp
  unfold absSU
  calc Real.sqrt (2 * rho W) ≤ Real.sqrt (N * r ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt N * r := by rw [Real.sqrt_mul hNp.le, Real.sqrt_sq hr]

end YMFlow.M1.CubeGauge
