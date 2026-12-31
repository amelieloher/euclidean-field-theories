module

public import SigmaModel.Statements.Mob.Response

/-! Phase and positive Laplacian identities in L5651 and L5658. -/

public section

namespace SigmaModel.MobUpperProfile

noncomputable section

/-- The phase of a unit lattice step. -/
@[expose] def wavePhase {R : ℕ} [NeZero R] (k x : Site R R) : ℂ :=
  ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

theorem wavePhase_add {R : ℕ} [NeZero R] (k x y : Site R R) :
    wavePhase k (x + y) = wavePhase k x * wavePhase k y := by
  unfold wavePhase
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, mul_add]
  abel

theorem wavePhase_norm {R : ℕ} [NeZero R] (k x : Site R R) :
    ‖wavePhase k x‖ = 1 :=
  AddChar.norm_apply _ _

theorem wavePhase_neg {R : ℕ} [NeZero R] (k x : Site R R) :
    wavePhase k (-x) = star (wavePhase k x) := by
  have hh := wavePhase_add k x (-x)
  rw [add_neg_cancel] at hh
  have hz : wavePhase k 0 = 1 := by simp [wavePhase]
  rw [hz] at hh
  have hn := Complex.mul_conj' (wavePhase k x)
  rw [wavePhase_norm, Complex.ofReal_one, one_pow] at hn
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [wavePhase_norm]; norm_num))
    (hh.symm.trans hn.symm)

private theorem char_re {R : ℕ} [NeZero R] (k : ZMod R) :
    (ZMod.stdAddChar k).re = Real.cos (2 * Real.pi * k.val / R) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (R : ℂ)) =
      ((2 * Real.pi * k.val / R : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

theorem wavePhase_symbol {R : ℕ} [NeZero R] (k : Site R R) :
    (∑ i : Fin 2, ‖wavePhase k (step R R i) - 1‖ ^ 2) = torusSymbol k := by
  have h (z : ℂ) (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, hz]
    simp
    ring
  rw [Fin.sum_univ_two, h _ (wavePhase_norm _ _), h _ (wavePhase_norm _ _)]
  simp only [wavePhase, step, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, zero_add, add_zero, char_re, torusSymbol]
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub]
  ring_nf

theorem wavePhase_laplace {R : ℕ} [NeZero R] (k : Site R R) :
    (∑ i : Fin 2, (2 - wavePhase k (step R R i) - wavePhase k (-(step R R i)))) =
      (torusSymbol k : ℂ) := by
  rw [← wavePhase_symbol]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [wavePhase_neg, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_sub,
    ← Complex.sq_norm, wavePhase_norm]
  apply Complex.ext <;> simp; ring

theorem wavePhase_difference_neg {R : ℕ} [NeZero R] (k x : Site R R) :
    ‖wavePhase k (-x) - 1‖ = ‖wavePhase k x - 1‖ := by
  rw [wavePhase_neg, show star (wavePhase k x) - 1 = star (wavePhase k x - 1) by simp]
  exact norm_star _

theorem wavePhase_difference_bound {R : ℕ} [NeZero R] (k : Site R R) (i : Fin 2) :
    ‖wavePhase k (step R R i) - 1‖ ≤ Real.sqrt (torusSymbol k) := by
  have h : ‖wavePhase k (step R R i) - 1‖ ^ 2 ≤ torusSymbol k := by
    rw [← wavePhase_symbol]
    exact Finset.single_le_sum (f := fun j : Fin 2 => ‖wavePhase k (step R R j) - 1‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le h

end

end SigmaModel.MobUpperProfile
