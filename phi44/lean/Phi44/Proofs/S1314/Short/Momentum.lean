module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S8b.Exports.Dispersion
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The wavelength and block symbol bounds at paper lines 4645–4650 -/

namespace Phi44.Proofs.Short

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

variable {N : ℕ} [NeZero N] {b : ℕ}

/-- The modes at a positive wavelength index are covered by Theorem 12.10. -/
public theorem wavelength (hb : 2 ≤ b) {p : TorusSite N} (hp : p ≠ 0)
    (hi : 0 < momentumLevel b (momNorm p)) :
    omegaSymbol (torusMomentum p) ≤ (((b : ℝ) ^ momentumLevel b (momNorm p)) ^ 2)⁻¹ := by
  have hh : momNorm p < (b : ℝ)⁻¹ := by
    by_contra! h
    exact hi.ne' (momentumLevel_eq_zero b h)
  have he := momentumLevel_mul_lt_one hb (momNorm_pos hp) hh
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he' : momNorm p ≤ ((b : ℝ) ^ momentumLevel b (momNorm p))⁻¹ := by
    rw [← one_div, le_div_iff₀ (pow_pos hb' _), mul_comm]
    exact he.le
  exact (exports_omega_bounds p).2.1.trans (by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (momNorm_pos hp).le he' 2)

/-- The upper dispersion bound also covers the shortest waves, at index zero. -/
public theorem omega_at_index (hb : 2 ≤ b) {p : TorusSite N} (hp : p ≠ 0) :
    omegaSymbol (torusMomentum p) ≤ 16 * (((b : ℝ) ^ momentumLevel b (momNorm p)) ^ 2)⁻¹ := by
  by_cases hi : momentumLevel b (momNorm p) = 0
  · simpa only [hi, pow_zero, one_pow, inv_one, mul_one] using (exports_omega_bounds p).2.2
  · exact (wavelength hb hp (Nat.pos_of_ne_zero hi)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- The factor indexed by a largest sine gives the decay of the block sum. -/
public theorem block_decay (hb : 2 ≤ b) {p : TorusSite N} (hp : p ≠ 0)
    {j : ℕ} (hj : momentumLevel b (momNorm p) ≤ j) :
    |blockSymbol ((b : ℝ) ^ j) p| ≤ (2 * Real.pi * b) / (b : ℝ) ^ (j - momentumLevel b (momNorm p)) := by
  classical
  let i := momentumLevel b (momNorm p)
  let n := b ^ j
  let x (e : Fin 4) := torusMomentum p e / 2
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hn : (0 : ℝ) < n := by
    dsimp [n]
    exact_mod_cast pow_pos (show 0 < b by omega) j
  have hw := exports_omega_bounds p
  have hw₀ : 0 ≤ omegaSymbol (torusMomentum p) := (by positivity : 0 ≤ (4 / Real.pi ^ 2) * momNorm p ^ 2).trans hw.1
  have hB : |1 - omegaSymbol (torusMomentum p) / 64| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hw₀, hw.2.2]
  have hw' : omegaSymbol (torusMomentum p) = ∑ e : Fin 4, 4 * (Real.sin (x e)) ^ 2 := by
    unfold omegaSymbol
    apply Finset.sum_congr rfl
    intro e _
    rw [show torusMomentum p e = 2 * x e by dsimp [x]; ring, Real.cos_two_mul_eq_one_sub]
    ring
  obtain ⟨e, he⟩ : ∃ e, momNorm p / (2 * Real.pi) ≤ |Real.sin (x e)| := by
    by_contra! h
    have hs (e : Fin 4) : 4 * (Real.sin (x e)) ^ 2 < 4 * (momNorm p / (2 * Real.pi)) ^ 2 := by
      rw [← sq_abs (Real.sin (x e))]
      gcongr
      exact h e
    have ht : omegaSymbol (torusMomentum p) < (4 / Real.pi ^ 2) * momNorm p ^ 2 := by
      rw [hw']
      calc
        _ < ∑ _ : Fin 4, 4 * (momNorm p / (2 * Real.pi)) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hs a)
        _ = _ := by simp; ring
    exact (not_lt_of_ge hw.1) ht
  have he₀ : 0 < |Real.sin (x e)| :=
    (div_pos (momNorm_pos hp) (by positivity)).trans_le he
  let F (d : Fin 4) := |if Real.sin (x d) = 0 then 1 else Real.sin (n * x d) / (n * Real.sin (x d))|
  have hF (d : Fin 4) : F d ≤ 1 := by
    dsimp only [F]
    split_ifs with h
    · norm_num
    · rw [abs_div, abs_mul, abs_of_pos hn]
      exact (div_le_one (mul_pos hn (abs_pos.mpr h))).mpr (abs_sin_nat_mul n (x d))
  have hFe : F e ≤ 1 / ((n : ℝ) * (momNorm p / (2 * Real.pi))) := by
    dsimp only [F]
    rw [ite_eq_right (abs_pos.mp he₀), abs_div, abs_mul, abs_of_pos hn]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (mul_pos hn (div_pos (momNorm_pos hp) (by positivity))) (mul_le_mul_of_nonneg_left he hn.le))
  have hprod : ∏ d, F d ≤ F e := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
    apply mul_le_of_le_one_left (abs_nonneg _)
    calc
      _ ≤ ∏ _ ∈ Finset.univ.erase e, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun d _ => hF d)
      _ = 1 := Finset.prod_const_one
  have hblock : |blockSymbol ((b : ℝ) ^ j) p| ≤ F e := by
    unfold blockSymbol
    rw [abs_mul, Finset.abs_prod]
    have hEq : (∏ d : Fin 4, |if Real.sin (torusMomentum p d / 2) = 0 then 1 else
        Real.sin ((b : ℝ) ^ j * torusMomentum p d / 2) /
          ((b : ℝ) ^ j * Real.sin (torusMomentum p d / 2))|) = ∏ d, F d := by
      apply Finset.prod_congr rfl
      intro d _
      simp only [F, n, x, Nat.cast_pow, mul_div_assoc]
    rw [hEq]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB).trans hprod
  have hlo : (b : ℝ) ^ (j - i) / b ≤ (n : ℝ) * momNorm p := by
    have hs := (momentumLevel_spec hb (momNorm_pos hp)).1
    change (b : ℝ)⁻¹ ≤ (b : ℝ) ^ i * momNorm p at hs
    rw [Nat.cast_pow, ← Nat.sub_add_cancel (show i ≤ j from hj), pow_add]
    simpa only [Nat.add_sub_cancel, mul_assoc, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hs (show 0 ≤ (b : ℝ) ^ (j - i) by positivity)
  refine hblock.trans (hFe.trans ?_)
  calc
    _ = (2 * Real.pi) / ((n : ℝ) * momNorm p) := by
      field_simp [Real.pi_ne_zero, hn.ne', (momNorm_pos hp).ne']
    _ ≤ (2 * Real.pi) / ((b : ℝ) ^ (j - i) / b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
    _ = _ := by dsimp [i]; field_simp [hb₀.ne']
end Phi44.Proofs.Short
