module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.FieldLimit.ValueApprox.LevelZero
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.FieldLimit.ValueApprox.MomentTools
public import SigmaModel.Proofs.Mob.Telescope.Window

/-! # FieldValueApprox (L7947–L7950)

Sum the finer-level splitting estimates by indexing backwards from the selected level.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldValueProof

private theorem exponent_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ (((n : ℝ) - 2)⁻¹ / 2) ∧ (((n : ℝ) - 2)⁻¹ / 2) ≤ 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  exact ⟨by positivity, by linarith [inv_le_one_of_one_le₀ (show 1 ≤ (n : ℝ)-2 by linarith)]⟩

private theorem geometric_factor {n L k v : ℕ} (hn : 3 ≤ n) (hL : 4 ≤ L)
    {β : ℝ} {S : ℕ → ℝ} (hS : ∀ j ≤ k, IsRemaining n β ((L : ℝ) ^ j) (S j))
    (hB : 1 ≤ S k) (hv : v < k) :
    (S (k - (v + 1)) / S k) ^ (((n : ℝ) - 2)⁻¹ / 2) *
      ((L : ℝ) ^ (k - v) / (L : ℝ) ^ k) ≤
        (1 + 2 * stiffGamma n L) * (1 / 2 : ℝ) ^ v := by
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : 0 < (L : ℝ) := by linarith
  let G := 2 * stiffGamma n L
  have hG : 0 ≤ G := by
    dsimp [G]
    positivity [SpinPredictionBounds.gamma_pos hn (show 2 ≤ L by omega)]
  have hSk : 0 < S k := by linarith
  have hanti := SpinPredictionBounds.remaining_anti hn (show 2 ≤ L by omega)
    (hS (k - (v + 1)) (by omega)) (hS k le_rfl) (by omega)
  have hgap := (SpinPredictionBounds.remaining_spacing hn (show 2 ≤ L by omega)
    (hS (k - (v + 1)) (by omega)) (hS k le_rfl) (by omega) hB).2
  rw [show k - (k - (v + 1)) = v + 1 by omega, Nat.cast_add, Nat.cast_one] at hgap
  have hratio : S (k - (v + 1)) / S k ≤ (1 + G) * ((v : ℝ) + 1) := by
    apply (div_le_iff₀ hSk).2
    have hh : 0 ≤ G * ((v : ℝ) + 1) := by positivity
    have hm := mul_nonneg hh (sub_nonneg.mpr hB)
    have hv' := mul_nonneg (Nat.cast_nonneg (α := ℝ) v) hSk.le
    dsimp [G] at hm hv' ⊢
    nlinarith only [hgap, hm, hv']
  have hratio' := (Real.rpow_le_rpow_of_exponent_le
    ((one_le_div hSk).2 hanti) (exponent_bounds hn).2).trans (by simpa using hratio)
  have hpow' (w : ℕ) : (w : ℝ) + 1 ≤ (2 : ℝ) ^ w := by
    induction w with
    | zero => simp
    | succ w ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) w]
  have hpow := hpow' v
  have hscale : (L : ℝ) ^ (k - v) / (L : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ v := by
    have he : (L : ℝ) ^ k = (L : ℝ) ^ (k - v) * (L : ℝ) ^ v := by
      rw [← pow_add, Nat.sub_add_cancel hv.le]
    rw [he, div_mul_eq_div_div, div_self (pow_ne_zero _ hLp.ne'), one_div, ← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr hLp.le)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL'
  calc
    _ ≤ ((1 + G) * (2 : ℝ) ^ v) * (1 / 4 : ℝ) ^ v := by
      apply mul_le_mul (hratio'.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
        hscale (by positivity) (by positivity)
    _ = (1 + G) * (1 / 2 : ℝ) ^ v := by
      rw [mul_assoc, ← mul_pow]
      norm_num

/-- The total splitting bound is of order the selected reciprocal mesh count. -/
theorem split_telescope {n L R : ℕ} [NeZero R] (hn : 3 ≤ n) (hL : 4 ≤ L)
    (hR : 3 ≤ R) {β r B C V : ℝ} (hβ : 0 < β) (hr : 0 < r) (hB : 0 < B) (hC : 0 ≤ C)
    {S : ℕ → ℝ} {k : ℕ} (hS : ∀ j ≤ k, IsRemaining n β ((L : ℝ) ^ j) (S j))
    (hSk : 1 ≤ S k) {f : E2 → ℝ} {A : ℝ} (hf : IsFieldBV f A V)
    {p : ℝ} (hp : 2 ≤ p)
    (hsplit : ∀ i, 1 ≤ i → i ≤ k →
      eLpNorm (fun q => fieldLevelAverage L β r B S (i - 1) f q -
        fieldLevelAverage L β r B S i f q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (C * (S (i - 1) / S k) ^ (((n : ℝ) - 2)⁻¹ / 2)) *
          min (eLpNorm f 1 volume) (ENNReal.ofReal ((L : ℝ) ^ i / r * V))) :
    eLpNorm (fun q => fieldSpinValue β r B f q - fieldLevelAverage L β r B S k f q)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (2 * C * (1 + 2 * stiffGamma n L) * V / (r / (L : ℝ) ^ k)) := by
  have hV : 0 ≤ V := hf.2.2.2.1
  have hG := (SpinPredictionBounds.gamma_pos hn (show 2 ≤ L by omega)).le
  have hRp : 0 < (L : ℝ) ^ k := by positivity
  let D := C * (1 + 2 * stiffGamma n L) * V / (r / (L : ℝ) ^ k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let F (i : ℕ) := fieldLevelAverage (n := n) (t := R) (w := R) L β r B S i f
  have hstep (v : ℕ) (hv : v < k) :
      eLpNorm (F (k - (v + 1)) - F (k - v)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (D * (1 / 2 : ℝ) ^ v) := by
    have hprev : 0 < S (k - (v + 1)) := (show 0 < S k by linarith).trans_le
      (SpinPredictionBounds.remaining_anti hn (show 2 ≤ L by omega)
        (hS _ (by omega)) (hS k le_rfl) (by omega))
    have hSpos : 0 < S k := by linarith
    have hs := hsplit (k - v) (by omega) (by omega)
    rw [show k - v - 1 = k - (v + 1) by omega] at hs
    refine hs.trans ?_
    calc
      _ ≤ ENNReal.ofReal (C * (S (k - (v + 1)) / S k) ^ (((n : ℝ) - 2)⁻¹ / 2)) *
          ENNReal.ofReal ((L : ℝ) ^ (k - v) / r * V) :=
        mul_le_mul' le_rfl (min_le_right _ _)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hg := geometric_factor hn hL hS hSk hv
        have hm := mul_le_mul_of_nonneg_left hg
          (show 0 ≤ C * V / (r / (L : ℝ) ^ k) by positivity)
        dsimp [D]
        convert hm using 1 <;> field_simp
  have ht := level_telescope (torusLaw β R R n)
    (ENNReal.one_le_ofReal.mpr (show 1 ≤ p by linarith)) k F _ hstep
  have hz : F 0 = fieldSpinValue β r B f := funext fun q =>
    FieldLevelZero.proof.2 n L R hn hR β r B hβ hr hB S
      (MobTelescope.remaining_zero hn (hS 0 (by omega))) f A V hf q
  rw [hz] at ht
  refine ht.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => mul_nonneg hD (by positivity)),
    ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have hsum : (∑ v ∈ Finset.range k, (1 / 2 : ℝ) ^ v) ≤ 2 := by
    have hh := (summable_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num))
    have h := hh.sum_le_tsum (Finset.range k) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)] at h
    norm_num at h
    exact h
  have hh := mul_le_mul_of_nonneg_left hsum hD
  dsimp [D] at hh
  convert hh using 1
  ring

end SigmaModel.FieldValueProof
