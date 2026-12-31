module

public import SigmaModel.Statements.Mob.Projection
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Stiffness comparison for the derivative telescope, L5337–L5342.
The recurrence is bounded by an inverse power barrier. -/

public section

namespace SigmaModel.MobTelescope

theorem epsilon_pos {b : ℝ} (hb : 0 < b) : 0 < mobEpsilon b :=
  Real.rpow_pos_of_pos hb _

theorem epsilon_anti {b b' : ℝ} (hb : 0 < b) (h : b ≤ b') :
    mobEpsilon b' ≤ mobEpsilon b :=
  Real.rpow_le_rpow_of_nonpos hb h (by norm_num)

theorem epsilon_le_one {b : ℝ} (hb : 1 ≤ b) : mobEpsilon b ≤ 1 := by
  simpa [mobEpsilon] using epsilon_anti (by norm_num : (0 : ℝ) < 1) hb

theorem inv_le_epsilon {b : ℝ} (hb : 1 ≤ b) : b⁻¹ ≤ mobEpsilon b := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)

theorem epsilon_mul {b : ℝ} (hb : 0 < b) :
    b * mobEpsilon b = b ^ (2 / 3 : ℝ) := by
  unfold mobEpsilon
  conv_lhs => arg 1; rw [← Real.rpow_one b]
  rw [← Real.rpow_add hb]
  congr 1
  ring

theorem gap_full {B : ℕ → ℝ} {i : ℕ} (h : costNextLevel B i ≠ 0) :
    B i ^ (2 / 3 : ℝ) ≤ ((i - costNextLevel B i : ℕ) : ℝ) := by
  have he : i - costNextLevel B i = max 1 ⌈B i ^ (2 / 3 : ℝ)⌉₊ := by
    unfold costNextLevel at *
    omega
  rw [he]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈B i ^ (2 / 3 : ℝ)⌉₊)

/-- A stronger inverse power absorbs the deterministic Lipschitz cost at a full step. -/
theorem barrier {b b' c γ : ℝ} {R : ℕ} (hb : 1 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hs : 3 * c * mobEpsilon b < 1 / 2) (hg : b + γ * b ^ (2 / 3 : ℝ) ≤ b')
    (hR : 6 * c + 2 ≤ R * γ) :
    (1 - 3 * c * mobEpsilon b)⁻¹ * (b')⁻¹ ^ R ≤
      (1 - mobEpsilon b / 2) * b⁻¹ ^ R := by
  let e := mobEpsilon b
  let K := (1 - 3 * c * e)⁻¹
  have hb0 : 0 < b := by linarith
  have he0 : 0 < e := epsilon_pos hb0
  have he1 : e ≤ 1 := epsilon_le_one hb
  have hd : 0 < 1 - 3 * c * e := by dsimp [e]; linarith
  have hK : 0 ≤ K := inv_nonneg.mpr hd.le
  have hK2 : K ≤ 2 := by
    dsimp [K]; rw [inv_eq_one_div, div_le_iff₀ hd]; dsimp [e]; linarith
  have hKeq : K = 1 + 3 * c * e * K := by
    dsimp [K]; field_simp; ring
  have hK1 : K * (1 + e) ≤ 1 + (6 * c + 2) * e := by
    nlinarith only [hKeq, mul_le_mul_of_nonneg_left hK2 (show 0 ≤ 3 * c * e by positivity),
      mul_le_mul_of_nonneg_right hK2 he0.le]
  have hb' : b ≤ b' := by
    linarith [mul_nonneg hγ.le (Real.rpow_nonneg hb0.le (2 / 3 : ℝ))]
  have hb'0 : 0 < b' := hb0.trans_le hb'
  have hratio : 1 + γ * e ≤ b' / b := by
    rw [le_div_iff₀ hb0]
    have h := epsilon_mul hb0
    dsimp [e]
    nlinarith only [hg, congrArg (fun x => γ * x) h]
  have hpow : K * (1 + e) ≤ (b' / b) ^ R := by
    refine hK1.trans ((?_ : 1 + (6 * c + 2) * e ≤ 1 + R * (γ * e)).trans ?_)
    · nlinarith only [mul_le_mul_of_nonneg_right hR he0.le]
    · exact (one_add_mul_le_pow (a := γ * e) (by linarith [mul_nonneg hγ.le he0.le]) R).trans
        (pow_le_pow_left₀ (by positivity) hratio R)
  have hmain : K * (b')⁻¹ ^ R ≤ b⁻¹ ^ R / (1 + e) := by
    rw [le_div_iff₀ (by positivity : 0 < 1 + e)]
    rw [div_pow] at hpow
    have hp := (le_div_iff₀ (pow_pos hb0 R)).mp hpow
    rw [inv_pow, inv_pow]
    have hEq : K * (b' ^ R)⁻¹ * (1 + e) = K * (1 + e) / b' ^ R := by ring
    rw [hEq, inv_eq_one_div, div_le_div_iff₀ (pow_pos hb'0 R) (pow_pos hb0 R)]
    simpa using hp
  change K * (b')⁻¹ ^ R ≤ (1 - e / 2) * b⁻¹ ^ R
  refine hmain.trans ?_
  rw [div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < 1 + e)]
  nlinarith only [mul_nonneg he0.le (sub_nonneg.mpr he1)]

end SigmaModel.MobTelescope
