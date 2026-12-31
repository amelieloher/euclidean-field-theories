module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Misc.Misc04

/-!
# l.separatedtest, helper: `ρ(V) - ½|pr V|² = O(|V|³)` on `SU(N)` (13:433)

In the eigenbasis of `V = exp A`, `V = W diag(e^{iθ_j}) W*` with `Σθ_j = 0`, so that
`ρ(V) - ½|pr V|² = (2N)⁻¹ Σ_j (1 - cos θ_j)² + ½ s̄²`, `s̄ = N⁻¹ Σ_j sin θ_j = N⁻¹ Σ_j (sin θ_j - θ_j)`.
-/

public section

noncomputable section

open Matrix

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ}

private theorem abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have key : ∀ y : ℝ, 0 ≤ y → |Real.sin y - y| ≤ y ^ 3 / 6 := by
    intro y hy
    rcases hy.lt_or_eq with hy | hy
    · rw [abs_of_nonpos (by linarith [Real.sin_le hy.le])]
      linarith [Real.sin_gt_sub_cube hy]
    · subst hy; simp
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact key x hx
  · have h := key (-x) (by linarith)
    rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at h
    rw [abs_of_nonpos hx]
    exact h

private theorem exp_I_sub_conj (θ : ℝ) :
    (2⁻¹ : ℂ) * (Complex.exp (θ * Complex.I) - star (Complex.exp (θ * Complex.I))) =
      (Real.sin θ : ℂ) * Complex.I := by
  have h1 : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [h1, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin]
  ring

/-- The skew part of `W diag(e^{iθ}) W*`. -/
private theorem skew_cd {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    (θ : Fin N → ℝ) :
    (skewPart (cd W fun j => Complex.exp (θ j * Complex.I))).mat =
      cd W (fun j => ((Real.sin (θ j) - (∑ k, Real.sin (θ k)) / N : ℝ) : ℂ) * Complex.I) := by
  show (2⁻¹ : ℂ) • (cd W _ - star (cd W _)) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (cd W _ - star (cd W _)).trace)) • 1 = _
  rw [cd_star, ← cd_sub, ← cd_smul, cd_trace hW, ← cd_one hW, ← cd_smul, ← cd_sub]
  congr 1
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.star_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have e : ∀ k, (2⁻¹ : ℂ) * (Complex.exp (θ k * Complex.I) - star (Complex.exp (θ k * Complex.I))) =
      (Real.sin (θ k) : ℂ) * Complex.I := fun k => exp_I_sub_conj (θ k)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => e k, e j]
  push_cast
  rw [← Finset.sum_mul]
  ring

/-- The exact formula and the two bounds of `D = ρ(V) - ½|pr V|²` for `V = exp A`. -/
theorem rho_sub_half (hN : 0 < N) (A : Lie N) :
    0 ≤ rho (expSU A) - ‖skewPart (mat (expSU A))‖ ^ 2 / 2 ∧
    rho (expSU A) - ‖skewPart (mat (expSU A))‖ ^ 2 / 2 ≤
      N * absSU (expSU A) ^ 4 / 8 + (Real.sqrt N * ‖A‖) ^ 3 / (12 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨W, hW, l, h⟩ := lie_cd A
  have h1 : mat (expSU A) = cd W (fun j => Complex.exp (l j * Complex.I)) := by
    rw [mat_expSU, h, cd_exp hW]
    congr
    ext j
    simp [Complex.exp_eq_exp_ℂ]
  -- `Σ l_j = 0`
  have hsum : ∑ j, l j = 0 := by
    have ht : A.mat.trace = 0 := (A : ↥(lieSub N)).2.2
    rw [h, cd_trace hW] at ht
    have := congrArg Complex.im ht
    simpa [Complex.im_sum] using this
  -- `ρ = Σ(1 - cos l_j)/N`
  have hρ : rho (expSU A) = (∑ j, (1 - Real.cos (l j))) / N := by
    rw [YMFlow.Lib.Misc.rho_eq_absSU_sq, absSU_sq_cd hN hW h1]
    rw [show ∑ j, (2 - 2 * Real.cos (l j)) = 2 * ∑ j, (1 - Real.cos (l j)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  -- `|pr V|² = Σ(sin l_j - s̄)²/N`
  set sb : ℝ := (∑ k, Real.sin (l k)) / N with hsb
  have hpr : ‖skewPart (mat (expSU A))‖ ^ 2 = (∑ j, (Real.sin (l j) - sb) ^ 2) / N := by
    rw [h1]
    exact lie_norm_sq_cd hW (skew_cd hW l)
  have hssum : ∑ j, (Real.sin (l j) - sb) ^ 2 = ∑ j, Real.sin (l j) ^ 2 - N * sb ^ 2 := by
    have e : ∀ j, (Real.sin (l j) - sb) ^ 2 = Real.sin (l j) ^ 2 - 2 * sb * Real.sin (l j) + sb ^ 2 :=
      fun j => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ k, Real.sin (l k) = N * sb by rw [hsb]; field_simp]
    ring
  have hD : rho (expSU A) - ‖skewPart (mat (expSU A))‖ ^ 2 / 2 =
      (∑ j, (1 - Real.cos (l j)) ^ 2) / (2 * N) + sb ^ 2 / 2 := by
    rw [hρ, hpr, hssum]
    have e : ∀ j, Real.sin (l j) ^ 2 = 1 - Real.cos (l j) ^ 2 := fun j => Real.sin_sq (l j)
    simp only [e]
    have e2 : ∀ j, (1 - Real.cos (l j)) ^ 2 = 2 * (1 - Real.cos (l j)) - (1 - Real.cos (l j) ^ 2) :=
      fun j => by ring
    simp only [e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have hc : ∀ j, 0 ≤ 1 - Real.cos (l j) := fun j => by linarith [Real.cos_le_one (l j)]
  refine ⟨by rw [hD]; positivity, ?_⟩
  rw [hD]
  -- first term
  have hsq : ∑ j, (1 - Real.cos (l j)) ^ 2 ≤ (∑ j, (1 - Real.cos (l j))) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hc j
  have hρ2 : ∑ j, (1 - Real.cos (l j)) = N * (absSU (expSU A) ^ 2 / 2) := by
    rw [← YMFlow.Lib.Misc.rho_eq_absSU_sq, hρ]; field_simp
  have t1 : (∑ j, (1 - Real.cos (l j)) ^ 2) / (2 * N) ≤ N * absSU (expSU A) ^ 4 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    calc ∑ j, (1 - Real.cos (l j)) ^ 2 ≤ (N * (absSU (expSU A) ^ 2 / 2)) ^ 2 := hρ2 ▸ hsq
      _ = N * absSU (expSU A) ^ 4 / 8 * (2 * N) := by ring
  -- second term
  have hsb1 : |sb| ≤ 1 := by
    rw [hsb, abs_div, abs_of_pos hN', div_le_one hN']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |Real.sin (l j)| ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_sin_le_one _
      _ = N := by simp
  have hΛ : ∑ j, l j ^ 2 = N * ‖A‖ ^ 2 := by
    rw [lie_norm_sq_cd hW h]; field_simp
  have hlj : ∀ j, |l j| ≤ Real.sqrt N * ‖A‖ := by
    intro j
    rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (Nat.cast_nonneg N), ← hΛ,
      ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => l k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j))
  have hcube : ∑ j, |l j| ^ 3 ≤ (Real.sqrt N * ‖A‖) ^ 3 := by
    calc ∑ j, |l j| ^ 3 = ∑ j, |l j| * l j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_succ', sq_abs]
      _ ≤ ∑ j, (Real.sqrt N * ‖A‖) * l j ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlj j) (sq_nonneg _)
      _ = (Real.sqrt N * ‖A‖) * (N * ‖A‖ ^ 2) := by rw [← Finset.mul_sum, hΛ]
      _ = (Real.sqrt N * ‖A‖) ^ 3 := by
          rw [mul_pow, show Real.sqrt N ^ 3 = Real.sqrt N * Real.sqrt N ^ 2 by ring,
            Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  have hsbb : |sb| ≤ (Real.sqrt N * ‖A‖) ^ 3 / (6 * N) := by
    have e : ∑ k, Real.sin (l k) = ∑ k, (Real.sin (l k) - l k) := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero]
    rw [hsb, e, abs_div, abs_of_pos hN', div_le_div_iff₀ hN' (by positivity)]
    calc |∑ k, (Real.sin (l k) - l k)| * (6 * N) ≤ (∑ k, |l k| ^ 3 / 6) * (6 * N) :=
          mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => abs_sin_sub_le (l k))) (by positivity)
      _ = (∑ k, |l k| ^ 3) * N := by rw [← Finset.sum_div]; ring
      _ ≤ (Real.sqrt N * ‖A‖) ^ 3 * N := mul_le_mul_of_nonneg_right hcube hN'.le
  have t2 : sb ^ 2 / 2 ≤ (Real.sqrt N * ‖A‖) ^ 3 / (12 * N) := by
    have : sb ^ 2 ≤ |sb| := by
      rw [← sq_abs]; nlinarith [abs_nonneg sb]
    have e : (Real.sqrt N * ‖A‖) ^ 3 / (12 * N) = (Real.sqrt N * ‖A‖) ^ 3 / (6 * N) / 2 := by
      field_simp; ring
    rw [e]
    linarith
  linarith

/-- `pr(gVg⁻¹) = Ad_g pr(V)`. -/
theorem skewPart_conj (g V : SU N) : skewPart (mat (g * V * g⁻¹)) = adSU g (skewPart (mat V)) := by
  apply lie_ext
  have e : mat (g * V * g⁻¹) = mat g * mat V * star (mat g) := by
    show ((g * V * g⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_SU]
  have hg : mat g * star (mat g) = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1.2
  have hst : star (mat g * mat V * star (mat g)) = mat g * star (mat V) * star (mat g) := by
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  show (2⁻¹ : ℂ) • (mat (g * V * g⁻¹) - star (mat (g * V * g⁻¹))) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (mat (g * V * g⁻¹) - star (mat (g * V * g⁻¹))).trace)) • 1 =
    mat g * ((2⁻¹ : ℂ) • (mat V - star (mat V)) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (mat V - star (mat V)).trace)) • 1) * star (mat g)
  have hg' : star (mat g) * mat g = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1.1
  rw [e, hst, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.trace_mul_cycle, hg', Matrix.one_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hg]

/-- **`ρ(V) - ½|pr V|² = O(|V|³)`** (13:433), from the logarithm of M1 Statement 2.8. -/
theorem rho_sub_half_le (hSU : _root_.YMFlow.Facts.SU.Stmt N) (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SU N, |rho V - ‖skewPart (mat V)‖ ^ 2 / 2| ≤ C * absSU V ^ 3 ∧
      ‖skewPart (mat V)‖ ^ 2 ≤ 4 := by
  obtain ⟨-, -, -, -, ⟨C, hC, hlog⟩, -⟩ := hSU hN
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  refine ⟨N / 4 + (Real.sqrt N * C) ^ 3 / (12 * N), by positivity, fun V => ?_⟩
  obtain ⟨A, rfl, hA⟩ := hlog V
  obtain ⟨h0, h1⟩ := rho_sub_half hN0 A
  have hV0 : 0 ≤ absSU (expSU A) := Real.sqrt_nonneg _
  have hρ2 := YMFlow.Lib.Misc.rho_mem_Icc' (expSU A)
  have hV2 : absSU (expSU A) ≤ 2 := by
    calc absSU (expSU A) = Real.sqrt (2 * rho (expSU A)) := rfl
      _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  refine ⟨?_, by linarith⟩
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  have hA' : (Real.sqrt N * ‖A‖) ^ 3 ≤ (Real.sqrt N * C) ^ 3 * absSU (expSU A) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA (by positivity)) 3
  have h4 : absSU (expSU A) ^ 4 ≤ 2 * absSU (expSU A) ^ 3 := by
    rw [pow_succ]; nlinarith [pow_nonneg hV0 3]
  have e1 : (Real.sqrt N * ‖A‖) ^ 3 / (12 * N) ≤ (Real.sqrt N * C) ^ 3 / (12 * N) * absSU (expSU A) ^ 3 := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hA' (by positivity)
  have e2 : N * absSU (expSU A) ^ 4 / 8 ≤ N / 4 * absSU (expSU A) ^ 3 := by nlinarith
  nlinarith

end YMFlow.M456.Proofs.SeparatedTest
