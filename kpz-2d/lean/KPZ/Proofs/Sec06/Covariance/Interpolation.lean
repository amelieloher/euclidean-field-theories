module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Foundations.WeakCoordinate.Interpolation

/-! Transfer of polynomial decay to the coefficients of a local expansion,
as in Step 3 of the proof of Lemma 6.10. -/

open Finset
open scoped BigOperators

namespace KPZ.CovarianceExpansion

private theorem abs_coefficient_le (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ i : Fin (k + 1), |expansionPolynomial k (h * ((i : ℕ) : ℝ) / k) A| ≤ M) →
      ∀ j ≤ k, |A j| ≤ D * M / h ^ k := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, one_pos, fun A h _ _ M _ hM j hj => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa [hj0, expansionPolynomial] using hM 0
  let x (i : Fin (k + 1)) : ℝ := ((i : ℕ) : ℝ) / k
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have he := (div_left_inj' hkR).mp hij
    exact_mod_cast he
  obtain ⟨B, D, hD, hrow, hformula⟩ := Foundations.expansionCoefficientInterpolation k x hx
  refine ⟨D, hD, ?_⟩
  intro A h hh hh₁ M hM hval j hj
  let J : Fin (k + 1) := ⟨j, by omega⟩
  have he := hformula ℝ A h hh J
  change h ^ j * A j = ∑ i, B J i * expansionPolynomial k (h * x i) A at he
  have hpow : 0 < h ^ k := pow_pos hh _
  apply (le_div_iff₀ hpow).mpr
  calc
    |A j| * h ^ k ≤ h ^ j * |A j| :=
      mul_comm (h ^ j) _ ▸ mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hh₁ hj) (abs_nonneg _)
    _ = |∑ i, B J i * expansionPolynomial k (h * x i) A| := by
      rw [← he, abs_mul, abs_of_pos (pow_pos hh _)]
    _ ≤ ∑ i, |B J i| * M := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [x, mul_div_assoc] using hval i) (abs_nonneg _)
    _ ≤ D * M := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow J) hM

/-- A uniform local remainder and decay of the function at the interpolation
nodes give decay of each coefficient with the same weak threshold. -/
public theorem coefficient_decay (k : ℕ) (u₀ α C q Cq : ℝ)
    (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1) (hα : 1 ≤ α) (hC : 0 ≤ C)
    (hq : 0 < q) (hCq : 0 < Cq) :
    ∃ D : ℝ, 0 < D ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (X : ℝ → ℝ) (a : ℕ → ℝ),
      a 0 = 0 →
      (∀ u, 0 < u → u ≤ u₀ → u * Real.log r ≤ 1 →
        |X u - expansionPolynomial k u a| ≤ C * r ^ α * u ^ (k + 1) ∧
        |X u| ≤ Cq * r ^ (-((k : ℝ) * (α + q) + q))) →
      ∀ j ≤ k, |a j| ≤ D * r ^ (-q) := by
  obtain ⟨D, hD, hcoeff⟩ := abs_coefficient_le k
  refine ⟨D * (Cq / u₀ ^ k + C * u₀), by positivity, ?_⟩
  intro r hr X a ha₀ hX j hj
  let h := u₀ * r ^ (-(α + q))
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hh : 0 < h := mul_pos hu₀ (Real.rpow_pos_of_pos hr₀ _)
  have hh₀ : h ≤ u₀ := by
    apply mul_le_of_le_one_right hu₀.le
    exact Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have hlog : h * Real.log r ≤ 1 := by
    have he : h ≤ r⁻¹ := by
      calc
        h ≤ r ^ (-(α + q)) := mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) hu₁
        _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
        _ = r⁻¹ := Real.rpow_neg_one r
    calc
      h * Real.log r ≤ r⁻¹ * Real.log r :=
        mul_le_mul_of_nonneg_right he (Real.log_nonneg hr)
      _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos hr₀ |>.trans (sub_le_self _ zero_le_one)) (inv_nonneg.mpr hr₀.le)
      _ = 1 := inv_mul_cancel₀ hr₀.ne'
  let p := (k : ℝ) * (α + q) + q
  let M := Cq * r ^ (-p) + C * r ^ α * h ^ (k + 1)
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hnodes (i : Fin (k + 1)) :
      |expansionPolynomial k (h * ((i : ℕ) : ℝ) / k) a| ≤ M := by
    let u := h * ((i : ℕ) : ℝ) / k
    have hu : 0 ≤ u := by positivity
    by_cases hz : u = 0
    · change |expansionPolynomial k u a| ≤ M
      rw [hz, expansionPolynomial]
      have hzero : (∑ j ∈ range (k + 1), (0 : ℝ) ^ j • a j) = 0 := by
        apply sum_eq_zero
        intro j _
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [ha₀]
        · simp [zero_pow hj.ne']
      rw [hzero, abs_zero]
      exact hM
    have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
    have huk : (i : ℕ) ≤ k := by omega
    have hk : 0 < k := by
      by_contra! h
      have hk : k = 0 := Nat.eq_zero_of_le_zero h
      simp [u, hk] at hz
    have huH : u ≤ h := (div_le_iff₀ (by exact_mod_cast hk)).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast huk) hh.le)
    have hXu := hX u hu' (huH.trans hh₀)
      ((mul_le_mul_of_nonneg_right huH (Real.log_nonneg hr)).trans hlog)
    change |expansionPolynomial k u a| ≤ M
    calc
      _ = |X u + -(X u - expansionPolynomial k u a)| := by ring_nf
      _ ≤ |X u| + |X u - expansionPolynomial k u a| := by
        simpa only [abs_neg] using abs_add_le (X u) (-(X u - expansionPolynomial k u a))
      _ ≤ M := add_le_add hXu.2
        (hXu.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huH _)
          (mul_nonneg hC (Real.rpow_nonneg hr₀.le _))))
  have hhK : 0 < h ^ k := pow_pos hh _
  have hpow :
      h ^ k = u₀ ^ k * r ^ (-(α + q) * (k : ℝ)) := by
    rw [show h = u₀ * r ^ (-(α + q)) from rfl, mul_pow, ← Real.rpow_natCast (r ^ (-(α + q))),
      ← Real.rpow_mul hr₀.le]
  have hdec₁ : r ^ (-p) / h ^ k = r ^ (-q) / u₀ ^ k := by
    rw [hpow, div_mul_eq_div_div_swap, ← Real.rpow_sub hr₀]
    congr 2
    dsimp [p]
    ring
  have hdec₂ : r ^ α * h = u₀ * r ^ (-q) := by
    dsimp only [h]
    rw [mul_left_comm, ← Real.rpow_add hr₀, show α + -(α + q) = -q by ring]
  refine (hcoeff a h hh (hh₀.trans hu₁) M hM hnodes j hj).trans_eq ?_
  calc
    D * M / h ^ k = D * (Cq * (r ^ (-p) / h ^ k) + C * (r ^ α * h)) := by
      dsimp only [M]
      rw [pow_succ]
      field_simp [hhK.ne']
    _ = _ := by rw [hdec₁, hdec₂]; ring

end KPZ.CovarianceExpansion
