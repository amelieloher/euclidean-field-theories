module

public import SigmaModel.Proofs.Cal.ProductLag.Elementary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The lag argument of `CalProductLag` for a sequence of strengths, P2:L5104–5108

Strengths b on 0..J with bounded increments, comparable downwards, and factors z_k close to one
of order 1/b_{k+1}. The level i = j - ⌈Λ log(2+b_j)⌉ has the depth and the error required.
-/

public section

namespace SigmaModel.CalProductLag

/-- The product of the first j factors, with the initial value P. -/
@[expose] def initialProduct {J : ℕ} (P : ℝ) (z : Fin J → ℝ) (j : ℕ) : ℝ :=
  P * ∏ k ∈ Finset.univ.filter (fun k : Fin J => k.val < j), z k

/-- A product is the earlier product times the factors between the two levels. -/
private theorem initialProduct_eq_mul {J : ℕ} (P : ℝ) (z : Fin J → ℝ) {i j : ℕ} (hij : i ≤ j) :
    initialProduct P z j = initialProduct P z i *
      ∏ k ∈ Finset.univ.filter (fun k : Fin J => i ≤ k.val ∧ k.val < j), z k := by
  unfold initialProduct
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun k : Fin J => k.val < j) (fun k => k.val < i),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine Finset.prod_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
    omega
  · refine Finset.prod_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
    omega

private theorem card_between_le {J : ℕ} (i j : ℕ) :
    (Finset.univ.filter fun k : Fin J => i ≤ k.val ∧ k.val < j).card ≤ j - i := by
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn Fin.val (fun k hk => ?_) Fin.val_injective.injOn
  simpa using hk

/-- The relative change of the quotient, from the sum of the logarithms. -/
private theorem quotient_bound {ι : Type*} (S : Finset ι) (z : ι → ℝ)
    {P x y ν Θ a K d : ℝ} (hP : 0 < P) (hx : 0 < x) (hy : 0 < y) (hν : 0 ≤ ν)
    (hΘ : 1 ≤ Θ) (hyx : y ≤ Θ * x) (ha : 0 ≤ a)
    (hz : ∀ k ∈ S, 0 < z k ∧ |1 - z k| ≤ 1 / 2 ∧ |1 - z k| ≤ a * Θ / y)
    (hcard : (S.card : ℝ) ≤ d) (hxy : |x - y| ≤ K * d) :
    |(P * ∏ k ∈ S, z k) / y ^ ν / (P / x ^ ν) - 1| ≤
      d * Θ * (2 * a + ν * K) / y *
        Real.exp (d * Θ * (2 * a + ν * K) / y) := by
  set T : ℝ := ∑ k ∈ S, Real.log (z k) + ν * (Real.log x - Real.log y) with hT
  have he : (P * ∏ k ∈ S, z k) / y ^ ν / (P / x ^ ν) = Real.exp T := by
    have hprod : ∏ k ∈ S, z k = Real.exp (∑ k ∈ S, Real.log (z k)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun k hk => (Real.exp_log (hz k hk).1).symm
    rw [hT, Real.exp_add, ← hprod, mul_sub, Real.exp_sub, mul_comm ν, mul_comm ν,
      ← Real.rpow_def_of_pos hx, ← Real.rpow_def_of_pos hy]
    have h1 : (x ^ ν) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have h2 : (y ^ ν) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    field_simp
  have hsum : |∑ k ∈ S, Real.log (z k)| ≤ d * (2 * (a * Θ / y)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul S _ (2 * (a * Θ / y)) fun k hk => ?_).trans ?_
    · obtain ⟨h0, h1, h2⟩ := hz k hk
      exact (abs_log_le_two_mul h0 h1).trans (by linarith)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hlog : |ν * (Real.log x - Real.log y)| ≤ ν * (Θ * (K * d) / y) := by
    rw [abs_mul, abs_of_nonneg hν]
    refine mul_le_mul_of_nonneg_left ((abs_log_sub_log_le hx hy hΘ hyx).trans ?_) hν
    gcongr
  have hTle : |T| ≤ d * Θ * (2 * a + ν * K) / y := by
    refine (abs_add_le _ _).trans ((add_le_add hsum hlog).trans (le_of_eq ?_))
    ring
  rw [he]
  refine (abs_exp_sub_one_le_mul_exp T).trans ?_
  exact mul_le_mul hTle (Real.exp_le_exp.mpr hTle) (Real.exp_pos _).le
    ((abs_nonneg _).trans hTle)

/-- The depth condition at the lagged level. -/
private theorem depth_bound {B K Λ x y m : ℝ} (hB : 0 < B) (hK : 0 ≤ K) (hΛ : 0 < Λ)
    (hlag : B * (1 + Real.log (1 + K * (Λ + 1))) ≤ Λ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x ≤ y + K * m) (hmlow : Λ * Real.log (2 + y) ≤ m)
    (hmup : m ≤ (Λ + 1) * Real.log (2 + y)) : B * Real.log (2 + x) ≤ m := by
  set lam : ℝ := Real.log (2 + y) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlamy : lam ≤ 2 + y := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + y by linarith)
    linarith
  have h1 : K * m ≤ K * ((Λ + 1) * (2 + y)) :=
    mul_le_mul_of_nonneg_left
      (hmup.trans (mul_le_mul_of_nonneg_left hlamy (by positivity))) hK
  have hlK : 0 ≤ Real.log (1 + K * (Λ + 1)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hlog : Real.log (2 + x) ≤ lam + Real.log (1 + K * (Λ + 1)) := by
    rw [hlam, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (1 + K * (Λ + 1)) ≤ Real.log (1 + K * (Λ + 1)) * lam :=
    le_mul_of_one_le_right hlK hlam1
  calc B * Real.log (2 + x) ≤ B * (lam + Real.log (1 + K * (Λ + 1)) * lam) :=
        mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) hB.le
    _ = (B * (1 + Real.log (1 + K * (Λ + 1)))) * lam := by ring
    _ ≤ Λ * lam := mul_le_mul_of_nonneg_right hlag (by positivity)
    _ ≤ m := hmlow

/-- A sum of logarithmically many terms of order 1/y is of order y^(-1/2). -/
private theorem exp_error_bound {M Λ y d : ℝ} (hM : 0 ≤ M) (hΛ : 0 < Λ) (hy : 1 ≤ y)
    (hd : d ≤ (Λ + 1) * Real.log (2 + y)) :
    d * M / y * Real.exp (d * M / y) ≤
      4 * (Λ + 1) * M * Real.exp (4 * (Λ + 1) * M) * (Real.sqrt y)⁻¹ := by
  set A : ℝ := 4 * (Λ + 1) * M with hA
  have hA0 : 0 ≤ A := by positivity
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hroot : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsmall : d * M / y ≤ A / Real.sqrt y := by
    have h1 : d ≤ (Λ + 1) * (4 * Real.sqrt y) :=
      hd.trans (mul_le_mul_of_nonneg_left (log_two_add_le hy) (by positivity))
    rw [div_le_div_iff₀ hy0 hroot]
    calc d * M * Real.sqrt y ≤ (Λ + 1) * (4 * Real.sqrt y) * M * Real.sqrt y := by gcongr
      _ = A * (Real.sqrt y * Real.sqrt y) := by rw [hA]; ring
      _ = A * y := by rw [Real.mul_self_sqrt hy0.le]
  have hsmallA : d * M / y ≤ A := hsmall.trans (div_le_self hA0 (Real.one_le_sqrt.mpr hy))
  calc d * M / y * Real.exp (d * M / y) ≤ A / Real.sqrt y * Real.exp A :=
        mul_le_mul hsmall (Real.exp_le_exp.mpr hsmallA) (Real.exp_pos _).le (by positivity)
    _ = A * Real.exp A * (Real.sqrt y)⁻¹ := by ring

/-- The comparison level for a sequence of strengths. The constant is chosen before the length,
the strengths and the factors. -/
theorem exists_level {B K Θ a ν : ℝ} (hB : 0 < B) (hK : 0 ≤ K) (hΘ : 1 ≤ Θ) (ha : 0 ≤ a)
    (hν : 0 ≤ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (b : ℕ → ℝ) (z : Fin J → ℝ) (P : ℝ), 0 < P →
      (∀ m ≤ J, 1 ≤ b m) → (∀ m < J, |b (m + 1) - b m| ≤ K) →
      (∀ j ≤ J, ∀ m ≤ j, b j ≤ Θ * b m) →
      (∀ q : Fin J, 0 < z q ∧ |1 - z q| ≤ 1 / 2 ∧ |1 - z q| ≤ a / b (q.val + 1)) →
      ∀ j ≤ J, ∃ i ≤ j, (i = 0 ∨ B * Real.log (2 + b i) ≤ ((J - i : ℕ) : ℝ)) ∧
        (Real.sqrt (b i))⁻¹ ≤ C * (Real.sqrt (b j))⁻¹ ∧
        |(initialProduct P z j / b j ^ ν) / (initialProduct P z i / b i ^ ν) - 1| ≤
          C * (Real.sqrt (b j))⁻¹ := by
  obtain ⟨Λ, hΛ, hlag⟩ := exists_lag hB hK
  set M : ℝ := Θ * (2 * a + ν * K) with hM
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (by positivity)
  set E : ℝ := 4 * (Λ + 1) * M * Real.exp (4 * (Λ + 1) * M) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨Θ + E, by linarith, fun J b z P hP hb1 hsteps hcompare hz j hj => ?_⟩
  have hbj : 1 ≤ b j := hb1 j hj
  have hbj0 : 0 < b j := lt_of_lt_of_le one_pos hbj
  set m : ℕ := ⌈Λ * Real.log (2 + b j)⌉₊ with hm
  have hlog0 : 0 ≤ Real.log (2 + b j) := Real.log_nonneg (by linarith)
  have hlog1 : 1 ≤ Real.log (2 + b j) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hmlow : Λ * Real.log (2 + b j) ≤ m := Nat.le_ceil _
  have hmup : (m : ℝ) ≤ (Λ + 1) * Real.log (2 + b j) := by
    have : (m : ℝ) < Λ * Real.log (2 + b j) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  set i : ℕ := j - m with hi
  have hij : i ≤ j := Nat.sub_le _ _
  have hbi : 1 ≤ b i := hb1 i (hij.trans hj)
  have hbi0 : 0 < b i := lt_of_lt_of_le one_pos hbi
  set d : ℝ := ((j - i : ℕ) : ℝ) with hd
  have hdm : d ≤ m := by
    rw [hd]
    exact_mod_cast (show j - i ≤ m by omega)
  have hbij : |b i - b j| ≤ K * d := by
    have h := abs_sub_le_mul_of_steps (b := fun n : ℤ => b n.toNat) (J := J) (K := K)
      (fun n hn => by simpa only [Int.toNat_natCast] using hsteps n hn) hij hj
    simp only [Int.toNat_natCast] at h
    rwa [abs_sub_comm]
  refine ⟨i, hij, ?_, ?_, ?_⟩
  · by_cases h0 : j ≤ m
    · exact Or.inl (by omega)
    refine Or.inr ?_
    have hdepth : m ≤ J - i := by omega
    have hxy : b i ≤ b j + K * m := by
      linarith [(abs_le.mp hbij).2, mul_le_mul_of_nonneg_left hdm hK]
    exact (depth_bound hB hK hΛ hlag hbi hbj hxy hmlow hmup).trans (by exact_mod_cast hdepth)
  · have hroot : Real.sqrt (b j) ≤ (Θ + E) * Real.sqrt (b i) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE0)
        (Real.sqrt_nonneg _))
      rw [Real.sqrt_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt hbi0.le]
      exact (hcompare j hj i hij).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hΘ two_ne_zero) hbi0.le)
    rw [← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hbi0) (Real.sqrt_pos.mpr hbj0), one_mul]
    exact hroot
  · have hfac : ∀ q ∈ Finset.univ.filter (fun q : Fin J => i ≤ q.val ∧ q.val < j),
        0 < z q ∧ |1 - z q| ≤ 1 / 2 ∧ |1 - z q| ≤ a * Θ / b j := by
      intro q hq
      have hqj : q.val + 1 ≤ j := (Finset.mem_filter.mp hq).2.2
      obtain ⟨h0, h1, h2⟩ := hz q
      have hbq : 0 < b (q.val + 1) := lt_of_lt_of_le one_pos (hb1 _ (hqj.trans hj))
      refine ⟨h0, h1, h2.trans ?_⟩
      rw [div_le_div_iff₀ hbq hbj0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcompare j hj _ hqj) ha
    have hcard : ((Finset.univ.filter
        (fun q : Fin J => i ≤ q.val ∧ q.val < j)).card : ℝ) ≤ d := by
      rw [hd]
      exact_mod_cast card_between_le i j
    have hpi : 0 < initialProduct P z i := mul_pos hP (Finset.prod_pos fun k _ => (hz k).1)
    have hq := quotient_bound _ z hpi hbi0 hbj0 hν hΘ (hcompare j hj i hij) ha hfac hcard hbij
    rw [← initialProduct_eq_mul P z hij] at hq
    have he : d * Θ * (2 * a + ν * K) = d * M := by rw [hM, mul_assoc]
    rw [he] at hq
    refine hq.trans ((exp_error_bound hM0 hΛ hbj (hdm.trans hmup)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))

end SigmaModel.CalProductLag
