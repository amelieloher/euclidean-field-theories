module

public import SigmaModel.Proofs.Exp.ResidualTerms.KindBound
public import SigmaModel.Proofs.Exp.ResidualTerms.ScaleAbsorb

/-!
# Uniform polynomial and exponential prices (L1623–L1629)

Choose the polynomial power before L, enlarge the large-H constant after L,
and absorb all site and rotation counts in the exponential window penalty.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

noncomputable def priceConstant (t : ℝ) : ℝ := 324 * Real.exp (t * residualLoad)

noncomputable def matrixConstant (t K : ℝ) : ℝ := priceConstant t ^ 2 * K

noncomputable def residualScaleK (t K : ℝ) (L : ℕ) : ℝ :=
  let C := matrixConstant t K
  K + 500 * L + 2 * C + 512 * C ^ 3 + 2 * (10400 * C ^ 2 + 162 + 9 ^ 9 * K)

noncomputable def budgetConstant (n : ℕ) : ℝ := 10 ^ 10 * ((n : ℝ) + 1)

noncomputable def residualOutputK (n : ℕ) (t K : ℝ) : ℝ :=
  max K (2 * 40320 * 25 * 40401 * (2 * budgetConstant n) * matrixConstant t K ^ 6)

theorem price_bound (X : StepData) (t : ℝ) (hbig : 1 ≤ X.big) (hp : 0 ≤ X.p) :
    residualPrice X t ≤ priceConstant t * X.big ^ 4 := by
  unfold residualPrice coefficientPrice residualDegree priceConstant
  have hM : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  push_cast
  calc
    _ ≤ Real.exp (t * residualLoad) * (4 * ((3 * X.big) ^ 2) ^ 2) := by
      gcongr
      linarith
    _ = _ := by ring

theorem matrix_bound (X : StepData) (t K : ℝ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hbig : 1 ≤ X.big) (hp : 0 ≤ X.p) :
    residualPrice X t ^ 2 * K ≤ matrixConstant t K * X.big ^ 8 := by
  unfold matrixConstant
  have h := pow_le_pow_left₀ (zero_le_one.trans (residualPrice_ge_one X t ht))
    (price_bound X t hbig hp) 2
  exact (mul_le_mul_of_nonneg_right h (zero_le_one.trans hK)).trans_eq (by ring)

private theorem tail_small (X : StepData) (s a : ℕ) (K D C : ℝ)
    (ha : a ≤ s) (hK : 1 ≤ K) (hD : 0 < D) (hDK : D ≤ K)
    (_hC : 0 ≤ C) (hCK : C ≤ K) (hX : X.IsLarge s K) :
    C * X.big ^ a * Real.exp (-(X.M : ℝ) / D) ≤ 1 := by
  have hbig := hX.normal.big
  have hb := hX.normal.strength
  have he : Real.exp (-(X.M : ℝ) / D) ≤ Real.exp (-(X.M : ℝ) / K) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD hDK
  calc
    _ ≤ K * X.big ^ s * Real.exp (-(X.M : ℝ) / K) := by gcongr
    _ ≤ K * X.big ^ s * X.b ^ s * Real.exp (-(X.M : ℝ) / K) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)
    _ ≤ 1 := hX.tail

theorem scale_sufficient (X : StepData) (m L : ℕ) (t K : ℝ)
    (ht : 0 ≤ t) (hK : 1 ≤ K) (hside : X.g.side ≤ 5 * L)
    (hX : X.IsLarge (m + 60) (residualScaleK t K L)) :
    let B := residualPrice X t ^ 2 * K
    let e := B * Real.exp (-(X.M : ℝ) / K)
    100 * X.g.side ≤ X.M ∧ 162 * X.u ≤ 1 ∧
    (9 : ℝ) ^ 9 * K * X.big ^ m * X.u ≤ 5 ∧ K * X.big ^ m * X.u ≤ 1 ∧
    e ≤ 1 / 2 ∧ e * B / (1 - e) ≤ B ∧
    B * (650 * B * X.big ^ m * X.u + 16 * (e * B / (1 - e))) ≤ 1 / 8 := by
  intro B e
  let C := matrixConstant t K
  let Q := residualScaleK t K L
  have hC : 0 < C := by unfold C matrixConstant priceConstant; positivity
  have hC₂ : 0 ≤ C ^ 2 := pow_nonneg hC.le _
  have hC₃ : 0 ≤ C ^ 3 := pow_nonneg hC.le _
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hQeq : Q = K + 500 * L + 2 * C + 512 * C ^ 3 +
      2 * (10400 * C ^ 2 + 162 + 9 ^ 9 * K) := rfl
  have hQK : K ≤ Q := by rw [hQeq]; linarith
  have hQ : 1 ≤ Q := hK.trans hQK
  have hQC : 2 * C ≤ Q := by rw [hQeq]; linarith
  have hQC₃ : 512 * C ^ 3 ≤ Q := by rw [hQeq]; linarith
  have hbig := hX.normal.big
  have hu := hX.ratioU.1.le
  have hp := zero_le_one.trans hX.one_le_p
  have hB : B ≤ C * X.big ^ 8 := matrix_bound X t K ht hK hbig hp
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have he : e ≤ 1 / 2 := by
    have hh := tail_small X (m + 60) 8 Q K (2 * C) (by omega) hQ
      (by linarith) hQK (by positivity) hQC hX
    have hmult := mul_le_mul_of_nonneg_right hB (Real.exp_nonneg (-(X.M : ℝ) / K))
    dsimp [e]
    nlinarith
  have he₀ : 0 ≤ e := by unfold e; positivity
  have hη : e * B / (1 - e) ≤ B := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - e)).mpr
    nlinarith [mul_nonneg hB₀ (sub_nonneg.mpr he)]
  have hη' : e * B / (1 - e) ≤ 2 * B ^ 2 * Real.exp (-(X.M : ℝ) / K) := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - e)).mpr
    have hden : (1 / 2 : ℝ) ≤ 1 - e := by linarith
    have hh := mul_le_mul_of_nonneg_left hden
      (by positivity : 0 ≤ 2 * B ^ 2 * Real.exp (-(X.M : ℝ) / K))
    unfold e
    nlinarith
  have hQsmall (c : ℝ) (hc : c ≤ 10400 * C ^ 2 + 162 + 9 ^ 9 * K) : 2 * c ≤ Q := by
    rw [hQeq]
    linarith
  have hU := small_polynomial_u X (m + 60) 0 Q 162 (by omega) hQ (by norm_num)
    (hQsmall _ (by linarith)) hX
  have hμ := small_polynomial_u X (m + 60) m Q (9 ^ 9 * K) (by omega) hQ
    (by positivity) (hQsmall _ (by linarith)) hX
  have hμ₀ := small_polynomial_u X (m + 60) m Q K (by omega) hQ
    (by linarith) (hQsmall _ (by nlinarith [hK, hC.le, sq_nonneg C])) hX
  have hA := small_polynomial_u X (m + 60) (16 + m) Q (10400 * C ^ 2) (by omega) hQ
    (by positivity) (hQsmall _ (by linarith)) hX
  have hE := tail_small X (m + 60) 24 Q K (512 * C ^ 3) (by omega) hQ
    (by linarith) hQK (by positivity) hQC₃ hX
  have ha' : 650 * B ^ 2 * X.big ^ m * X.u ≤ 1 / 16 := by
    calc
      _ ≤ 650 * (C * X.big ^ 8) ^ 2 * X.big ^ m * X.u := by gcongr
      _ = (10400 * C ^ 2 * X.big ^ (16 + m) * X.u) / 16 := by
        rw [pow_add, mul_pow, ← pow_mul]
        ring
      _ ≤ _ := by linarith
  have he'' : 16 * B * (e * B / (1 - e)) ≤ 1 / 16 := by
    calc
      _ ≤ 16 * B * (2 * B ^ 2 * Real.exp (-(X.M : ℝ) / K)) := by gcongr
      _ = 32 * B ^ 3 * Real.exp (-(X.M : ℝ) / K) := by ring
      _ ≤ 32 * (C * X.big ^ 8) ^ 3 * Real.exp (-(X.M : ℝ) / K) := by gcongr
      _ = (512 * C ^ 3 * X.big ^ 24 * Real.exp (-(X.M : ℝ) / K)) / 16 := by
        rw [mul_pow, ← pow_mul]
        ring
      _ ≤ _ := by linarith
  have hM : 100 * X.g.side ≤ X.M := by
    have hQL : 500 * (L : ℝ) ≤ Q := by rw [hQeq]; linarith
    exact_mod_cast (show 100 * (X.g.side : ℝ) ≤ X.M by
      linarith [hQL.trans hX.range.1, show (X.g.side : ℝ) ≤ 5 * L by exact_mod_cast hside])
  refine ⟨hM, by simpa using hU, by linarith, hμ₀, he, hη, ?_⟩
  calc
    _ = 650 * B ^ 2 * X.big ^ m * X.u + 16 * B * (e * B / (1 - e)) := by ring
    _ ≤ 1 / 8 := by linarith

theorem analyticBudget_le (n : ℕ) (hn : 3 ≤ n) (b B e : ℝ) (hb : 1 ≤ b)
    (hB : 1 ≤ B) (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    stateBudget n b B e ≤ budgetConstant n * b * B ^ 4 * (e * B / (1 - e)) := by
  let η := e * B / (1 - e)
  have hden : 0 < 1 - e := by linarith
  have hη : 0 ≤ η := div_nonneg (mul_nonneg he (zero_le_one.trans hB)) hden.le
  have hB₀ := zero_le_one.trans hB
  have hb₀ := zero_le_one.trans hb
  have hBp : 1 ≤ B ^ 4 := one_le_pow₀ hB
  have hB₂ : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by decide)
  have hB₁ : B ≤ B ^ 4 := le_self_pow₀ hB (by decide)
  have hscalar : (1 + B * (Real.pi / 2)) * e / (1 - e) ≤ 3 * η := by
    have hpi := mul_le_mul_of_nonneg_left Real.pi_lt_four.le hB₀
    have hh : 1 + B * (Real.pi / 2) ≤ 3 * B := by linarith
    calc
      _ ≤ (3 * B) * e / (1 - e) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh he) (by linarith)
      _ = 3 * η := by unfold η; ring
  have hn₀ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : |((n : ℝ) - 1) / 2| ≤ (n : ℝ) + 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have htan : η * 50 + 2 * (4 * (η * 50) * (2 * (2 * B * 50)) ^ 2 +
      8 * (B * (η * 16)) * (2 * (2 * B * 50)) ^ 3) ≤ 3000000000 * B ^ 4 * η := by
    calc
      _ = 50 * η + 16000000 * B ^ 2 * η + 2048000000 * B ^ 4 * η := by ring
      _ ≤ 50 * B ^ 4 * η + 16000000 * B ^ 4 * η + 2048000000 * B ^ 4 * η := by
        have h₁ := mul_le_mul_of_nonneg_right hBp hη
        have h₂ := mul_le_mul_of_nonneg_right hB₂ hη
        linarith
      _ ≤ _ := by linarith [mul_nonneg (pow_nonneg hB₀ 4) hη]
  change |((n : ℝ) - 1) / 2| * ((1 + B * (Real.pi / 2)) * e / (1 - e)) +
    8 * (B * (η * 16)) +
    2 * (|b / 2| * (η * 50 + 2 * (4 * (η * 50) * (2 * (2 * B * 50)) ^ 2 +
      8 * (B * (η * 16)) * (2 * (2 * B * 50)) ^ 3))) ≤ _
  rw [abs_of_nonneg (by linarith : 0 ≤ b / 2)]
  calc
    _ ≤ ((n : ℝ) + 1) * (3 * η) + 128 * B * η + b * (3000000000 * B ^ 4 * η) := by
      have hs := mul_le_mul hn' hscalar (by positivity : 0 ≤ (1 + B * (Real.pi / 2)) * e / (1 - e))
        (by positivity : 0 ≤ (n : ℝ) + 1)
      have hh := mul_le_mul_of_nonneg_left htan hb₀
      linarith
    _ ≤ ((n : ℝ) + 1) * (3 * (b * B ^ 4 * η)) + 128 * (b * B ^ 4 * η) +
        b * (3000000000 * B ^ 4 * η) := by
      have h₁ : η ≤ b * B ^ 4 * η :=
        le_mul_of_one_le_left hη (one_le_mul_of_one_le_of_one_le hb hBp)
      have h₂ : B * η ≤ b * B ^ 4 * η := by
        apply mul_le_mul_of_nonneg_right _ hη
        exact hB₁.trans (le_mul_of_one_le_left (by positivity) hb)
      nlinarith
    _ = (3 * ((n : ℝ) + 1) + 128 + 3000000000) * (b * B ^ 4 * η) := by ring
    _ ≤ _ := by
      unfold budgetConstant
      calc
        _ ≤ (10 ^ 10 * ((n : ℝ) + 1)) * (b * B ^ 4 * η) :=
          mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        _ = _ := by ring

theorem siteBudget_tail_le {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (hn : 3 ≤ n)
    (t K : ℝ) (ht : 0 ≤ t) (hK : 1 ≤ K) (hb : 1 ≤ X.b)
    (hbig : 1 ≤ X.big) (hp : 0 ≤ X.p)
    (he : residualPrice X.toStepData t ^ 2 * K * Real.exp (-(X.M : ℝ) / K) ≤ 1 / 2) :
    2 * labelBudget (X := X) K (residualPrice X.toStepData t) * (40401 * X.big ^ 2) ≤
      residualOutputK n t K * X.big ^ 52 * X.b *
        Real.exp (-(X.M : ℝ) / residualOutputK n t K) := by
  let B := residualPrice X.toStepData t ^ 2 * K
  let e := B * Real.exp (-(X.M : ℝ) / K)
  let C := matrixConstant t K
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (residualPrice_ge_one _ t ht)) hK
  have he₀ : 0 ≤ e := by dsimp [e]; positivity
  have hη : e * B / (1 - e) ≤ 2 * B ^ 2 * Real.exp (-(X.M : ℝ) / K) := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - e)).mpr
    have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - e by linarith)
      (by positivity : 0 ≤ 2 * B ^ 2 * Real.exp (-(X.M : ℝ) / K))
    unfold e
    nlinarith
  have hB' : B ≤ C * X.big ^ 8 := matrix_bound X.toStepData t K ht hK hbig hp
  have hbudget := (analyticBudget_le n hn X.b B e hb hB he₀ he).trans
    (mul_le_mul_of_nonneg_left hη (by unfold budgetConstant; positivity))
  have hbudget' : stateBudget n X.b B e ≤
      2 * budgetConstant n * X.b * B ^ 6 * Real.exp (-(X.M : ℝ) / K) := by
    refine hbudget.trans_eq ?_
    ring
  have hbudget'' : stateBudget n X.b B e ≤
      2 * budgetConstant n * X.b * C ^ 6 * X.big ^ 48 * Real.exp (-(X.M : ℝ) / K) := by
    refine hbudget'.trans ?_
    calc
      _ ≤ 2 * budgetConstant n * X.b * (C * X.big ^ 8) ^ 6 *
          Real.exp (-(X.M : ℝ) / K) := by unfold budgetConstant; gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  have hK' : K ≤ residualOutputK n t K := le_max_left _ _
  have he' : Real.exp (-(X.M : ℝ) / K) ≤
      Real.exp (-(X.M : ℝ) / residualOutputK n t K) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (zero_lt_one.trans_le hK) hK'
  unfold labelBudget
  change 2 * (40320 * (25 * X.big ^ 2) * stateBudget n X.b B e) * (40401 * X.big ^ 2) ≤ _
  calc
    _ ≤ 2 * (40320 * (25 * X.big ^ 2) *
      (2 * budgetConstant n * X.b * C ^ 6 * X.big ^ 48 * Real.exp (-(X.M : ℝ) / K))) *
      (40401 * X.big ^ 2) := by gcongr
    _ = (2 * 40320 * 25 * 40401 * (2 * budgetConstant n) * C ^ 6) *
        X.big ^ 52 * X.b * Real.exp (-(X.M : ℝ) / K) := by ring
    _ ≤ _ := by
      refine mul_le_mul ?_ he' (Real.exp_nonneg _) ?_
      · apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hb)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hbig) _)
        exact le_max_right _ _
      · exact mul_nonneg (mul_nonneg (zero_le_one.trans (hK.trans hK'))
          (pow_nonneg (zero_le_one.trans hbig) _)) (zero_le_one.trans hb)

end SigmaModel.ResidualWalks



