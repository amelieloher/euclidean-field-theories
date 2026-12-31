module

public import YMFlow.M456.Statements.Common
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem E: the thresholds (13:437, 13:460)

With `θ' = θ₀/(2ς+24)` and `|ā - α| ≤ C/α`, every `2 ≤ R ≤ ā^{θ'}` has `R^{ς+12} ≤ 2α^{θ₀/2}`; hence the error
terms of (e.dualresidual) and (e.exteriorcov) are dominated by their main terms for large `α`.
-/

@[expose] public section

noncomputable section

open Filter

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow

/-- The exponent `θ' = θ₀/(2ς+24)`. -/
def thE (ς : ℝ) : ℝ := theta0 / (2 * ς + 24)

theorem thE_pos {ς : ℝ} (hς : 1 ≤ ς) : 0 < thE ς := by
  unfold thE theta0; positivity

theorem thE_le_one {ς : ℝ} (hς : 1 ≤ ς) : thE ς ≤ 1 := by
  unfold thE
  rw [div_le_one (by linarith)]
  have : theta0 ≤ 1 := by unfold theta0; norm_num
  linarith

/-- `R^{ς+12}α^{-θ₀} ≤ 2α^{-θ₀/2}` for `1 ≤ R ≤ A^{θ'}`, `0 < A ≤ 2α`. -/
theorem rpow_key {ς α A R : ℝ} (hς : 1 ≤ ς) (hα : 0 < α) (hA : 0 < A) (hA2 : A ≤ 2 * α) (hR : 1 ≤ R)
    (hRA : R ≤ A ^ thE ς) : R ^ (ς + 12) * α ^ (-theta0) ≤ 2 * α ^ (-(theta0 / 2)) := by
  have ht : 0 < theta0 := by unfold theta0; norm_num
  have ht1 : theta0 ≤ 1 := by unfold theta0; norm_num
  have h1 : R ^ (ς + 12) ≤ A ^ (theta0 / 2) := by
    calc R ^ (ς + 12) ≤ (A ^ thE ς) ^ (ς + 12) := Real.rpow_le_rpow (by linarith) hRA (by linarith)
      _ = A ^ (theta0 / 2) := by
        rw [← Real.rpow_mul hA.le]
        congr 1
        unfold thE
        field_simp
        ring
  have h2 : A ^ (theta0 / 2) ≤ 2 * α ^ (theta0 / 2) := by
    calc A ^ (theta0 / 2) ≤ (2 * α) ^ (theta0 / 2) := Real.rpow_le_rpow hA.le hA2 (by positivity)
      _ = 2 ^ (theta0 / 2) * α ^ (theta0 / 2) := Real.mul_rpow (by norm_num) hα.le
      _ ≤ 2 * α ^ (theta0 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hα.le _)
        calc (2 : ℝ) ^ (theta0 / 2) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
  calc R ^ (ς + 12) * α ^ (-theta0) ≤ 2 * α ^ (theta0 / 2) * α ^ (-theta0) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hα.le _)
    _ = 2 * α ^ (-(theta0 / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hα]; congr 2; ring

/-- The exponential lower bound of the side beats `4α + 1`. -/
theorem eventually_side (a : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ α : ℝ in atTop, 4 * α + 1 < Real.exp ((α / 2 - a) / κ) := by
  refine eventually_atTop.2 ⟨2 * (κ * (16 * κ + 16 * |a| + 2) + |a|), fun α hα => ?_⟩
  set x := (α / 2 - a) / κ with hx
  have ha := le_abs_self a
  have ha0 := abs_nonneg a
  have e : α = 2 * (κ * x + a) := by rw [hx]; field_simp; ring
  have hx1 : 16 * κ + 16 * |a| + 2 ≤ x := by
    rw [hx, le_div_iff₀ hκ]; linarith
  have h := Real.quadratic_le_exp_of_nonneg (x := x) (by linarith)
  have h2 : x * (8 * κ + 8 * |a| + 1) ≤ x ^ 2 / 2 := by nlinarith
  have h3 : |a| ≤ x * |a| := by nlinarith
  rw [e]
  nlinarith

/-- The facts of one level which the proof reads, for `α = β_m`, `A = ā_m` and the side `s`. -/
structure LevelNum (ς cT CT α A s : ℝ) : Prop where
  three_le : 3 ≤ A
  two_le : 2 ≤ A ^ thE ς
  lt_side : A ^ thE ς < (1 / 2) * (s - 1)
  quad : ∀ R : ℕ, 2 ≤ R → (R : ℝ) ≤ A ^ thE ς → (R : ℝ) ≤ α ^ theta0 ∧
    (1 + (R : ℝ)) ^ ς * α ^ (-theta0) ≤ 2 * 2 ^ ς * (R : ℝ) ^ (-8 : ℤ)
  test : ∀ R : ℕ, 2 ≤ R → (R : ℝ) ≤ A ^ thE ς → CT * (R : ℝ) ^ 8 ≤ α ^ theta0 ∧
    cT / 2 * (R : ℝ) ^ (-4 : ℤ) ≤
      cT * (R : ℝ) ^ (-4 : ℤ) - CT * (R : ℝ) ^ 8 * α ^ (-theta0) - CT * α ^ (-(1 / 2 : ℝ))

/-- The scalar bounds for one `R`, from `α^{-θ₀/2} ≤ η`. -/
theorem level_R {ς cT CT α A η : ℝ} (hς : 1 ≤ ς) (hCT : 0 < CT) (hα : 1 ≤ α) (hA : 0 < A)
    (hA2 : A ≤ 2 * α) (hη : α ^ (-(theta0 / 2)) ≤ η) (h1 : η ≤ 1 / 2) (h2 : 2 * CT * η ≤ 1)
    (h3 : 8 * CT * η ≤ cT) {R : ℕ} (hR : 2 ≤ R) (hRA : (R : ℝ) ≤ A ^ thE ς) :
    ((R : ℝ) ≤ α ^ theta0 ∧ (1 + (R : ℝ)) ^ ς * α ^ (-theta0) ≤ 2 * 2 ^ ς * (R : ℝ) ^ (-8 : ℤ)) ∧
    CT * (R : ℝ) ^ 8 ≤ α ^ theta0 ∧ cT / 2 * (R : ℝ) ^ (-4 : ℤ) ≤
      cT * (R : ℝ) ^ (-4 : ℤ) - CT * (R : ℝ) ^ 8 * α ^ (-theta0) - CT * α ^ (-(1 / 2 : ℝ)) := by
  have hα0 : 0 < α := by linarith
  have hr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hr1 : (1 : ℝ) ≤ R := by linarith
  have hr0 : (0 : ℝ) < R := by linarith
  have ht0 : 0 < theta0 := by unfold theta0; norm_num
  have key := (rpow_key hς hα0 hA hA2 hr1 hRA).trans (mul_le_mul_of_nonneg_left hη (by norm_num))
  set z := α ^ (-theta0) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos hα0 _
  have hzz : z * α ^ theta0 = 1 := by
    rw [hz, ← Real.rpow_add hα0, neg_add_cancel, Real.rpow_zero]
  have hmono : ∀ n : ℕ, n ≤ 12 → (R : ℝ) ^ n * z ≤ 2 * η := fun n hn => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hz0.le) key
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
    have : (n : ℝ) ≤ 12 := by exact_mod_cast hn
    linarith
  have hback : ∀ u : ℝ, u * z ≤ 1 → u ≤ α ^ theta0 := fun u hu => by
    have h := mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hα0.le theta0)
    rwa [mul_assoc, hzz, mul_one, one_mul] at h
  have hhalf : α ^ (-(1 / 2 : ℝ)) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hα (by unfold theta0; norm_num)
  refine ⟨⟨hback _ ?_, ?_⟩, hback _ ?_, ?_⟩
  · have := hmono 1 (by norm_num)
    rw [pow_one] at this
    linarith
  · have hς0 : 0 ≤ ς := by linarith
    have e1 : (1 + (R : ℝ)) ^ ς ≤ 2 ^ ς * (R : ℝ) ^ ς := by
      rw [← Real.mul_rpow (by norm_num) hr0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hς0
    have e2 : (R : ℝ) ^ ς * (R : ℝ) ^ 8 ≤ (R : ℝ) ^ (ς + 12) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith)
    have e3 : (R : ℝ) ^ ς * (R : ℝ) ^ 8 * z ≤ 2 :=
      (mul_le_mul_of_nonneg_right e2 hz0.le).trans (key.trans (by linarith))
    rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have e4 : ((R : ℝ) ^ (8 : ℤ)) = (R : ℝ) ^ 8 := by norm_cast
    rw [e4]
    have hp : (0 : ℝ) < 2 ^ ς := Real.rpow_pos_of_pos (by norm_num) _
    calc (1 + (R : ℝ)) ^ ς * z * (R : ℝ) ^ 8 ≤ 2 ^ ς * (R : ℝ) ^ ς * z * (R : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 hz0.le) (by positivity)
      _ = 2 ^ ς * ((R : ℝ) ^ ς * (R : ℝ) ^ 8 * z) := by ring
      _ ≤ 2 ^ ς * 2 := mul_le_mul_of_nonneg_left e3 hp.le
      _ = 2 * 2 ^ ς := by ring
  · have := mul_le_mul_of_nonneg_left (hmono 8 (by norm_num)) hCT.le
    linarith
  · have e4 : ((R : ℝ) ^ (-4 : ℤ)) = ((R : ℝ) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
    have h4 : 0 < (R : ℝ) ^ 4 := by positivity
    have f1 : (CT * (R : ℝ) ^ 8 * z + CT * α ^ (-(1 / 2 : ℝ))) * (R : ℝ) ^ 4 ≤ cT / 2 := by
      have g1 := mul_le_mul_of_nonneg_left (hmono 12 le_rfl) hCT.le
      have g2 := mul_le_mul_of_nonneg_left (hmono 4 (by norm_num)) hCT.le
      have g3 := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ CT * (R : ℝ) ^ 4)
      nlinarith
    have f2 : CT * (R : ℝ) ^ 8 * z + CT * α ^ (-(1 / 2 : ℝ)) ≤ cT / 2 * ((R : ℝ) ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h4]; exact f1
    rw [e4]
    linarith

/-- **The threshold**: for large `α` the facts `LevelNum` hold at every level. -/
theorem exists_levelNum {ς cT CT κ : ℝ} (hς : 1 ≤ ς) (hcT : 0 < cT) (hCT : 0 < CT) (hκ : 0 < κ) (a C : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ α A s : ℝ, T ≤ α → |A - α| ≤ C * α ^ (-((1 : ℕ) : ℝ)) →
      Real.exp ((α / 2 - a) / κ) ≤ s → LevelNum ς cT CT α A s := by
  have ht0 : 0 < theta0 / 2 := by unfold theta0; norm_num
  set η : ℝ := min (1 / 2) (min (1 / (2 * CT)) (cT / (8 * CT))) with hηd
  have hη0 : 0 < η := by positivity
  have h1 : η ≤ 1 / 2 := min_le_left _ _
  have h2 : 2 * CT * η ≤ 1 := by
    have : η ≤ 1 / (2 * CT) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h3 : 8 * CT * η ≤ cT := by
    have : η ≤ cT / (8 * CT) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_side a hκ).and
    ((tendsto_rpow_neg_atTop ht0).eventually_le_const hη0))
  refine ⟨max (max T₀ 6) (max (2 * C) (2 * 2 ^ (thE ς)⁻¹)),
    (by norm_num : (1 : ℝ) ≤ 6).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun α A s hα hA hs => ?_⟩
  have hαT : T₀ ≤ α := ((le_max_left _ _).trans (le_max_left _ _)).trans hα
  have hα6 : 6 ≤ α := ((le_max_right _ _).trans (le_max_left _ _)).trans hα
  have hαC : 2 * C ≤ α := ((le_max_left _ _).trans (le_max_right _ _)).trans hα
  have hα2 : 2 * 2 ^ (thE ς)⁻¹ ≤ α := ((le_max_right _ _).trans (le_max_right _ _)).trans hα
  obtain ⟨hside, hsmall⟩ := hT₀ α hαT
  have hα0 : 0 < α := by linarith
  have hA1 : |A - α| ≤ α / 2 := by
    refine hA.trans ?_
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hα0]
    nlinarith
  obtain ⟨hAl, hAu⟩ := abs_le.1 hA1
  have hA0 : 0 < A := by linarith
  have hA2 : A ≤ 2 * α := by linarith
  have hp := thE_pos hς
  refine ⟨by linarith, ?_, ?_, fun R hR hRA => ?_, fun R hR hRA => ?_⟩
  · have h : (2 : ℝ) ^ (thE ς)⁻¹ ≤ A := by linarith
    calc (2 : ℝ) = (2 ^ (thE ς)⁻¹) ^ thE ς := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hp.ne', Real.rpow_one]
      _ ≤ A ^ thE ς := Real.rpow_le_rpow (by positivity) h hp.le
  · have h : A ^ thE ς ≤ A := by
      calc A ^ thE ς ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (thE_le_one hς)
        _ = A := Real.rpow_one A
    linarith
  · exact (level_R hς hCT (by linarith) hA0 hA2 hsmall h1 h2 h3 hR hRA).1
  · exact (level_R hς hCT (by linarith) hA0 hA2 hsmall h1 h2 h3 hR hRA).2

end YMFlow.M456.Proofs.TheoremE
