module

public import KPZ.Proofs.Sec06.ShortInitial.CoefficientBounds
import KPZ.Proofs.Sec06.ShortInitial.ProductTests

/-! Quantitative comparison of the two weights before taking marginals. -/

open Set
open scoped ENNReal

namespace KPZ.ShortInitial

private theorem product_difference {ι : Type} (I : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 2) (hg : ∀ i, |g i| ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hd : ∀ i, |f i - g i| ≤ ε) :
    |(∏ i ∈ I, f i) - ∏ i ∈ I, g i| ≤ 4 ^ I.card * ε := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hε]
  | insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hprod : |∏ i ∈ I, g i| ≤ 4 ^ I.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ =>
        (hg j).trans (by norm_num)
    rw [show f i * (∏ j ∈ I, f j) - g i * (∏ j ∈ I, g j) =
      f i * ((∏ j ∈ I, f j) - ∏ j ∈ I, g j) + (f i - g i) * (∏ j ∈ I, g j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) (by norm_num))
      (mul_le_mul (hd i) hprod (abs_nonneg _) hε)).trans ?_
    nlinarith only [show 0 ≤ (4 : ℝ)^I.card * ε by positivity]

private theorem ratio_difference {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {T : ℝ}, T ∈ Icc 0 1 →
      ∀ (R : ℝ) (x : Plane), ‖x‖ ≤ R →
      |ratio l T x - ratio ⊤ T x| ≤ K * l.toReal⁻¹ * Real.exp (R^2/C) := by
  obtain ⟨c, M, hc, hM, hh⟩ := Expansion.shortInitialRatio_comparison
  refine ⟨max (M/c) (64*C), lt_max_of_lt_left (by positivity), ?_⟩
  intro l hl hlt T hT R x hx
  have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
  have hpos : 0 < l.toReal := zero_lt_one.trans_le hL
  have he : 1 ≤ Real.exp (R^2/C) := Real.one_le_exp_iff.mpr (by positivity)
  have hsq : l.toReal ≤ l.toReal ^ 2 := by nlinarith
  by_cases h : ‖x‖ ≤ l.toReal / 4
  · have hb : Real.exp (-c*l.toReal^2) ≤ c⁻¹ * l.toReal⁻¹ := by
      rw [neg_mul, Real.exp_neg, ← mul_inv]
      apply inv_anti₀ (by positivity)
      exact (mul_le_mul_of_nonneg_left hsq hc.le).trans ((Real.add_one_le_exp _).trans' (le_add_of_nonneg_right zero_le_one))
    have hh' : |ratio l T x - ratio ⊤ T x| ≤ M * Real.exp (-c*l.toReal^2) := by
      simpa only [ratio, ite_eq_left hT, ite_eq_right hlt.ne, ↓reduceIte] using hh hl hlt hT x h
    refine (hh'.trans (mul_le_mul_of_nonneg_left hb hM.le)).trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) he)
  · have hR : l.toReal / 4 ≤ R := (le_of_not_ge h).trans hx
    have hu : |ratio l T x - ratio ⊤ T x| ≤ 4 := by
      obtain ⟨ha, hb⟩ := ratio_pos_le_two hl T x
      obtain ⟨hd, hf⟩ := ratio_pos_le_two (l := ⊤) le_top T x
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine hu.trans ?_
    have hsq' := pow_le_pow_left₀ (by positivity : 0 ≤ l.toReal / 4) hR 2
    calc
      _ ≤ 64*C * l.toReal⁻¹ * (R^2/C) := by
        field_simp
        nlinarith only [hsq, hsq']
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        ((Real.add_one_le_exp _).trans' (le_add_of_nonneg_right zero_le_one)) (by positivity) (by positivity)

private def factor (a : ObservationShape) (s : ℕ) (i : Fin (augmented a s).positions)
    (r : ℝ) : ℝ :=
  if i.val < s then r - 1
  else if s + a.initial ≤ i.val ∧ i.val < s + a.initial + a.initialShort then r else 1

private theorem weight_prod (a : ObservationShape) (s : ℕ) (l : ℝ≥0∞) (T : ℝ)
    (X : Fin (augmented a s).positions → Plane) :
    weight a s l T X = ∏ i, factor a s i (ratio l T (X i)) := by
  rw [split_product a s, weight, mul_comm]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    exact (ite_eq_left (show (extra a s i).val < s from i.isLt)).symm
  · apply Finset.prod_congr rfl
    intro i _
    have hi : (retained a s i).val = s + i.val := rfl
    unfold factor ObservationShape.group
    split_ifs <;> first | rfl | omega

public theorem weight_comparison {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {T : ℝ}, T ∈ Icc 0 1 →
      ∀ (a : ObservationShape) (s N : ℕ), (augmented a s).size ≤ N →
      ∀ X, |weight a s l T X - weight a s ⊤ T X| ≤
        4^N * K * l.toReal⁻¹ * Real.exp (radius ⊤ X ^ 2 / C) := by
  obtain ⟨K, hK, hd⟩ := ratio_difference hC
  refine ⟨K, hK, ?_⟩
  intro l hl hlt T hT a s N hs X
  have hb (p : ℝ≥0∞) (hp : 1 ≤ p) (i : Fin (augmented a s).positions) :
      |factor a s i (ratio p T (X i))| ≤ 2 := by
    obtain ⟨h₁, h₂⟩ := ratio_pos_le_two hp T (X i)
    unfold factor
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu (i : Fin (augmented a s).positions) : ‖X i‖ ≤ radius ⊤ X := by
    have he : lattice ⊤ = {0} := by ext x; simp [lattice]
    have hh := radius_coord ⊤ X i
    simpa only [torusNorm, he, Metric.infDist_singleton, dist_zero_right] using hh
  rw [weight_prod, weight_prod]
  let ε := K * l.toReal⁻¹ * Real.exp (radius ⊤ X ^ 2 / C)
  have hε : 0 ≤ ε := by unfold ε; positivity
  refine (product_difference _ _ _ (hb l hl) (hb ⊤ le_top) hε ?_).trans ?_
  swap
  · rw [Finset.card_univ, Fintype.card_fin, mul_assoc (4^N * K), mul_assoc, ← mul_assoc K]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by unfold ObservationShape.size at hs; omega)) hε
  · intro i
    have hh := hd hl hlt hT _ _ (hu i)
    unfold factor
    split_ifs
    · rw [sub_sub_sub_cancel_right]
      exact hh
    · exact hh
    · simpa only [sub_self, abs_zero] using hε

end KPZ.ShortInitial
