module

public import KPZ.Proofs.Sec05.Gauss.ProductEnvelope
public import KPZ.Proofs.Sec05.Gauss.SingularMoments
public import KPZ.Proofs.Sec05.Gauss.GaussianMomentBounds

/-!
The uniform Gaussian bounds needed for the oscillator mixed term and for
replacing the left disk product by one in the reference energy.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace KPZ

/-- Gaussian moments for the oscillator energy, the mass defect, and its
product with the singular contact weights. -/
public theorem gauss_disk_gaussian_bounds (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → 2 ≤ l.toReal →
      ∀ {h u ε : ℝ}, 0 < h → 0 < u → u ≤ 1 → 0 < ε →
      ∀ {χ : Plane → ℝ}, ContDiff ℝ ∞ χ → (∀ z, 0 ≤ gaussProfileCorrection χ z) →
      (∀ z : Plane, ‖z‖ ≤ 1 / 2 → gaussProfileCorrection χ z ≤
        K * u * (1 + Real.log (1 / max ‖z‖ h))) →
      ∀ c : GaussPair n → Plane,
      let μ := stdGaussian (GaussianConfigSpace n)
      let M := gaussDiskProduct l χ c
      let S (x : GaussianConfigSpace n) := 1 + ∑ e : GaussPair n, gaussPairWeight l ε c e x
      let W := gaussMixedWeight l ε c
      let E₀ (x : GaussianConfigSpace n) := M x ^ 2 * ‖x‖ ^ 2
      let E₁ (x : GaussianConfigSpace n) := (M x ^ 2 - 1) ^ 2 * (1 + ‖x‖) ^ 4
      let E₂ (x : GaussianConfigSpace n) := (M x - 1) * M x * (1 + ‖x‖) * (S x + W x)
      (Integrable E₀ μ ∧ (∫ x, E₀ x ∂μ) ≤ B) ∧
      (Integrable E₁ μ ∧ (∫ x, E₁ x ∂μ) ≤ B * u ^ 2) ∧
      (Integrable E₂ μ ∧ (∫ x, E₂ x ∂μ) ≤ B * u) := by
  classical
  let X := GaussianConfigSpace n
  let μ := stdGaussian X
  let N := Fintype.card (GaussPair n)
  let k := 12 * N + 1
  obtain ⟨C, hC, hC'⟩ := gauss_product_envelope_moments n hK k (by dsimp only [k]; omega)
  obtain ⟨A, hA, hA'⟩ := gauss_contact_moments n
  obtain ⟨B₂, hB₂, hB₂'⟩ := gauss_envelope_polynomial (E := X) 2
  obtain ⟨B₄, hB₄, hB₄'⟩ := gauss_envelope_polynomial (E := X) 4
  obtain ⟨B₃, hB₃, hB₃'⟩ := gauss_envelope_polynomial (E := X) 3
  let B₀ := (C + B₂) / 2
  let B₁ := (2 * (N : ℝ)) ^ 2 * ((C + B₄) / 2)
  let B₂' := (N : ℝ) * ((C + B₃) / 2 + (1 + 2 * A) / (3 / 2))
  let B := B₀ + B₁ + B₂'
  have h₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have h₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have h₂ : 0 ≤ B₂' := by dsimp only [B₂']; positivity
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro l hl₀ hl h u ε hh hu hu₁ hε χ hχ hψ hψb c
  dsimp only
  let Z := gaussFactorEnvelope l u χ c Finset.univ
  let M := gaussDiskProduct l χ c
  let t (x : X) := ∑ e : GaussPair n, gaussPairWeight l ε c e x
  let W := gaussMixedWeight l ε c
  have hM : Continuous M := continuous_finsetProd _ fun e _ =>
    (gauss_periodicFactor_smooth_pos hl hχ hψ e.1.1 e.1.2 (c e)).1.continuous
  obtain ⟨hZ, hZb⟩ := gauss_product_envelope l hu hu₁ hχ hψ c Finset.univ
  have hp (x : X) : 1 ≤ Z x ∧ 1 ≤ M x ∧ M x ≤ Z x ^ N ∧
      M x - 1 ≤ u * (N : ℝ) * Z x ^ N := by
    simpa only [Finset.card_univ, M, N, gaussDiskProduct, Z] using hZb x
  have hZ₀ (x : X) : 0 ≤ Z x := zero_le_one.trans (hp x).1
  have hM₀ (x : X) : 0 ≤ M x := zero_le_one.trans (hp x).2.1
  obtain ⟨hi, hI⟩ := hC' hl₀ hl hh hu hχ hψ hψb c Finset.univ (A := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun e _ => ⟨e.1.1, Or.inl rfl, fun _ _ => rfl⟩)
    (integrable_const 1)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hi hI
  have hT (e : GaussPair n) : Continuous (gaussPairWeight l ε c e) :=
    (gauss_periodicContactWeight_smooth hl hε).continuous.comp
      ((gaussPairDisplacement e.1.1 e.1.2).continuous.sub continuous_const)
  have ht : Continuous t := continuous_finsetSum _ fun e _ => hT e
  have hW : Continuous W := continuous_finsetSum _ fun p _ => (hT p.1).mul (hT p.2)
  have ht₀ (x : X) : 0 ≤ t x := Finset.sum_nonneg fun _ _ => gauss_periodicContactWeight_nonneg l hε _
  have hW₀ (x : X) : 0 ≤ W x := Finset.sum_nonneg fun p _ =>
    mul_nonneg (gauss_periodicContactWeight_nonneg l hε _) (gauss_periodicContactWeight_nonneg l hε _)
  have hpoly₂ := hB₂' (a := 2 * N) hZ (fun x => (hp x).1) (by dsimp only [k]; omega) hi hI
  have hpoly₄ := hB₄' (a := 4 * N) hZ (fun x => (hp x).1) (by dsimp only [k]; omega) hi hI
  have hpoly₃ := hB₃' (a := 6 * N) hZ (fun x => (hp x).1) (by dsimp only [k]; omega) hi hI
  have hZsq (x : X) : M x ^ 2 ≤ Z x ^ (2 * N) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (hM₀ x) (hp x).2.2.1 _
  have hDef (x : X) : M x ^ 2 - 1 ≤ (2 * (N : ℝ) * u) * Z x ^ (2 * N) := by
    rw [pow_mul']
    have H := mul_le_mul (hp x).2.2.2 (hp x).2.2.1 (hM₀ x)
      (mul_nonneg (mul_nonneg hu.le (Nat.cast_nonneg N)) (pow_nonneg (hZ₀ x) _))
    nlinarith only [H, sq_nonneg (M x - 1)]
  have hMM (x : X) : (M x - 1) * M x ≤ (u * (N : ℝ)) * Z x ^ (2 * N) := by
    rw [pow_mul']
    exact (mul_le_mul (hp x).2.2.2 (hp x).2.2.1 (hM₀ x)
      (mul_nonneg (mul_nonneg hu.le (Nat.cast_nonneg N)) (pow_nonneg (hZ₀ x) _))).trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · have H := gauss_dominated_integral ((hM.pow 2).mul (continuous_norm.pow 2)).aestronglyMeasurable
      hpoly₂.1 (fun x => mul_nonneg (sq_nonneg (M x)) (sq_nonneg ‖x‖)) (fun x =>
        mul_le_mul (hZsq x) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
          (sq_nonneg _) (pow_nonneg (hZ₀ x) _))
    exact ⟨H.1, H.2.trans (hpoly₂.2.trans (show B₀ ≤ B by dsimp only [B]; linarith))⟩
  · let Q (x : X) := Z x ^ (4 * N) * (1 + ‖x‖) ^ 4
    have H (x : X) : (M x ^ 2 - 1) ^ 2 * (1 + ‖x‖) ^ 4 ≤ (2 * (N : ℝ) * u) ^ 2 * Q x := by
      have hM₂ : 0 ≤ M x ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ (hp x).2.1)
      have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM₂ (hDef x) 2)
        (by positivity : 0 ≤ (1 + ‖x‖) ^ 4)
      refine H.trans_eq ?_
      dsimp only [Q]
      rw [mul_pow, ← pow_mul]
      rw [show 2 * N * 2 = 4 * N by omega, mul_assoc]
    have hm : Continuous (fun x : X => (M x ^ 2 - 1) ^ 2 * (1 + ‖x‖) ^ 4) :=
      (((hM.pow 2).sub continuous_const).pow 2).mul
      ((continuous_const.add continuous_norm).pow 4)
    have h := gauss_dominated_integral hm.aestronglyMeasurable
      (hpoly₄.1.const_mul ((2 * (N : ℝ) * u) ^ 2)) (fun _ => by positivity) H
    refine ⟨h.1, h.2.trans ?_⟩
    rw [integral_const_mul]
    exact ((mul_le_mul_of_nonneg_left hpoly₄.2 (sq_nonneg _)).trans_eq (by
      dsimp only [B₁]; ring : (2 * (N : ℝ) * u) ^ 2 * ((C + B₄) / 2) = B₁ * u ^ 2)).trans
        (mul_le_mul_of_nonneg_right (show B₁ ≤ B by dsimp only [B]; linarith) (sq_nonneg _))
  · let P (x : X) := Z x ^ (2 * N) * (1 + ‖x‖)
    have hp₀ (x : X) : 0 ≤ P x := mul_nonneg (pow_nonneg (hZ₀ x) _) (by positivity)
    have hP : Measurable P := (hZ.pow_const _).mul (measurable_const.add continuous_norm.measurable)
    have he (x : X) : P x ^ (3 : ℕ) = Z x ^ (6 * N) * (1 + ‖x‖) ^ 3 := by
      dsimp only [P]
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    have hiP : Integrable (fun x => P x ^ (3 : ℕ)) μ := by simp_rw [he]; exact hpoly₃.1
    have hIP : (∫ x, P x ^ (3 : ℕ) ∂μ) ≤ (C + B₃) / 2 := by simp_rw [he]; exact hpoly₃.2
    have hct := hA' hl₀ hl hε c t (Or.inl rfl)
    have hcW := hA' hl₀ hl hε c W (Or.inr rfl)
    have hOne : Integrable (fun _ : X => (1 : ℝ) ^ (3 / 2 : ℝ)) μ := by
      simp only [Real.one_rpow]
      exact integrable_const 1
    have hPo := gauss_moment_product hP measurable_const hp₀ (fun _ => zero_le_one) hiP hOne
    have hPt := gauss_moment_product hP ht.measurable hp₀ ht₀ hiP hct.1
    have hPw := gauss_moment_product hP hW.measurable hp₀ hW₀ hiP hcW.1
    let J (x : X) := P x * 1 + P x * t x + P x * W x
    have hJ : Integrable J μ := (hPo.1.add hPt.1).add hPw.1
    have hJ' : (∫ x, J x ∂μ) ≤ (C + B₃) / 2 + (1 + 2 * A) / (3 / 2) := by
      have hJt : Integrable (fun x => P x * 1 + P x * t x) μ := hPo.1.add hPt.1
      change (∫ x, P x * 1 + P x * t x + P x * W x ∂μ) ≤ _
      rw [integral_add hJt hPw.1, integral_add hPo.1 hPt.1]
      have hPo' := hPo.2
      simp only [Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, one_mul] at hPo'
      linarith only [hIP, hPo', hPt.2, hPw.2, hct.2, hcW.2]
    have H (x : X) : (M x - 1) * M x * (1 + ‖x‖) * (1 + t x + W x) ≤
        (u * (N : ℝ)) * J x := by
      have hl' : 0 ≤ (1 + ‖x‖) * (1 + t x + W x) :=
        mul_nonneg (by positivity) (by linarith only [ht₀ x, hW₀ x])
      have H := mul_le_mul_of_nonneg_right (hMM x) hl'
      dsimp only [J, P]
      linarith only [H]
    have hE : Continuous (fun x : X => (M x - 1) * M x * (1 + ‖x‖) * (1 + t x + W x)) :=
      (((hM.sub continuous_const).mul hM).mul (continuous_const.add continuous_norm)).mul
      ((continuous_const.add ht).add hW)
    have h := gauss_dominated_integral hE.aestronglyMeasurable (hJ.const_mul (u * (N : ℝ)))
      (fun x => mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hp x).2.1) (hM₀ x))
        (by positivity)) (by linarith only [ht₀ x, hW₀ x])) H
    refine ⟨h.1, h.2.trans ?_⟩
    rw [integral_const_mul]
    exact ((mul_le_mul_of_nonneg_left hJ' (mul_nonneg hu.le (Nat.cast_nonneg N))).trans_eq
      (by dsimp only [B₂']; ring : u * (N : ℝ) * ((C + B₃) / 2 + (1 + 2 * A) / (3 / 2)) = B₂' * u)).trans
        (mul_le_mul_of_nonneg_right (show B₂' ≤ B by dsimp only [B]; linarith) hu.le)

end KPZ
