module

public import KPZ.Proofs.Sec06.Expansion.FreeChain
import KPZ.Proofs.Sec06.Expansion.Substitution
import KPZ.Proofs.Sec06.Expansion.Replacement
import KPZ.Proofs.Sec06.Expansion.OutputEstimate
import KPZ.Proofs.Sec06.Expansion.Variation

/-! The two errors in the measure polynomial approximation, Step 2 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

/-- Assemble the substitution and replacement bounds with a common constant
for all degrees up to the truncation order. -/
public theorem approximation_error
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1)
    {N n K m : ℕ} (hm : m + 2 * K ≤ n)
    {u M e C c H : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hC : 1 ≤ C) (hH : 0 ≤ H)
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (O : (a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (A : ℕ → (p : ℕ) → PositionMeasures p)
    (B : (p : ℕ) → PositionMeasures p) (ν : PositionMeasures m)
    (hA : ∀ i p, IsProjectedMeasure l (A i p))
    (hB : ∀ p ≤ n, IsProjectedMeasure l (A N p - B p) ∧ IsSymmetricPositions (A N p - B p) ∧
      (A N p - B p) Set.univ = 0 ∧ weightedVariation (scheduleWeight l T N) (A N p - B p) ≤
        ENNReal.ofReal H)
    (hF : ∀ i p a, i < N → p + 2 * a ≤ n → a ≤ K →
      ∀ ρ : PositionMeasures (p + 2 * a), IsProjectedMeasure l ρ →
        IsProjectedMeasure l (F i p a ρ) ∧
        weightedVariation 1 (F i p a ρ) ≤
          ENNReal.ofReal (if a = 0 then 1 else M) * weightedVariation 1 ρ)
    (hF₀ : ∀ i p, i < N → p ≤ n → ∀ ρ : PositionMeasures p, IsProjectedMeasure l ρ →
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i + 1)) ρ (F i p 0 ρ))
    (hP : ∀ i p a, i < N → p + 2 * a ≤ n → 0 < a → a ≤ K →
      ∀ ρ : PositionMeasures (p + 2 * a), IsProjectedMeasure l ρ → IsSymmetricPositions ρ →
        IsProjectedMeasure l (F i p a ρ) ∧ IsSymmetricPositions (F i p a ρ) ∧
        F i p a ρ Set.univ = 0 ∧
        weightedVariation (scheduleWeight l T i) (F i p a ρ) ≤
          ENNReal.ofReal M * weightedVariation (scheduleWeight l T (i + 1)) ρ)
    (hmix : ∀ i L p, i + L ≤ N → p ≤ n → ∀ ρ : PositionMeasures p, IsProjectedMeasure l ρ →
      ρ Set.univ = 0 → weightedVariation (scheduleWeight l T i) (freeChain F i p L ρ) ≤
        ENNReal.ofReal (C * Real.exp (-c * L)) *
          weightedVariation (scheduleWeight l T (i + L)) ρ)
    (hstep : ∀ i p J, i < N → p + 2 * J ≤ n → J ≤ K →
      weightedVariation 1 (A i p -
        ∑ a ∈ Finset.range (J + 1), u ^ a • F i p a (A (i + 1) (p + 2 * a))) ≤
        ENNReal.ofReal (M * (u ^ (J + 1) + e)))
    (hO : ∀ a ≤ K, ∀ ρ : PositionMeasures (m + 2 * a), IsProjectedMeasure l ρ →
      weightedVariation 1 (O a ρ) ≤ ENNReal.ofReal M * weightedVariation 1 ρ)
    (hν : weightedVariation 1 (ν - ∑ a ∈ Finset.range (K + 1), u ^ a • O a (A 0 (m + 2 * a))) ≤
      ENNReal.ofReal (M * (u ^ (K + 1) + e))) :
    let E := M * (u ^ (K + 1) + e)
    let X : ℝ := 1 + N * (1 + K * M)
    let Y : ℝ := (1 + N) * (1 + K * (C * M * Real.exp c))
    weightedVariation 1 (ν - expansionPolynomial K u (observationPolynomialCoefficient F O B N)) ≤
      ENNReal.ofReal (E + (K + 1) * M *
        (X ^ (K + 1) * E + (K + 1) * Y ^ K * C * H * Real.exp (-c * N))) := by
  let E := M * (u ^ (K + 1) + e)
  let X : ℝ := 1 + N * (1 + K * M)
  let Y : ℝ := (1 + N) * (1 + K * (C * M * Real.exp c))
  let D : ℝ := (K + 1) * Y ^ K * C * H * Real.exp (-c * N)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hE : 0 ≤ E := by positivity
  have hX : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  have hY : 1 ≤ Y := by
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have hD : 0 ≤ D := by positivity
  have huPow (a : ℕ) : 0 ≤ u ^ a := pow_nonneg hu a
  dsimp only
  apply observationPolynomial_error hu hM (show 0 ≤ X ^ (K + 1) * E + D by positivity)
    hE F O (fun a => A 0 (m + 2 * a)) B ν hO hν
  intro a ha
  let p := m + 2 * a
  let J := K - a
  have hJ : J ≤ K := by omega
  have hp : p + 2 * J ≤ n := by omega
  obtain ⟨hproj, hbound⟩ :=
    interval_substitution F A hA hM hu hu₁ he hF hstep 0 N p J (zero_add _) hp hJ
  let Q₁ := expansionPolynomial J u (intervalCoefficient F (A N) 0 N p)
  let Q₂ := expansionPolynomial J u (intervalCoefficient F B 0 N p)
  let δ (b : ℕ) := intervalCoefficient F (fun q => A N q - B q) 0 N p b
  have hδ (b : ℕ) (hb : b ∈ Finset.range (J + 1)) :
      IsProjectedMeasure l (δ b) ∧ weightedVariation 1 (δ b) ≤
        ENNReal.ofReal (Y ^ K * C * H * Real.exp (-c * N)) := by
    have hb' : b ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    obtain ⟨hδ', _, _, hbδ⟩ := interval_replacement hl hlt hT hC hH hM F _ hB hF₀ hP hmix b
      (by omega) 0 N p (zero_add _) (by omega)
    refine ⟨hδ', (variation_le_scheduleVariation T 0 (δ b)).trans (hbδ.trans ?_)⟩
    apply ENNReal.ofReal_le_ofReal
    change Y ^ b * C * H * Real.exp (-c * N) ≤ _
    gcongr
    exact hb'.trans hJ
  have hs : Q₁ - Q₂ = ∑ b ∈ Finset.range (J + 1), u ^ b • δ b := by
    simp only [Q₁,Q₂,expansionPolynomial,intervalCoefficient_sub,δ,smul_sub,Finset.sum_sub_distrib]
  have hQ : IsProjectedMeasure l (Q₁ - Q₂) := by
    rw [hs]
    exact projected_sum _ _ (fun b hb => projected_smul (hδ b hb).1 _)
  have hQbound : weightedVariation 1 (Q₁ - Q₂) ≤ ENNReal.ofReal D := by
    rw [hs]
    apply (weightedVariation_sum 1 _ _).trans
    have hsum : (∑ b ∈ Finset.range (J + 1), weightedVariation 1 (u ^ b • δ b)) ≤
        ∑ _ ∈ Finset.range (J + 1), ENNReal.ofReal (Y ^ K * C * H * Real.exp (-c * N)) := by
      apply Finset.sum_le_sum
      intro b hb
      rw [weightedVariation_smul, abs_of_nonneg (huPow b)]
      exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ hu hu₁))
        (hδ b hb).2).trans_eq (one_mul _)
    apply hsum.trans
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (J + 1))]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    dsimp only [D]
    have hjk : (J : ℝ) ≤ K := by exact_mod_cast hJ
    calc
      _ ≤ ((K : ℝ) + 1) * (Y ^ K * C * H * Real.exp (-c * N)) :=
        mul_le_mul_of_nonneg_right (add_le_add_left hjk _) (by positivity)
      _ = _ := by ring
  change IsProjectedMeasure l (A 0 p - Q₂) ∧
    ENNReal.ofReal (u ^ a) * weightedVariation 1 (A 0 p - Q₂) ≤ _
  rw [show A 0 p - Q₂ = (A 0 p - Q₁) + (Q₁ - Q₂) by abel]
  refine ⟨projected_add (projected_sub (hA 0 p) hproj) hQ, ?_⟩
  apply (mul_le_mul' le_rfl (weightedVariation_add 1 _ _)).trans
  rw [mul_add]
  have hfirst : ENNReal.ofReal (u ^ a) * weightedVariation 1 (A 0 p - Q₁) ≤
      ENNReal.ofReal (X ^ (K + 1) * E) := by
    refine (mul_le_mul' le_rfl hbound).trans ?_
    rw [← ENNReal.ofReal_mul (huPow a)]
    apply ENNReal.ofReal_le_ofReal
    change u ^ a * (X ^ (J + 1) * M * (u ^ (J + 1) + e)) ≤ _
    have hEq : u ^ a * u ^ (J + 1) = u ^ (K + 1) := by
      rw [← pow_add, show a + (J + 1) = K + 1 by omega]
    calc
      _ = (X ^ (J + 1) * M) * (u ^ (K + 1) + u ^ a * e) := by
        linear_combination (X ^ (J + 1) * M) * hEq
      _ ≤ _ := by
        dsimp only [E]
        rw [← mul_assoc]
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (by omega)) hM
        · exact add_le_add_right (mul_le_of_le_one_left he (pow_le_one₀ hu hu₁)) _
        · positivity
        · positivity
  have hsecond : ENNReal.ofReal (u ^ a) * weightedVariation 1 (Q₁ - Q₂) ≤
      1 * ENNReal.ofReal D :=
    mul_le_mul' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ hu hu₁)) hQbound
  rw [one_mul] at hsecond
  refine (add_le_add hfirst hsecond).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ X ^ (K + 1) * E) hD]

end KPZ.Expansion
