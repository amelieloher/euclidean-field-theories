module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real

/-!
# Closing the tail bootstrap

The finite envelope and the two small coefficients are the ones in
Step 4 of the proof of Proposition 5.10.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Energy

public theorem choose_large_time_factor {α C B : ℝ} {q : ℕ} (hαq : α < q) :
    ∃ A : ℝ, 1 ≤ A ∧ B ≤ A ∧ C * A ^ (α - q) ≤ 1 / 4 := by
  have ht : Tendsto (fun x : ℝ => C * x ^ (α - q)) atTop (𝓝 0) := by
    have H := (tendsto_rpow_neg_atTop (sub_pos.mpr hαq)).const_mul C
    simpa only [neg_sub, mul_zero] using H
  have he : ∀ᶠ x in atTop, C * x ^ (α - q) < 1 / 4 :=
    ht.eventually_lt_const (by norm_num)
  obtain ⟨A, hA⟩ := eventually_atTop.1 he
  refine ⟨max (max 1 B) A, ?_, ?_, (hA _ (le_max_right _ _)).le⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)

public theorem choose_small_coupling {α C A : ℝ} (hα : 0 < α) (hC : 0 < C) (hA : 0 < A) :
    ∃ U : ℝ, 0 < U ∧ ∀ u ∈ Ioc 0 U, C * (u * A) ^ α ≤ 1 / 4 := by
  let k := (1 / (4 * C)) ^ α⁻¹
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨k / A, div_pos hk hA, fun u hu => ?_⟩
  have h := (le_div_iff₀ hA).mp hu.2
  calc
    _ ≤ C * k ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg hu.1.le hA.le) h hα.le) hC.le
    _ = _ := by
      dsimp only [k]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (4 * C)),
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
      field_simp

public theorem close_tail_envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I : Set ℝ} (hI : I.Nonempty) (X : ℝ → Ω → ℝ)
    {α A : ℝ} (hα : 0 < α) (hA : 1 ≤ A)
    (hbounded : ∃ B, 0 < B ∧ ∀ r ∈ I, ∀ᵐ h ∂μ, X r h ≤ B)
    (hcontract : ∀ M : ℝ, 1 ≤ M →
      (∀ r ∈ I, ∀ K > 0, μ {h | K < X r h} ≤ ENNReal.ofReal (M / K ^ α)) →
      ∀ r ∈ I, ∀ K ≥ A, K ^ α * μ.real {h | K < X r h} ≤ M / 2) :
    ∀ r ∈ I, ∀ K > 0, μ {h | K < X r h} ≤ ENNReal.ofReal (A ^ α / K ^ α) := by
  let S := {M : ℝ | ∃ r ∈ I, ∃ K > 0, M = K ^ α * μ.real {h | K < X r h}}
  obtain ⟨B, hB, hX⟩ := hbounded
  have hS : BddAbove S := by
    refine ⟨B ^ α, ?_⟩
    rintro z ⟨r, hr, K, hK, rfl⟩
    by_cases hKB : K ≤ B
    · exact (mul_le_of_le_one_right (Real.rpow_nonneg hK.le _) measureReal_le_one).trans
        (Real.rpow_le_rpow hK.le hKB hα.le)
    · have hnull : μ {h | K < X r h} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hX r hr] with h hh
        exact not_lt.mpr (hh.trans (le_of_not_ge hKB))
      simp only [measureReal_def, hnull, ENNReal.toReal_zero, mul_zero]
      exact Real.rpow_nonneg hB.le _
  have hne : S.Nonempty := by
    obtain ⟨r, hr⟩ := hI
    exact ⟨_, r, hr, 1, one_pos, rfl⟩
  let M := max 1 (sSup S)
  have hM : 1 ≤ M := le_max_left _ _
  have hb (r : ℝ) (hr : r ∈ I) (K : ℝ) (hK : 0 < K) :
      K ^ α * μ.real {h | K < X r h} ≤ M :=
    (le_csSup hS ⟨r, hr, K, hK, rfl⟩).trans (le_max_right _ _)
  have hto (r K N : ℝ) (hK : 0 < K) (h : K ^ α * μ.real {x | K < X r x} ≤ N) :
      μ {x | K < X r x} ≤ ENNReal.ofReal (N / K ^ α) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | K < X r x})]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hK α)).mpr (by simpa only [mul_comm, measureReal_def] using h)
  have htail (r : ℝ) (hr : r ∈ I) (K : ℝ) (hK : 0 < K) := hto r K M hK (hb r hr K hK)
  have hAα : 1 ≤ A ^ α := Real.one_le_rpow hA hα.le
  have hmax : M ≤ max (A ^ α) (M / 2) := by
    apply max_le (hAα.trans (le_max_left _ _))
    apply csSup_le hne
    rintro z ⟨r, hr, K, hK, rfl⟩
    by_cases hKA : A ≤ K
    · exact (hcontract M hM htail r hr K hKA).trans (le_max_right _ _)
    · exact ((mul_le_of_le_one_right (Real.rpow_nonneg hK.le _) measureReal_le_one).trans
        (Real.rpow_le_rpow hK.le (le_of_not_ge hKA) hα.le)).trans (le_max_left _ _)
  have hMA : M ≤ A ^ α := by
    rcases le_max_iff.mp hmax with h | h
    · exact h
    · linarith only [h, hM, hAα]
  exact fun r hr K hK => hto r K _ hK ((hb r hr K hK).trans hMA)

public theorem scaled_tail_arithmetic {μtail : ℝ≥0∞} (hμtail : μtail ≤ 1)
    {q : ℕ} {α K G T H A u M Cbad Cgood : ℝ}
    (hαq : α < q) (hK : 0 < K) (hG : 0 < G) (hT : 0 < T) (hH : 1 ≤ H)
    (hA : 1 ≤ A) (hAT : K * T = A) (hu : 0 < u) (hM : 0 ≤ M)
    (hCbad : 0 ≤ Cbad) (hCgood : 0 ≤ Cgood)
    (h : ENNReal.ofReal ((K * G) ^ q) * μtail ≤
      ENNReal.ofReal ((K * G) ^ q) * ENNReal.ofReal (Cbad * M * (u * T) ^ α) +
        ENNReal.ofReal (Cgood * (G / (T * H)) ^ q * M * (T * H) ^ α)) :
    K ^ α * μtail.toReal ≤ M * (Cbad * (u * A) ^ α + Cgood * A ^ (α - q)) := by
  let W := T * H
  have hH₀ := zero_lt_one.trans_le hH
  have hW : 0 < W := mul_pos hT hH₀
  have hKG : 0 < K * G := mul_pos hK hG
  have hKGq : 0 < (K * G) ^ q := pow_pos hKG _
  have hbad₀ : 0 ≤ Cbad * M * (u * T) ^ α := by
    exact mul_nonneg (mul_nonneg hCbad hM) (Real.rpow_nonneg (mul_nonneg hu.le hT.le) _)
  have hgood₀ : 0 ≤ Cgood * (G / W) ^ q * M * W ^ α := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hCgood (pow_nonneg (div_nonneg hG.le hW.le) _)) hM)
      (Real.rpow_nonneg hW.le _)
  have hf : μtail ≠ ⊤ := ne_of_lt (hμtail.trans_lt ENNReal.one_lt_top)
  rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul hKGq.le,
    ← ENNReal.ofReal_mul hKGq.le,
    ← ENNReal.ofReal_add (mul_nonneg hKGq.le hbad₀) hgood₀] at h
  have ht : (K * G) ^ q * μtail.toReal ≤
      (K * G) ^ q * (Cbad * M * (u * T) ^ α) +
        Cgood * (G / W) ^ q * M * W ^ α :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hKGq.le hbad₀) hgood₀)).mp h
  have hdiv := (le_div_iff₀ hKGq).mpr ((mul_comm _ _).le.trans ht)
  calc
    K ^ α * μtail.toReal ≤ K ^ α * (((K * G) ^ q * (Cbad * M * (u * T) ^ α) +
        Cgood * (G / W) ^ q * M * W ^ α) / (K * G) ^ q) :=
      mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hK.le _)
    _ = M * (Cbad * (u * A) ^ α + Cgood * (K * W) ^ (α - q)) := by
      rw [add_div, mul_add, show (K * G) ^ q * (Cbad * M * (u * T) ^ α) / (K * G) ^ q =
        Cbad * M * (u * T) ^ α by field_simp [hKGq.ne']]
      have h1 : K ^ α * (Cbad * M * (u * T) ^ α) = M * (Cbad * (u * A) ^ α) := by
        rw [← hAT, show u * (K * T) = K * (u * T) by ring,
          Real.mul_rpow hK.le (mul_nonneg hu.le hT.le)]
        ring
      rw [h1, mul_add]
      congr 1
      rw [Real.rpow_sub (mul_pos hK hW), Real.mul_rpow hK.le hW.le,
        Real.rpow_natCast, mul_pow, div_pow, mul_pow]
      field_simp [hK.ne', hG.ne', hW.ne']
      rw [mul_pow]
      dsimp only [W]
      rw [mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hCgood
      apply Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hA) _ (sub_nonpos.mpr hαq.le)
      rw [show K * W = (K * T) * H by dsimp [W]; ring, hAT]
      exact le_mul_of_one_le_right (zero_le_one.trans hA) hH

end KPZ.Energy
