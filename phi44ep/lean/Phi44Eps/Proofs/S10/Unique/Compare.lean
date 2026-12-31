module

public import Phi44Eps.Proofs.S10.Unique.Mean
public import Phi44Eps.Statements.S10.Comparison
import Mathlib.Analysis.Calculus.MeanValue
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.Unique.Tests

/-!
# The functionals of two laws are close if the distance is small

Paper `paper/phi44eps.tex`, lines 3508–3534, the second part of Step 1 and Step 2 of the proof of Proposition 10.1. For `q ∈ C²_c(ℝ³)`, `|W(q) - W̃(q)| ≤ C_q dist` (line 3516): write `W(q) = ∫₀¹ dW(tq)[q] dt`, split the
direction into unit tests and use (e.src.point). For `q ∈ C_c(ℝ³)`, approximate by functions in `C²_c(ℝ³)` (line 3530); the error is at most `C_a η χ̄`, uniformly in the law.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedUnique

variable {ε : ℝ} {g g' : ℝ≥0∞} {lam lam' R R' : ℝ} {q : Space → ℝ}

theorem isCc_of_isC2c (hq : IsC2c q) : IsCc q := ⟨hq.1.continuous, hq.2⟩

theorem runningW_zero (H : IsLaw ε g lam R) : runningW ε g lam R 0 = 0 := by
  have h1 : IsProbabilityMeasure (cutLaw ε g lam R 0) := H.exists_zero.2.1
  have h2 (φ : Field) : fieldPairing (0 : Field) φ = 0 := by simp only [fieldPairing, Pi.zero_apply, zero_mul, tsum_zero]
  simp only [runningW, unitSource_zero, h2, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, Real.log_one]

private theorem integrable_pairing (H : IsLaw ε g lam R) {h v : Space → ℝ} (hh : IsCc h) (hv : IsCc v) :
    Integrable (fieldPairing (unitSource ε R v)) (cutLaw ε g lam R (unitSource ε R h)) :=
  (LogZ.isLocal_fieldPairing (Transfer.finite_unitSource H.pos hv.2)).integrable (H.exists_law hh).2

private theorem mean_sum (H : IsLaw ε g lam R) {h : Space → ℝ} (hh : IsCc h) {n : ℕ} (M : ℝ) {u : Fin n → Space → ℝ} (hu : ∀ j, IsCc (u j)) :
    mean ε g lam R h (∑ j, M • u j) = M * ∑ j, mean ε g lam R h (u j) := by
  have e (φ : Field) : fieldPairing (unitSource ε R (∑ j, M • u j)) φ = ∑ j, M * fieldPairing (unitSource ε R (u j)) φ := by
    simp only [fieldPairing, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun j _ => summable_of_hasFiniteSupport ((Transfer.finite_unitSource (ε := ε) H.pos (hu j).2).subset
      fun x hx hx' => hx (by simp only [hx', zero_mul, mul_zero]))]
    refine tsum_congr fun x => ?_
    simp only [unitSource, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [mean, e]
  rw [integral_finsetSum _ fun j _ => (integrable_pairing H hh (hu j)).const_mul M, mul_sum]
  exact sum_congr rfl fun j _ => integral_const_mul M _

private theorem multilinear (H : IsLaw ε g lam R) : IsMultilinearForm (jetForm ε R (logZJet ε g lam R) 1) :=
  Transfer.isMultilinear_jetForm H.one_le fun h hh => (logZIsLocalJet ε H.small g lam R H.param H.pos H.chi).2.1.linear 1 le_rfl h hh

private theorem formNorm_le_lawDistance : formNorm (jetForm ε R (logZJet ε g lam R) 1 - jetForm ε R' (logZJet ε g' lam' R') 1) ≤
    lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam R g' lam' R' := by
  have h1 : formNorm (jetForm ε R (logZJet ε g lam R) 1 - rotateForm (LinearIsometryEquiv.refl ℝ Space) (jetForm ε R' (logZJet ε g' lam' R') 1)) ≤
      ∑ l ∈ Finset.Icc 1 4, formNorm (jetForm ε R (logZJet ε g lam R) l - rotateForm (LinearIsometryEquiv.refl ℝ Space) (jetForm ε R' (logZJet ε g' lam' R') l)) :=
    single_le_sum (f := fun l => formNorm (jetForm ε R (logZJet ε g lam R) l - rotateForm (LinearIsometryEquiv.refl ℝ Space) (jetForm ε R' (logZJet ε g' lam' R') l)))
      (fun _ _ => zero_le) (by simp)
  refine (show _ ≤ _ from h1).trans ?_
  unfold lawDistance
  exact (le_add_of_nonneg_left zero_le).trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))

/-- For `q ∈ C²_c(ℝ³)`, `|dW(tq)[q] - dW̃(tq)[q]| ≤ C_q dist` for `|t| ≤ 1` (line 3510). -/
private theorem exists_mean_le (hq : IsC2c q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {g g' : ℝ≥0∞} {lam lam' R R' : ℝ}, IsLaw ε g lam R → IsLaw ε g' lam' R' → ∀ D : ℝ, 0 ≤ D →
    lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam R g' lam' R' ≤ ENNReal.ofReal D → ∀ t : ℝ, |t| ≤ 1 →
      |mean ε g lam R (t • q) q - mean ε g' lam' R' (t • q) q| ≤ C * D := by
  obtain ⟨n, M, c, u, hM, hu, hqu⟩ := exists_unit_tests hq
  obtain ⟨B, hB0, hB⟩ := exists_amplitude_bound hq
  obtain ⟨A, hA, hform⟩ := formPointBound 1 le_rfl
  have huc (j : Fin n) : IsCc (u j) := ⟨(hu j).1.continuous, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c j) 1) fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra h
    exact hz ((hu j).2 z (not_le.1 h))⟩
  refine ⟨M * (n * (A * (1 + B) ^ 40)), by positivity, fun {ε g g' lam lam' R R'} H H' D hD hdist t ht => ?_⟩
  have htq : IsCc (t • q) := ⟨hq.1.continuous.const_smul t, hq.2.smul_left (f := fun _ => t)⟩
  obtain ⟨hs, hamp⟩ := hB t ht
  set T : SourceForm 1 := jetForm ε R (logZJet ε g lam R) 1 - jetForm ε R' (logZJet ε g' lam' R') 1 with hT
  have hlin : IsMultilinearForm T := fun h hh p hp i v w a b hv hv' hw hw' => by
    simp only [hT, Pi.sub_apply]
    rw [multilinear H h hh p hp i v w a b hv hv' hw hw', multilinear H' h hh p hp i v w a b hv hv' hw hw']
    ring
  have h1 (j : Fin n) : |mean ε g lam R (t • q) (u j) - mean ε g' lam' R' (t • q) (u j)| ≤ A * (1 + B) ^ 40 * D := by
    have h2 := (hform T hlin (t • q) (fun _ => c j) (fun _ => u j) hs fun _ => hu j).trans (mul_le_mul_right (formNorm_le_lawDistance.trans hdist) _)
    have h3 : 0 ≤ A / (1 + configDiam fun _ : Fin 1 => c j) ^ 400 * (1 + ⨆ i : Fin 1, c2Amplitude (t • q) (c j)) ^ (40 * 1) := by
      have := (hamp (c j)).1
      have h4 : 0 ≤ configDiam fun _ : Fin 1 => c j := Metric.diam_nonneg
      rw [ciSup_const]
      positivity
    rw [← ENNReal.ofReal_mul h3, ENNReal.ofReal_le_ofReal_iff (mul_nonneg h3 hD)] at h2
    rw [mean_eq_jetForm, mean_eq_jetForm]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hD)
    rw [ciSup_const]
    have h4 : configDiam (fun _ : Fin 1 => c j) = 0 := by simp [configDiam]
    rw [h4, add_zero, one_pow, div_one, mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [(hamp (c j)).1]) (by linarith [(hamp (c j)).2]) _) hA.le
  have h2 (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (H : IsLaw ε g lam R) : mean ε g lam R (t • q) q = M * ∑ j, mean ε g lam R (t • q) (u j) := by
    conv_lhs => rw [show mean ε g lam R (t • q) q = mean ε g lam R (t • q) (∑ j, M • u j) from by rw [← hqu]]
    exact mean_sum H htq M huc
  rw [h2 _ _ _ _ H, h2 _ _ _ _ H', ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos hM, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h1 j).trans_eq ?_)) hM.le
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For `q ∈ C²_c(ℝ³)`, `|W(q) - W̃(q)| ≤ C_q dist` (line 3516). -/
theorem exists_compare_C2 (hq : IsC2c q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {g g' : ℝ≥0∞} {lam lam' R R' : ℝ}, IsLaw ε g lam R → IsLaw ε g' lam' R' → ∀ D : ℝ, 0 ≤ D →
    lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam R g' lam' R' ≤ ENNReal.ofReal D → |runningW ε g lam R q - runningW ε g' lam' R' q| ≤ C * D := by
  obtain ⟨C, hC, h⟩ := exists_mean_le hq
  refine ⟨C, hC, fun {ε g g' lam lam' R R'} H H' D hD hdist => ?_⟩
  have hd (t : ℝ) := (hasDerivAt_runningW H isCc_zero (isCc_of_isC2c hq) t).sub (hasDerivAt_runningW H' isCc_zero (isCc_of_isC2c hq) t)
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C * D) (fun t _ => (hd t).hasDerivWithinAt) fun t ht => by
    rw [Real.norm_eq_abs, zero_add]
    exact h H H' D hD hdist t (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩)
  simpa only [Pi.sub_apply, zero_add, one_smul, zero_smul, runningW_zero H, runningW_zero H', sub_zero, Real.norm_eq_abs] using key

/-- `W` at two test functions in `C_c(ℝ³)`, uniformly in the law (line 3532). -/
theorem abs_runningW_sub_le (H : IsLaw ε g lam R) {q p : Space → ℝ} (hq : IsCc q) (hp : IsCc p) {a A η : ℝ} (hA : ∀ x, |q x| ≤ A) (hη : ∀ x, |p x - q x| ≤ η)
    (hqa : SupportedInCube a q) (hpa : SupportedInCube a p) : |runningW ε g lam R p - runningW ε g lam R q| ≤ 27 * max a 1 ^ 3 * η * (A + η) * scaledChi ε g lam R := by
  have hv : IsCc (p - q) := ⟨hp.1.sub hq.1, hp.2.sub hq.2⟩
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := 27 * max a 1 ^ 3 * η * (A + η) * scaledChi ε g lam R)
    (fun t _ => (hasDerivAt_runningW H hq hv t).hasDerivWithinAt) fun t ht => ?_
  · simpa only [one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs] using key
  · rw [Real.norm_eq_abs]
    refine abs_mean_le H (IsCc.add_smul hq hv t) (fun x => ?_) (fun x hx => by rw [Pi.sub_apply, hqa x hx, hpa x hx, sub_zero]) hη
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add (hA x) ?_)
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans (hη x)

/-- For `q ∈ C_c(ℝ³)`, the functionals of two laws with bounded `χ̄` are close if the distance is small (line 3534). -/
theorem exists_compare (hq : IsCc q) (X : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {g g' : ℝ≥0∞} {lam lam' R R' : ℝ}, IsLaw ε g lam R → IsLaw ε g' lam' R' →
    scaledChi ε g lam R ≤ X → scaledChi ε g' lam' R' ≤ X → ∀ D : ℝ, 0 ≤ D → lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam R g' lam' R' ≤ ENNReal.ofReal D →
      |runningW ε g lam R q - runningW ε g' lam' R' q| ≤ δ + C * D := by
  obtain ⟨a, A, ha, hA0, hqa, hA⟩ := exists_cube hq
  set K := 27 * max a 1 ^ 3 * (A + 1) * |X| + 1 with hK
  have hK1 : 0 < K := by positivity
  set η := min 1 (δ / (2 * K)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨p, hp, hsupp, hpq⟩ := exists_approx hq hη0
  obtain ⟨C, hC, h⟩ := exists_compare_C2 hp
  refine ⟨C, hC, fun {ε g g' lam lam' R R'} H H' hX hX' D hD hdist => ?_⟩
  have hpa : SupportedInCube a p := fun x hx => by
    by_contra hne
    exact hsupp hne (hqa x hx)
  have h1 {g : ℝ≥0∞} {lam R : ℝ} (H : IsLaw ε g lam R) (hX : scaledChi ε g lam R ≤ X) : |runningW ε g lam R p - runningW ε g lam R q| ≤ δ / 2 := by
    refine (abs_runningW_sub_le H hq (isCc_of_isC2c hp) hA hpq hqa hpa).trans ?_
    calc 27 * max a 1 ^ 3 * η * (A + η) * scaledChi ε g lam R ≤ 27 * max a 1 ^ 3 * η * (A + 1) * |X| := by
          have := scaledChi_nonneg H
          have h2 : η ≤ 1 := min_le_left _ _
          have h3 := hX.trans (le_abs_self X)
          gcongr
      _ = η * (K - 1) := by rw [hK]; ring
      _ ≤ η * K := by gcongr; linarith
      _ ≤ δ / (2 * K) * K := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
  have h2 := abs_le.1 (h1 H hX)
  have h3 := abs_le.1 (h1 H' hX')
  have h4 := abs_le.1 (h H H' D hD hdist)
  exact abs_le.2 ⟨by linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2], by linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]⟩

end Phi44Eps.Proofs.FixedUnique
