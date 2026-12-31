module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Proofs.Sec09a.ForecastOne.Tests
import KPZ.Proofs.Sec09a.ForecastOne.Covariance
import KPZ.Proofs.Sec09a.ForecastOne.Entropy
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Forward unit-square forecasts

Combines the energy estimate, the local tests and the orthogonality bound
to prove the forward bound in Step 1 of the proof of Lemma 9.11.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.ForecastOne

private theorem lt_sum_matches {S : Finset ℕ} {n : ℕ}
    {p q r : ℕ → ℝ} {ε : ℝ} (hn : 0 < (n : ℝ))
    (hmatch : ∀ k ∈ S, p k ≤ q k + r k)
    (hbad : (n : ℝ)⁻¹ * (∑ k ∈ S, r k) ≤ ε / 2)
    (hgood : ε < (n : ℝ)⁻¹ * (∑ k ∈ S, p k)) :
    (n : ℝ) * (ε / 2) < ∑ k ∈ S, q k := by
  rw [inv_mul_eq_div, div_le_iff₀ hn] at hbad
  rw [inv_mul_eq_div, lt_div_iff₀ hn] at hgood
  have hs := Finset.sum_le_sum hmatch
  rw [Finset.sum_add_distrib] at hs
  linarith

private theorem sum_fourth_lower {S : Finset ℕ} {q : ℕ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hq : ∀ k ∈ S, 0 ≤ q k)
    (hs : (S.card : ℝ) * b ≤ ∑ k ∈ S, q k) :
    (S.card : ℝ) * b ^ 4 ≤ ∑ k ∈ S, q k ^ 4 := by
  have hpoint (k : ℕ) (hk : k ∈ S) : b ^ 4 + 4 * b ^ 3 * (q k - b) ≤ q k ^ 4 := by
    have hh : 0 ≤ (q k - b) ^ 2 * (q k ^ 2 + 2 * b * q k + 3 * b ^ 2) :=
      mul_nonneg (sq_nonneg _) (by have := hq k hk; positivity)
    nlinarith only [hh]
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hs))) hsum

private theorem convert_bound {n B n' c b s : ℝ}
    (hn : 0 < n) (hB : 0 < B) (hn' : 0 ≤ n') (hc : 0 < c) (hb : 0 < b)
    (h : c * (n * b ^ 4) ≤ s * Real.sqrt (n * (B * n'))) :
    1 ≤ (Real.sqrt B / (c * b ^ 4)) * s * Real.sqrt (n' / n) := by
  have hden : 0 < c * b ^ 4 := by positivity
  have he : Real.sqrt (n * (B * n')) / n = Real.sqrt B * Real.sqrt (n' / n) := by
    calc
      _ = Real.sqrt (n * (B * n')) / Real.sqrt (n ^ 2) := by rw [Real.sqrt_sq hn.le]
      _ = Real.sqrt (n * (B * n') / n ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = _ := by
        rw [show n * (B * n') / n ^ 2 = B * (n' / n) by field_simp, Real.sqrt_mul hB.le]
  have hh : c * b ^ 4 ≤ s * (Real.sqrt (n * (B * n')) / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn]
    convert h using 1
    ring
  rw [he] at hh
  have hfin : 1 ≤ s * (Real.sqrt B * Real.sqrt (n' / n)) / (c * b ^ 4) :=
    (le_div_iff₀ hden).2 (by simpa only [one_mul] using hh)
  convert hfin using 1
  ring

/-- Uniform forward estimate for lists with measurable fibers in the past noise. -/
public theorem forward_of (h1 : LocalTest.Stmt) (h2 : RoughBounds.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ N a n : ℕ, IsForecastRun N a n →
    ∀ (n' : ℝ) (K : ℕ → Ω → Finset (Fin 2 → ℤ)),
      (∀ k ω, ((K k ω).card : ℝ) ≤ n') →
      (∀ k ∈ Finset.Ico a (a + n), ∀ F, MeasurableSet[noiseSigma ξ (timeSlab 0 k)]
        {ω | K k ω = F}) →
      runAverage a n (fun k => (heightSampledLaw η d v P ξ N).real (listedEvent k (K k))) ≤
        ε + C * Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P) * Real.sqrt (n' / n) := by
  classical
  obtain ⟨C₀, _, hC₀, _, hrough⟩ := h2 η Cw hCw
  obtain ⟨Ctest, c, hCtest, hc, htests⟩ := cutTests_of h1 η Cw hCw
  let A := 4 * (8 * C₀ + 2 * Real.log (4 / 3))
  have hA : 0 < A := by
    have hlog : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
    dsimp only [A]
    positivity
  obtain ⟨D : ℕ, hD⟩ := exists_nat_ge (max 1 (4 * A / ε))
  have hDr : (0 : ℝ) < D := zero_lt_one.trans_le ((le_max_left _ _).trans hD)
  have hD₁ : (1 : ℝ) ≤ D := (le_max_left _ _).trans hD
  have hDn : 0 < D := by exact_mod_cast hDr
  have hcut : 2 * A / (D : ℝ) ^ 2 ≤ ε / 2 := by
    have hD₂ : 4 * A ≤ ε * D := by
      have hh := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hD)
      linarith only [hh]
    have hsqD : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith only [hD₁, sq_nonneg ((D : ℝ) - 1)]
    rw [div_le_iff₀ (sq_pos_of_pos hDr)]
    nlinarith only [hD₂, mul_le_mul_of_nonneg_left hsqD hε.le]
  let B := Ctest * ((2 * (D + 2) + 1 : ℝ) ^ 2 * ((2 * (2 * D + 1) + 1 : ℝ) ^ 2) ^ 2)
  have hB : 0 < B := by dsimp only [B]; positivity
  let C := Real.sqrt B / (c * (ε / 2) ^ 4)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ ξ hξ d v hw N a n hr n' K hK hKm
  let S := Finset.Ico a (a + n)
  let F := twoEndedHeight η d v ξ 0 N 0 0
  let Pstar := heightSampledLaw η d v P ξ N
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from le_trans (by decide) hr.1)
  have hn : 0 < n := by have := hr.1; have := hr.2.1; omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : S.card = n := by simp only [S, Nat.card_Ico, Nat.add_sub_cancel_left]
  obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (show P Set.univ ≠ 0 by simp)
  have hn' : 0 ≤ n' := (Nat.cast_nonneg (K 0 ω).card).trans (hK 0 ω)
  have hfst : MeasurePreserving Prod.fst Pstar P :=
    heightSampled_fst hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hN
  have hPstar : IsProbabilityMeasure Pstar := ⟨by
    calc
      Pstar Set.univ = (Pstar.map Prod.fst) Set.univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ]
        rfl
      _ = 1 := by rw [hfst.map_eq, measure_univ]⟩
  have hFr : MemLp F 2 P := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le
    le_top Ω P ξ hξ.toIsWhiteNoise 0 N (by linarith) 0 0 2 (by simp)
  have hNm : (N : ℝ) ≤ 8 * n := by exact_mod_cast hr.2.1
  have hF : -(∫ ω, F ω ∂P) ≤ (8 * C₀) * n := by
    have hr := (hrough d v hw.toWindow ⊤ le_top le_top Ω P ξ hξ 0 N (by linarith) 0 0).1
    change -C₀ * ((N : ℝ) - 0) ≤ ∫ ω, F ω ∂P at hr
    linarith [mul_le_mul_of_nonneg_left hNm hC₀.le]
  let g : Path → ℝ := fun f => runEnergy a n f / 4
  have hexp : (∫⁻ f, ENNReal.ofReal (Real.exp (g f)) ∂bridge 0 N 0 0) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) ^ (2 * n)) :=
    (freeRunEnergy hr).trans_eq (ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4 / 3) (2 * n)).symm
  obtain ⟨hgi, hge⟩ := heightSampled_entropy hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hN
    ((runEnergy_measurable a n).div_const 4) (fun f => div_nonneg (runEnergy_nonneg a n f) (by norm_num))
      (by positivity) hexp
  have hint : Integrable (fun p => runEnergy a n p.2) Pstar := by
    have he (p : Ω × Path) : 4 * g p.2 = runEnergy a n p.2 := by dsimp only [g]; ring
    exact (hgi.const_mul 4).congr (ae_of_all _ he)
  have henergy : (∫ p, runEnergy a n p.2 ∂Pstar) ≤ A * n := by
    have hg₄ (p : Ω × Path) : g p.2 = (1 / 4 : ℝ) * runEnergy a n p.2 := by
      dsimp only [g]
      ring
    change (∫ p, g p.2 ∂Pstar) ≤ _ at hge
    simp_rw [hg₄, integral_const_mul, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hge
    dsimp only [A]
    linarith only [hF, hge]
  let p (k : ℕ) := Pstar.real (listedEvent k (K k))
  let q (k : ℕ) := Pstar.real (matchEvent k D (K k))
  let r (k : ℕ) := Pstar.real {p | (D : ℝ) < increments k p.2}
  change runAverage a n p ≤ ε + C * Real.sqrt (variance F P) * Real.sqrt (n' / n)
  by_cases hp : runAverage a n p ≤ ε
  · exact hp.trans (le_add_of_nonneg_right (by positivity))
  have hbad : runAverage a n r ≤ ε / 2 :=
    (largeIncrement_average hn hDn hint henergy).trans hcut
  have hmatch (k : ℕ) (_ : k ∈ S) : p k ≤ q k + r k :=
    (measureReal_mono (μ := Pstar) (listed_subset_match_union k D (K k))).trans
      (measureReal_union_le _ _)
  have hs : (S.card : ℝ) * (ε / 2) ≤ ∑ k ∈ S, q k := by
    rw [hcard]
    exact (lt_sum_matches hnr hmatch hbad (lt_of_not_ge hp)).le
  have hfour := sum_fourth_lower (half_pos hε).le (fun k _ => measureReal_nonneg) hs
  have hv (k : ℕ) (hk : k ∈ S) := htests Ω P ξ hξ d v hw N a n k hr hk D n' (K k) (hK k) (hKm k hk)
  choose V hVm hV₂ hVz hVvar hVcov using hv
  let V' (k : ℕ) : Ω → ℝ := if h : k ∈ S then V k h else 0
  have hV' (k : ℕ) (hk : k ∈ S) : V' k = V k hk := dite_eq_left hk
  have hmean (k : ℕ) (hk : k ∈ S) : (∫ ω, V' k ω ∂P) = 0 := by
    rw [hV' k hk, ← integral_condExp (m := conditioning ξ k)
      (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)]
    rw [integral_congr_ae (hVz k hk)]
    exact integral_zero _ _
  have horth (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hij : i < j) :
      ∫ ω, V' i ω * V' j ω ∂P = 0 := by
    rw [hV' i hi, hV' j hj]
    exact zeroProduct_of_condExp (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
      (((hVm i hi).mono (reading_le_conditioning hij) le_rfl).stronglyMeasurable.aestronglyMeasurable)
      (hV₂ i hi) (hV₂ j hj) (hVz j hj)
  have hvar (k : ℕ) (hk : k ∈ S) : (∫ ω, V' k ω ^ 2 ∂P) ≤ B * n' := by
    rw [hV' k hk]
    exact hVvar k hk
  have hcov := sum_localTest_covariance hFr
    (fun k hk => by rw [hV' k hk]; exact hV₂ k hk) hmean horth hvar
  have hlow : c * ((n : ℝ) * (ε / 2) ^ 4) ≤ ∑ k ∈ S, ∫ ω, F ω * V' k ω ∂P := by
    have hh := mul_le_mul_of_nonneg_left hfour hc.le
    rw [hcard, Finset.mul_sum] at hh
    exact hh.trans (Finset.sum_le_sum (fun k hk => by
      rw [hV' k hk]
      exact hVcov k hk))
  rw [hcard] at hcov
  have hfinal := convert_bound hnr hB hn' hc (half_pos hε) (hlow.trans hcov)
  have hp₁ : runAverage a n p ≤ 1 := by
    change (n : ℝ)⁻¹ * (∑ k ∈ S, p k) ≤ _
    rw [inv_mul_eq_div, div_le_iff₀ hnr, one_mul, ← hcard]
    calc
      _ ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => measureReal_le_one
      _ = S.card := by simp
  exact hp₁.trans (hfinal.trans (le_add_of_nonneg_left hε.le))

end KPZ.ForecastOne
