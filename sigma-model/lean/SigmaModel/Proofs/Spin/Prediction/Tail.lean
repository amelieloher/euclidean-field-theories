module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Spin.Linear.Window
public import SigmaModel.Proofs.Spin.Smoothing.Geometry
public import SigmaModel.Proofs.Loc.Chords.Moments
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChords

/-!
# Exceptional chord events
L3535 and L3537–L3539. The chord tails are smaller than every fixed
inverse power even after summing over a lifted prediction square.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory
open scoped ENNReal

theorem superpolynomial_tail {c C M : ℝ} (hc : 0 < c) (hC : 0 < C)
    (K : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀,
      C*(1+Real.log b)^K * Real.exp (-c * Real.log b ^ (3/2 : ℝ)) ≤ b ^ (-M) := by
  let T := max 1 (((|M| + K + |Real.log C| + 1)/c)^2)
  refine ⟨Real.exp T, Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro b hb
  have hbpos := (Real.exp_pos T).trans_le hb
  have hs := Real.log_le_log (Real.exp_pos T) hb
  rw [Real.log_exp] at hs
  have hs₁ : 1 ≤ Real.log b := (le_max_left _ _).trans hs
  have hsqrt : (|M| + K + |Real.log C| + 1)/c ≤ Real.sqrt (Real.log b) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (zero_le_one.trans hs₁)]
    exact (le_max_right _ _).trans hs
  have hx : |M|+K+|Real.log C|+1 ≤ c * Real.sqrt (Real.log b) :=
    by simpa [mul_comm] using (div_le_iff₀ hc).mp hsqrt
  have hp : Real.log b ^ (3/2 : ℝ) = Real.log b * Real.sqrt (Real.log b) := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hlog : Real.log (1 + Real.log b) ≤ Real.log b := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+Real.log b)]
  have hC' : Real.log C ≤ |Real.log C| * Real.log b :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs₁)
  have hM : M ≤ |M| := le_abs_self _
  have hmult := mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ Real.log b)
  have hlogmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) K)
  have hMmul := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ Real.log b)
  rw [Real.rpow_def_of_pos hbpos]
  apply (Real.log_le_log_iff (by positivity : 0 <
    C*(1+Real.log b)^K * Real.exp (-c * Real.log b ^ (3/2 : ℝ))) (Real.exp_pos _)).mp
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_exp, Real.log_exp, hp]
  nlinarith only [hmult,hlogmul,hC',hMmul,hs₁]

theorem spinGood_measurable {S : Finset Lattice} {n : ℕ} (b a : ℝ) :
    MeasurableSet {q : Config S n | spinGood b a q} := by
  classical
  have he : {q : Config S n | spinGood b a q} =
      ⋂ e : S×S, ⋂ _ : e ∈ spinBonds S,
        {q | ‖(q e.2 : Amb n) - q e.1‖ ≤ a * spinNoise b * Real.log b^2} := by
    ext q
    simp [spinGood]
  rw [he]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    measurableSet_le (by fun_prop) measurable_const

theorem window_tail {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ {n : ℕ}, ∀ b ≥ b₀, ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 b)
      ∀ μ : Measure (Config S n),
        (∀ e ∈ spinBonds S, μ {q | Real.log b / 3 <
          Real.sqrt b * ‖(q e.2 : Amb n) - q e.1‖} ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.log b ^ (3/2 : ℝ)))) →
        μ {q | ¬ spinGood b 1 q} ≤ ENNReal.ofReal (b ^ (-M)) := by
  obtain ⟨b₀,hb₀,H⟩ := superpolynomial_tail (M := M) hc (show 0 < (5:ℝ)^4*C by positivity) 40
  refine ⟨max b₀ (Real.exp 1), hb₀.trans_le (le_max_left _ _), ?_⟩
  intro n b hb o S μ htail
  have hbpos : 0 < b := by linarith [hb₀.trans_le ((le_max_left _ _).trans hb)]
  have hlog : 1 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hb)
  have he (q : Config S n) (h : ¬ spinGood b 1 q) :
      q ∈ ⋃ e ∈ spinBonds S, {q : Config S n | Real.log b / 3 <
        Real.sqrt b * ‖(q e.2 : Amb n) - q e.1‖} := by
    unfold spinGood at h
    push Not at h
    obtain ⟨e, he, h⟩ := h
    have hg : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
    have hh := mul_lt_mul_of_pos_left h hg
    rw [one_mul, spinNoise, ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul] at hh
    have hlog' : Real.log b / 3 ≤ Real.log b ^ 2 := by nlinarith
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he,hlog'.trans_lt hh⟩⟩
  have hcard : ((spinBonds S).card : ℝ) ≤ 5^4 * (1+Real.log b)^40 := by
    have hs : (S.card : ℝ) ≤ (5 * Real.log b^10)^2 := by
      have hr := SpinLinearBounds.radius_le_of_log_ge_one hlog
      have hpow : 1 ≤ Real.log b^10 := one_le_pow₀ hlog
      -- The lifted square has (2r+1)^2 sites.
      change ((spinWindow o (spinRadius 1 b)).card : ℝ) ≤ _
      have he (j : Fin 2) : (Finset.Icc (o j - (spinRadius 1 b : ℤ))
          (o j + (spinRadius 1 b : ℤ))).card = 2 * spinRadius 1 b + 1 := by
        rw [Int.card_Icc]
        omega
      simp only [spinWindow, Fintype.card_piFinset, he, Fin.prod_univ_two]
      push_cast
      have hle : 2*(spinRadius 1 b : ℝ)+1 ≤ 5*Real.log b^10 := by linarith
      simpa only [pow_two] using (sq_le_sq₀ (by positivity) (by positivity)).2 hle
    have hbonds : (spinBonds S).card ≤ S.card^2 := by
      unfold spinBonds
      exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_prod, pow_two])
    have hc' : ((spinBonds S).card : ℝ) ≤ (S.card : ℝ)^2 := by exact_mod_cast hbonds
    calc
      _ ≤ ((5*Real.log b^10)^2)^2 := hc'.trans (pow_le_pow_left₀ (by positivity) hs 2)
      _ ≤ _ := by rw [← pow_mul, mul_pow, ← pow_mul]; norm_num; gcongr; linarith
  refine (measure_mono he).trans ?_
  refine (measure_biUnion_finset_le (μ := μ) _ _).trans ?_
  refine (Finset.sum_le_sum htail).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (5^4 * (1+Real.log b)^40) * (C * Real.exp (-c * Real.log b^(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (5^4*C)*(1+Real.log b)^40 * Real.exp (-c*Real.log b^(3/2:ℝ)) := by ring
    _ ≤ _ := H b ((le_max_left _ _).trans hb)

theorem bond_tail (Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < b₀ ∧
      ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (b : ℝ) (f : Ω → E),
      b₀ ≤ b → StronglyMeasurable f →
      (∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ Real.log b ^ (3/2 : ℝ) →
        eLpNorm f (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (Kc * (Real.sqrt p + 1) * spinNoise b)) →
      μ {q | Real.log b / 3 < Real.sqrt b * ‖f q‖} ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.log b ^ (3/2 : ℝ))) := by
  obtain ⟨c,C,b₀,hc,hC,hb₀,H,_⟩ := LocChords.proof.2 1 (2*Kc) (by norm_num) (by linarith)
  refine ⟨c,C,b₀,hc,hC,hb₀,?_⟩
  intro Ω E _ _ μ _ b f hb hf hm
  have hbpos : 0 < b := by linarith
  let Y := fun q => Real.sqrt b * ‖f q‖
  have hY : Measurable Y := measurable_const.mul hf.norm.measurable
  have hY₀ (q : Ω) : 0 ≤ Y q := by dsimp [Y]; positivity
  have h := H Ω μ b Y hb hY (fun p hp h₂ hmax => ?_)
  · simpa only [Y, abs_of_nonneg (hY₀ _)] using h
  · rw [LocChordWindow.moment_eq_weightedNorm μ measurable_const hY
      (by exact_mod_cast (show 0 < p by omega))]
    simp only [ENNReal.ofReal_one]
    rw [show (fun _ : Ω => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    change eLpNorm (Real.sqrt b • fun q => ‖f q‖) (ENNReal.ofReal (p:ℝ)) μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.sqrt_nonneg _),
      eLpNorm_norm _ hf.aestronglyMeasurable]
    have H := (mul_le_mul_right (hm p hp h₂ hmax) (ENNReal.ofReal (Real.sqrt b)))
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at H
    have he : Real.sqrt b * (Kc * (Real.sqrt p+1) * spinNoise b) = Kc*(Real.sqrt p+1) := by
      unfold spinNoise
      field_simp
    rw [he] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    have hroot : 1 ≤ Real.sqrt (p:ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    nlinarith [mul_nonneg (show 0 ≤ Kc by linarith) (sub_nonneg.mpr hroot),
      Real.exp_nonneg (-(1:ℝ)*Real.log b^8 / p)]

end SigmaModel.SpinPredictionBounds
