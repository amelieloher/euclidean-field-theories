module

public import KPZ.Statements.Sec11.Units
public import KPZ.Statements.Sec11.Existence
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Sec11.Window.Laws
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Origin gain tails for Lemma 11.10 -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace KPZ.MeetingProof

public noncomputable section

/-- The probability of a gain of at least the indicated size at the origin. -/
@[expose] def originTail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (L : Ω → Landscape) (u : ℝ) : ℝ :=
  (P {ω | u ≤ landscapeGain (L ω) 0 1 zero_lt_one 0 0}).toReal

theorem ofReal_originTail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Ω → Landscape) (u : ℝ) :
    ENNReal.ofReal (originTail P L u) =
      P {ω | u ≤ landscapeGain (L ω) 0 1 zero_lt_one 0 0} :=
  ENNReal.ofReal_toReal (measure_ne_top P _)

end

private noncomputable def cut (n i : ℕ) : ℝ := (i : ℝ) / n

private theorem cut_lt {n i j : ℕ} (hn : 0 < n) (hij : i < j) : cut n i < cut n j :=
  div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hn)

private theorem cut_step (n i : ℕ) : cut n (i+1) = cut n i + 1 / (n : ℝ) := by
  simp only [cut, Nat.cast_add, Nat.cast_one, add_div]

private theorem sum_cut_le (L : Landscape) (n : ℕ) (hn : 0 < n)
    (hmax : ∀ s u t hsu hut, HasMaxCompositionAt L s u t hsu hut) :
    ∀ k (hk : 0 < k),
      (∑ i : Fin k, landscapeValue L (cut n i) (cut n (i+1))
        (cut_lt hn (Nat.lt_succ_self _)) 0 0) ≤
      landscapeValue L 0 (cut n k) (by simpa [cut] using cut_lt hn hk) 0 0 := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk
    cases k with
    | zero => simp [cut]
    | succ k =>
      rw [Fin.sum_univ_castSucc]
      refine (add_le_add_left (ih (Nat.succ_pos k)) _).trans ?_
      exact (hmax 0 (cut n (k+1)) (cut n (k+2))
        (by simpa [cut] using cut_lt hn (Nat.succ_pos k))
        (cut_lt hn (Nat.lt_succ_self _)) 0 0).1 0

private theorem origin_value_eq_gain (L : Landscape) (s t : ℝ) (hst : s < t) :
    landscapeValue L s t hst 0 0 = landscapeGain L s t hst 0 0 := by
  simp [landscapeGain]

private theorem origin_rescaled (Z : Landscape × LimitHeight) {r q : ℝ} (hr : 0 < r) :
    landscapeGain (rescaleLimit r q hr Z).1 0 1 zero_lt_one 0 0 =
      q⁻¹ * landscapeGain Z.1 0 r hr 0 0 := by
  simp only [← origin_value_eq_gain, landscapeValue, rescaleLimit, ContinuousMap.smul_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_zero, mul_one, smul_zero, smul_eq_mul]

private theorem cut_event_measurable {Ω : Type} (L : Ω → Landscape)
    {s t : ℝ} (hst : s < t) (q : ℝ) :
    MeasurableSet[landscapeSigma L (Icc s t)] {ω | q ≤ landscapeGain (L ω) s t hst 0 0} := by
  let st : {st : OrderedTimes // st.1.1 ∈ Icc s t ∧ st.1.2 ∈ Icc s t} :=
    ⟨⟨(s,t),hst⟩, left_mem_Icc.mpr hst.le, right_mem_Icc.mpr hst.le⟩
  have hm : Measurable[landscapeSigma L (Icc s t)] (fun ω => kernelSlice (L ω) st.1) :=
    measurable_iff_comap_le.mpr (le_iSup (fun st => MeasurableSpace.comap
      (fun ω => kernelSlice (L ω) st.1) inferInstance) st)
  apply measurableSet_le measurable_const
  simpa [← origin_value_eq_gain, Function.comp_def, st, kernelSlice, landscapeValue, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk] using
    (continuous_eval_const ((0,0) : Plane × Plane)).measurable.comp hm

private theorem subdivision_tail {η : Mollifier} {Cw : ℝ} (hw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hZ : IsStrongLimit η Cw P Z)
    (hmax : ∀ᵐ ω ∂P, ∀ s u t hsu hut, HasMaxCompositionAt (Z ω).1 s u t hsu hut)
    (n : ℕ) (hn : 0 < n) {q b : ℝ}
    (hun : ENNReal.ofReal b ≤ P {ω |
      q ≤ landscapeGain (Z ω).1 0 (1 / (n : ℝ)) (by positivity) 0 0}) :
    ENNReal.ofReal b ^ n ≤ P {ω | (n : ℝ) * q ≤ landscapeGain (Z ω).1 0 1 zero_lt_one 0 0} := by
  classical
  let I (i : Fin n) := Icc (cut n i) (cut n (i+1))
  let A (i : Fin n) := {ω | q ≤ landscapeGain (Z ω).1 (cut n i) (cut n (i+1))
    (cut_lt hn (Nat.lt_succ_self _)) 0 0}
  obtain ⟨hInd, _, htr, _⟩ :=
    ((strong_limit_exists_and_fixed_time_properties_holds η Cw hw).2 Ω P Z hZ).2.2.2
  have hd : Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j))) := by
    suffices h : ∀ i j : Fin n, i < j → Disjoint (interior (I i)) (interior (I j)) by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact h i j hlt
      · exact (h j i hgt).symm
    intro i j hij
    have hij' : i.val + 1 ≤ j.val := hij
    have ht : cut n (i+1) ≤ cut n j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hij') (Nat.cast_nonneg n)
    simp only [I, interior_Icc]
    exact disjoint_left.2 fun t hi hj => (not_lt_of_ge ht) (hj.1.trans hi.2)
  have hA (i : Fin n) : ENNReal.ofReal b ≤ P (A i) := by
    have he := WindowProof.measure_translate_eq hZ.choose_spec.2.1 (htr (cut n i) 0)
      (measurableSet_le measurable_const
        (WindowProof.measurable_gain_eval 0 (1 / (n : ℝ)) (by positivity) 0 0) :
        MeasurableSet {L : Landscape | q ≤ landscapeGain L 0 (1 / (n : ℝ)) (by positivity) 0 0})
    simp only [mem_ofPred_eq, WindowProof.gain_translate, zero_add, add_comm (1 / (n : ℝ)),
      ← cut_step] at he
    exact hun.trans_eq he.symm
  have hin := (hInd n I (fun _ => ordConnected_Icc) hd).meas_iInter
    (fun i => cut_event_measurable (fun ω => (Z ω).1) (cut_lt hn (Nat.lt_succ_self _)) q)
  calc
    ENNReal.ofReal b ^ n = ∏ _i : Fin n, ENNReal.ofReal b := by simp
    _ ≤ ∏ i : Fin n, P (A i) := Finset.prod_le_prod fun i _ => hA i
    _ = P (⋂ i, A i) := hin.symm
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [hmax] with ω hm hω
      have hs := sum_cut_le (Z ω).1 n hn hm n hn
      have hcut : cut n n = 1 := div_self (by exact_mod_cast hn.ne')
      have hsum : (n : ℝ) * q ≤ ∑ i : Fin n, landscapeValue (Z ω).1
          (cut n i) (cut n (i+1)) (cut_lt hn (Nat.lt_succ_self _)) 0 0 := by
        calc
          _ = ∑ _i : Fin n, q := by simp [nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun i _ => by
            rw [origin_value_eq_gain]
            exact mem_iInter.mp hω i
      simpa only [mem_ofPred_eq, ← origin_value_eq_gain, hcut] using hsum.trans hs

private theorem upper_origin_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Ω → Landscape} (hL : Measurable L) {B b u : ℝ}
    (hB : 0 ≤ B) (hb : 0 < b)
    (hm : (∫⁻ ω, ENNReal.ofReal (Real.exp (b * |landscapeGain (L ω) 0 1 zero_lt_one 0 0|)) ∂P)
      ≤ ENNReal.ofReal B) :
    originTail P L u ≤ B * Real.exp (-b * u) := by
  let f ω := landscapeGain (L ω) 0 1 zero_lt_one 0 0
  let g ω := ENNReal.ofReal (Real.exp (b * |f ω|))
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable).comp
      (measurable_const.mul ((WindowProof.measurable_gain_eval 0 1 zero_lt_one 0 0).comp hL).norm)
  have he : ENNReal.ofReal (Real.exp (b * u)) *
      P {ω | u ≤ f ω} ≤ ENNReal.ofReal B := by
    have hsub : {ω | u ≤ f ω} ⊆ {ω | ENNReal.ofReal (Real.exp (b * u)) ≤ g ω} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hω.trans (le_abs_self _)) hb.le))
    refine le_trans ?_ ((mul_meas_ge_le_lintegral hg (ENNReal.ofReal (Real.exp (b * u)))).trans hm)
    exact mul_le_mul_right (measure_mono hsub) _
  have hf : 0 < Real.exp (b * u) := Real.exp_pos _
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hf.le, ENNReal.toReal_ofReal hB] at ht
  change Real.exp (b * u) * originTail P L u ≤ B at ht
  rw [show -b * u = -(b * u) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ hf).2 (by linarith only [ht])

/-- The uniform two-sided bounds in Step 1 of the proof of Lemma 11.10. -/
public theorem origin_tail_bounds
    (h3 : strong_limit_rescale_and_moments.Stmt)
    (h4 : strong_limit_max_composition_all_times.Stmt)
    {η : Mollifier} {Cw δ cStar G : ℝ} (hw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
        ∀ u ≥ 1, originTail P (fun ω => (Z ω).1) u ∈ Ioc 0 1 ∧
          Real.exp (-u ^ 2 / c) ≤ originTail P (fun ω => (Z ω).1) u ∧
          originTail P (fun ω => (Z ω).1) u ≤ Real.exp (-c * u) / c := by
  obtain ⟨B, b, _, hB, hb, hunits⟩ := h3 η Cw δ cStar G hw hg
  have hBp : 0 < B := by linarith
  let β := min b 1
  have hβ : 0 < β := lt_min hb zero_lt_one
  have hβ₁ : β ≤ 1 := min_le_right _ _
  let D := 1 + (B ^ 2 + 1) * |Real.log β|
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  let c := min (min b B⁻¹) D⁻¹
  have hc : 0 < c := lt_min (lt_min hb (inv_pos.mpr hBp)) (inv_pos.mpr hD)
  have hcB : c ≤ B⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hcD : c ≤ D⁻¹ := min_le_right _ _
  have hcb : c ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hcInv : D ≤ c⁻¹ := (le_inv_comm₀ hc hD).mp hcD
  refine ⟨c, hc, hcD.trans (inv_le_one_of_one_le₀ hD₁), ?_⟩
  intro Ω _ P _ Z hZ u hu
  let L : Ω → Landscape := fun ω => (Z ω).1
  let q := limitSize P L
  obtain ⟨hr, hq1, hrat, hmoment, _, _⟩ := hunits Ω P Z hZ
  let n := ⌈(B * u) ^ 2⌉₊
  have hn : 0 < n := Nat.one_le_ceil_iff.mpr (by positivity)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let r := 1 / (n : ℝ)
  have hrp : 0 < r := by positivity
  have hr₁ : r ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using hn₁)
  have hq : 0 < q r hrp := (hr r hrp).2.1
  have hqr : (q r hrp)⁻¹ ≤ B * (n : ℝ) ^ cStar := by
    simpa [q, L, hq1, r, div_div_eq_mul_div, div_eq_mul_inv] using (hrat 1 r hrp hr₁).2
  have hqu : u ≤ (n : ℝ) * q r hrp := by
    have hs : B * u ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (Nat.le_ceil ((B * u) ^ 2))
    have hpow := Real.rpow_le_rpow_of_exponent_le hn₁ hg.2.2.1.le
    have hqr' := hqr.trans (mul_le_mul_of_nonneg_left hpow hBp.le)
    have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hi : (q r hrp)⁻¹ * u ≤ n := by
      calc
        _ ≤ (B * (n : ℝ) ^ (1 / 2 : ℝ)) * u :=
          mul_le_mul_of_nonneg_right hqr' (zero_le_one.trans hu)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) * (B * u) := by ring
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by rw [pow_two]; gcongr
        _ = _ := hsq
    have hj := mul_le_mul_of_nonneg_right hi hq.le
    rw [inv_mul_eq_div, div_mul_cancel₀ _ hq.ne'] at hj
    exact hj
  have hshort := (hunits Ω P (fun ω => rescaleLimit r (q r hrp) hrp (Z ω))
    (hr r hrp).2.2.2).2.2.2.2.1
  simp only [origin_rescaled, inv_mul_eq_div, le_div_iff₀ hq, one_mul] at hshort
  have hpow := subdivision_tail hw P hZ ((h4 η Cw hw Ω P Z hZ).mono fun _ h => h.1)
    n hn ((ENNReal.ofReal_le_ofReal (min_le_left b 1)).trans hshort)
  have hlow : β ^ n ≤ originTail P L u := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (show 0 ≤ originTail P L u from ENNReal.toReal_nonneg)).mp
    rw [ENNReal.ofReal_pow hβ.le, ofReal_originTail]
    exact hpow.trans (measure_mono fun ω hω => hqu.trans hω)
  have hnB : (n : ℝ) ≤ (B ^ 2 + 1) * u ^ 2 := by
    have hn' := Nat.ceil_lt_add_one (sq_nonneg (B * u))
    have hu' : 1 ≤ u ^ 2 := one_le_pow₀ hu
    nlinarith only [hn', hu']
  have hlβ : Real.log β ≤ 0 := Real.log_nonpos hβ.le hβ₁
  have hexp : Real.exp (-u ^ 2 / c) ≤ β ^ n := by
    rw [← Real.exp_log hβ, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      -u ^ 2 / c = -(u ^ 2 * c⁻¹) := by ring
      _ ≤ -(u ^ 2 * D) := neg_le_neg (mul_le_mul_of_nonneg_left hcInv (sq_nonneg u))
      _ ≤ (n : ℝ) * Real.log β := by
        dsimp [D]
        rw [abs_of_nonpos hlβ]
        nlinarith only [mul_le_mul_of_nonpos_right hnB hlβ, sq_nonneg u]
  have hup := upper_origin_tail P (u := u) hZ.choose_spec.2.1.fst hBp.le hb hmoment
  refine ⟨⟨(Real.exp_pos _).trans_le (hexp.trans hlow), ?_⟩, hexp.trans hlow, hup.trans ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one : P _ ≤ 1))
  · rw [div_eq_mul_inv]
    have hB' : B ≤ c⁻¹ := (le_inv_comm₀ hc hBp).mp hcB
    calc
      _ ≤ c⁻¹ * Real.exp (-b * u) := mul_le_mul_of_nonneg_right hB' (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [mul_comm (c⁻¹)]
        gcongr

end KPZ.MeetingProof
