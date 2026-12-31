module

public import KPZ.Proofs.Sec11.GoodScales.Calibration
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Nat

/-! Exponential bounds for the number of successful tests and the number spoiled by distant
windows. Each distant window is charged to its farthest spoiled candidate when bounding its
exponential moment. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.GoodScalesProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def e (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp t)

private theorem e_add (s t : ℝ) : e (s+t) = e s * e t := by
  rw [e, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg s)]
  rfl

private theorem e_zero : e 0 = 1 := by simp [e]

private theorem e_mono : Monotone e := fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

private theorem e_sum {ι : Type*} (A : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ A, f i) = ∏ i ∈ A, e (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, e_zero]
  | insert j A hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, e_add, ih]

omit [IsProbabilityMeasure P] in
private theorem e_markov {f : Ω → ℝ} (hf : Measurable f) {b A : ℝ}
    (h : (∫⁻ ω, e (f ω) ∂P) ≤ e A) :
    P {ω | b ≤ f ω} ≤ e (A-b) := by
  have he : Measurable (fun ω => e (f ω)) := by unfold e; fun_prop
  have hsub : {ω | b ≤ f ω} ⊆ {ω | e b ≤ e (f ω)} := fun _ hw => e_mono hw
  have hh := (mul_le_mul_of_nonneg_left (measure_mono hsub) (zero_le (a := e b))).trans
    ((mul_meas_ge_le_lintegral he (e b)).trans h)
  have hh' := mul_le_mul_of_nonneg_left hh (zero_le (a := e (-b)))
  rw [← mul_assoc, ← e_add, neg_add_cancel, e_zero, one_mul, ← e_add] at hh'
  simpa only [sub_eq_add_neg, add_comm A] using hh'

private def countTest {n : ℕ} (T : Fin n → Set Ω) (ω : Ω) : ℝ :=
  ∑ i, (T i).indicator (fun _ => (1 : ℝ)) ω

private theorem countTest_measurable {n : ℕ} {T : Fin n → Set Ω}
    (hT : ∀ i, MeasurableSet (T i)) : Measurable (countTest T) :=
  Finset.measurable_sum _ fun i _ => measurable_const.indicator (hT i)

private theorem tests_lower_tail {n : ℕ} {T : Fin n → Set Ω}
    (hT : ∀ i, MeasurableSet (T i)) (hi : iIndepSet T P) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hprob : ∀ i, ENNReal.ofReal p ≤ P (T i)) :
    P {ω | countTest T ω < p * n / 4} ≤ e (-(p*n/4)) := by
  let X := fun i : Fin n => (T i).indicator (fun _ => (1 : ℝ))
  have hm (i : Fin n) : Measurable (fun ω => e (-X i ω)) := by
    have hh : Measurable (X i) := measurable_const.indicator (hT i)
    unfold e
    fun_prop
  have hind : iIndepFun (fun i ω => e (-X i ω)) P :=
    (hi.iIndepFun_indicator (β := ℝ)).comp (fun _ x => e (-x)) (by intro i; unfold e; fun_prop)
  have hfac (i : Fin n) : (∫⁻ ω, e (-X i ω) ∂P) ≤ e (-p/2) := by
    have hb (ω : Ω) : e (-X i ω) ≤ (1/2 : ℝ≥0∞) + (T i)ᶜ.indicator (fun _ => (1/2 : ℝ≥0∞)) ω := by
      by_cases hw : ω ∈ T i
      · simp only [X, indicator_of_mem hw, indicator_of_notMem (show ω ∉ (T i)ᶜ from not_not_intro hw), add_zero]
        unfold e
        have h : Real.exp (-1) ≤ 1/2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
        exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num)
      · simp only [X, indicator_of_notMem hw, neg_zero, e_zero, indicator_of_mem (show ω ∈ (T i)ᶜ from hw)]
        rw [← two_mul]
        norm_num [ENNReal.mul_inv_cancel]
    have hcomp : P (T i)ᶜ ≤ ENNReal.ofReal (1-p) := by
      rw [measure_compl (hT i) (measure_ne_top P _), measure_univ]
      have he : (1 : ℝ≥0∞) - ENNReal.ofReal p = ENNReal.ofReal (1-p) := by
        rw [ENNReal.ofReal_sub _ hp, ENNReal.ofReal_one]
      rw [← he]
      exact tsub_le_tsub_left (hprob i) _
    calc
      _ ≤ ∫⁻ ω, (1/2 : ℝ≥0∞) + (T i)ᶜ.indicator (fun _ => (1/2 : ℝ≥0∞)) ω ∂P := lintegral_mono hb
      _ = 1/2 + (1/2 : ℝ≥0∞) * P (T i)ᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const (hT i).compl]
      _ ≤ 1/2 + (1/2 : ℝ≥0∞) * ENNReal.ofReal (1-p) := by gcongr
      _ = ENNReal.ofReal (1-p/2) := by
        have hh : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
        rw [← hh, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
          ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [Real.add_one_le_exp (-p/2)])
  have hmean : (∫⁻ ω, e (-countTest T ω) ∂P) ≤ e (-(p*n/2)) := by
    simp_rw [countTest, ← Finset.sum_neg_distrib, e_sum]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind hm]
    calc
      _ ≤ ∏ i : Fin n, e (-p/2) := Finset.prod_le_prod fun i _ => hfac i
      _ = _ := by
        rw [← e_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        ring
  have he := e_markov ((countTest_measurable hT).neg) (b := -(p*n/4)) hmean
  refine (measure_mono (show {ω | countTest T ω < p * n / 4} ⊆
    {ω | -(p*n/4) ≤ -countTest T ω} from fun ω h => (show -(p*n/4) ≤ -countTest T ω from neg_le_neg (show countTest T ω < p*n/4 from h).le))).trans ?_
  convert he using 2
  ring

private def spoilSet {n : ℕ} (pos : Fin n → ℕ) (k : ℕ) (φ : ℕ → ℝ) (j : ℕ) (ωj : ℝ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => k < Nat.dist (pos i) j ∧ φ (Nat.dist (pos i) j) < ωj

private theorem spoil_count_bound {n : ℕ} {pos : Fin n → ℕ} (hp : Function.Injective pos)
    {k : ℕ} {φ : ℕ → ℝ} {j : ℕ} {ωj : ℝ} {d : ℕ}
    (hd : ∀ i ∈ spoilSet pos k φ j ωj, Nat.dist (pos i) j ≤ d) :
    (spoilSet pos k φ j ωj).card ≤ 2*d+1 := by
  have hm : Set.MapsTo pos ↑(spoilSet pos k φ j ωj) ↑(Finset.Icc (j-d) (j+d)) := by
    intro i hi
    have h := hd i hi
    have h₁ := Nat.dist_tri_left (pos i) j
    have h₂ := Nat.dist_tri_left' (pos i) j
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hc := Finset.card_le_card_of_injOn pos hm hp.injOn
  rw [Nat.card_Icc] at hc
  omega

private theorem spoil_count_repr {n : ℕ} {pos : Fin n → ℕ} {k : ℕ} {φ : ℕ → ℝ}
    (j : ℕ) (w : ℝ) :
    ((spoilSet pos k φ j w).card : ℝ) =
      ∑ i : Fin n, if k < Nat.dist (pos i) j ∧ φ (Nat.dist (pos i) j) < w then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp only [spoilSet, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem spoil_moment {n : ℕ} {pos : Fin n → ℕ} (hp : Function.Injective pos)
    {k : ℕ} {φ : ℕ → ℝ} (U : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (U j))
    (hprob : ∀ j d, P {ω | φ d < U j ω} ≤ ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-4*d)))
    (j : ℕ) :
    (∫⁻ ω, e (↑(spoilSet pos k φ j (U j ω)).card) ∂P) ≤
      1 + ∑ i : Fin n, if k < Nat.dist (pos i) j then (2⁻¹ : ℝ≥0∞)^(Nat.dist (pos i) j) else 0 := by
  let d := fun i => Nat.dist (pos i) j
  let B := fun i => {ω | k < d i ∧ φ (d i) < U j ω}
  have hB (i : Fin n) : MeasurableSet (B i) :=
    (MeasurableSet.const _).inter (measurableSet_lt measurable_const (hm j))
  let X := fun i => (B i).indicator (fun _ => e (2*(d i : ℝ)+1))
  have hX (i : Fin n) : Measurable (X i) := measurable_const.indicator (hB i)
  have hpoint (ω : Ω) : e (↑(spoilSet pos k φ j (U j ω)).card) ≤
      1 + ∑ i, X i ω := by
    classical
    let A := spoilSet pos k φ j (U j ω)
    by_cases hA : A.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A d hA
      have hB' : ω ∈ B i := (Finset.mem_filter.mp hi).2
      have hcard := spoil_count_bound hp hmax
      have hcast : (A.card : ℝ) ≤ 2 * (d i : ℝ) + 1 := by exact_mod_cast hcard
      have hterm : X i ω = e (2*(d i : ℝ)+1) := indicator_of_mem hB' _
      refine (e_mono hcast).trans ?_
      rw [← hterm]
      exact (Finset.single_le_sum (f := fun i => X i ω) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le)
    · have hzero : (spoilSet pos k φ j (U j ω)).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
      rw [hzero, Nat.cast_zero, e_zero]
      exact le_add_of_nonneg_right zero_le
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ (fun i _ => hX i)]
  gcongr with i
  rw [lintegral_indicator_const (hB i)]
  by_cases hk : k < d i
  · rw [ite_eq_left hk, show B i = {ω | φ (d i) < U j ω} by ext ω; simp [B, hk]]
    exact (mul_le_mul_of_nonneg_left (hprob j (d i)) zero_le).trans (weighted_tail_le_geometric (d i))
  · have he : B i = ∅ := by ext ω; simp [B, hk]
    rw [he, measure_empty, mul_zero, ite_eq_right hk]

private theorem spoiled_tail {n : ℕ} {pos : Fin n → ℕ} (hp : Function.Injective pos)
    {k : ℕ} {φ : ℕ → ℝ} (U : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (U j))
    (hi : iIndepFun U P)
    (hprob : ∀ j d, P {ω | φ d < U j ω} ≤ ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-4*d)))
    {p : ℝ} (hk : 2 * (2⁻¹ : ℝ)^k ≤ p / 8) :
    P (⋃ J : ℕ, {ω | p*n/4 ≤ ∑ j ∈ Finset.range J, ((spoilSet pos k φ j (U j ω)).card : ℝ)}) ≤
      e (-(p*n/8)) := by
  classical
  let count := fun j w => ((spoilSet pos k φ j w).card : ℝ)
  let N := fun J (ω : Ω) => ∑ j ∈ Finset.range J, count j (U j ω)
  have hcount (j : ℕ) : Measurable (count j) := by
    simp_rw [count, spoil_count_repr]
    exact Finset.measurable_sum _ fun i _ => measurable_const.ite
      ((MeasurableSet.const _).inter (measurableSet_lt measurable_const measurable_id)) measurable_const
  have hmN (J : ℕ) : Measurable (N J) :=
    Finset.measurable_sum _ fun j _ => (hcount j).comp (hm j)
  have hinc : Monotone fun J : ℕ => {ω | p*n/4 ≤ N J ω} := by
    intro a b hab ω ha
    change p*n/4 ≤ N a ω at ha
    change p*n/4 ≤ N b ω
    refine ha.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hab) (fun j _ _ => Nat.cast_nonneg _))
  change P (⋃ J : ℕ, {ω | p*n/4 ≤ N J ω}) ≤ _
  rw [hinc.measure_iUnion]
  apply iSup_le
  intro J
  let a := fun j => ∑ i : Fin n,
    if k < Nat.dist (pos i) j then (2⁻¹ : ℝ≥0∞)^(Nat.dist (pos i) j) else 0
  let ar := fun j => (a j).toReal
  have ha (j : ℕ) : a j ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro i _
    split
    · exact ENNReal.pow_ne_top (by norm_num)
    · exact ENNReal.zero_ne_top
  have hasum : ∑ j ∈ Finset.range J, ar j ≤ p * n / 8 := by
    have hsum : ∑ j ∈ Finset.range J, a j ≤ n * (2 * (2⁻¹ : ℝ≥0∞)^k) := by
      dsimp only [a]
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin n, 2 * (2⁻¹ : ℝ≥0∞)^k := by
          apply Finset.sum_le_sum
          intro i _
          exact (ENNReal.sum_le_tsum _).trans ((tsum_dist_le (pos i) _).trans
            (mul_le_mul_of_nonneg_left (tsum_geometric_after k) zero_le))
        _ = _ := by simp [nsmul_eq_mul]
    have h := ENNReal.toReal_mono (show (n : ℝ≥0∞) * (2 * 2⁻¹ ^ k) ≠ ⊤ by finiteness) hsum
    rw [ENNReal.toReal_sum (fun j _ => ha j)] at h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_inv] at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)])
  have hX (j : ℕ) : Measurable (fun w => e (count j w)) := by
    have := hcount j
    unfold e
    fun_prop
  have hmean : (∫⁻ ω, e (N J ω) ∂P) ≤ e (p*n/8) := by
    simp_rw [N, e_sum]
    have hfac := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range J) _
      (hi.comp _ hX) (fun j => (hX j).comp (hm j))
    dsimp only [Function.comp_def] at hfac
    rw [hfac]
    calc
      _ ≤ ∏ j ∈ Finset.range J, (1 + a j) := Finset.prod_le_prod fun j _ => spoil_moment hp U hm hprob j
      _ ≤ ∏ j ∈ Finset.range J, e (ar j) := by
        apply Finset.prod_le_prod
        intro j _
        have hh := ENNReal.ofReal_le_ofReal (Real.add_one_le_exp (ar j))
        rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_one, add_comm,
          ENNReal.ofReal_toReal (ha j)] at hh
      _ ≤ _ := by rw [← e_sum]; exact e_mono hasum
  have h := e_markov (hmN J) (b := p*n/4) hmean
  convert h using 2
  ring

/-- If the finite tests are independent and every passing test is spoiled on the bad event,
the bad event has exponentially small probability. -/
public theorem test_tail {n : ℕ} {pos : Fin n → ℕ} (hp : Function.Injective pos)
    {k : ℕ} {φ : ℕ → ℝ} (U : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (U j))
    (hi : iIndepFun U P)
    (hprob : ∀ j d, P {ω | φ d < U j ω} ≤ ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-4*d)))
    (T : Fin n → Set Ω) (hT : ∀ i, MeasurableSet (T i)) (hind : iIndepSet T P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk : 2 * (2⁻¹ : ℝ)^k ≤ p / 8)
    (hpT : ∀ i, ENNReal.ofReal p ≤ P (T i)) (bad : Set Ω)
    (hbad : ∀ᵐ ω ∂P, ω ∈ bad → ∀ i, ω ∈ T i →
      ∃ j, k < Nat.dist (pos i) j ∧ φ (Nat.dist (pos i) j) < U j ω) :
    P bad ≤ ENNReal.ofReal (2 * Real.exp (-(p*n/8))) := by
  classical
  let small := {ω | countTest T ω < p*n/4}
  let large := ⋃ J : ℕ, {ω | p*n/4 ≤ ∑ j ∈ Finset.range J, ((spoilSet pos k φ j (U j ω)).card : ℝ)}
  have hsub : bad ≤ᵐ[P] small ∪ large := by
    filter_upwards [hbad] with ω hw hb
    by_cases hs : ω ∈ small
    · exact Or.inl hs
    · right
      have hex (i : Fin n) : ∃ j, ω ∈ T i → i ∈ spoilSet pos k φ j (U j ω) := by
        by_cases ht : ω ∈ T i
        · obtain ⟨j,hj⟩ := hw hb i ht
          exact ⟨j, fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
        · exact ⟨0, fun h => (ht h).elim⟩
      choose j hj using hex
      let J := (Finset.univ.image j).sup id + 1
      have hjJ (i : Fin n) : j i ∈ Finset.range J := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem j (Finset.mem_univ i))))
      apply mem_iUnion.mpr
      refine ⟨J, ?_⟩
      change p*n/4 ≤ ∑ j ∈ Finset.range J, ((spoilSet pos k φ j (U j ω)).card : ℝ)
      refine le_trans (le_of_not_gt (show ¬ countTest T ω < p*n/4 from hs)) ?_
      simp only [countTest, spoil_count_repr]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      by_cases ht : ω ∈ T i
      · rw [indicator_of_mem ht]
        have hj' := (Finset.mem_filter.mp (hj i ht)).2
        have hh := Finset.single_le_sum
          (f := fun l => if k < Nat.dist (pos i) l ∧ φ (Nat.dist (pos i) l) < U l ω then (1 : ℝ) else 0)
          (fun l _ => by split <;> norm_num) (hjJ i)
        rwa [ite_eq_left hj'] at hh
      · rw [indicator_of_notMem ht]
        exact Finset.sum_nonneg fun l _ => by split <;> norm_num
  have hl := tests_lower_tail hT hind hp0 hp1 hpT
  have hu := spoiled_tail hp U hm hi hprob hk
  calc
    _ ≤ P (small ∪ large) := measure_mono_ae hsub
    _ ≤ P small + P large := measure_union_le _ _
    _ ≤ e (-(p*n/4)) + e (-(p*n/8)) := add_le_add hl hu
    _ ≤ e (-(p*n/8)) + e (-(p*n/8)) := add_le_add
      (e_mono (show -(p*n/4) ≤ -(p*n/8) by nlinarith only [mul_nonneg hp0 (Nat.cast_nonneg (α := ℝ) n)])) le_rfl
    _ = _ := by rw [← two_mul, e, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

end KPZ.GoodScalesProof
