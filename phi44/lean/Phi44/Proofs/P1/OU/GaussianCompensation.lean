module

public import Phi44.Proofs.P1.OU.BracketCharacteristic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Discrete Gaussian compensation

Predictable linear weights on independent Gaussian innovations have an
exponential compensation identity when the accumulated conditional variance
is bounded. Together with bracket concentration this gives a characteristic
function estimate of the kind needed at paper line 5001.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs

variable {Ω H : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

private theorem ou_exp_compensated_step (U : Ω → ℂ) (a Y : Ω → H) (d : ℝ)
    (hU : AEMeasurable U P) (ha : AEMeasurable a P) (hY : AEMeasurable Y P)
    (hInd : IndepFun (fun ω => (U ω, a ω)) Y P)
    (hchar : ∀ x : H,
      (∫ y, Complex.exp ((⟪x, y⟫_ℝ : ℂ) * Complex.I) ∂P.map Y) =
        (Real.exp (-(d * ‖x‖ ^ 2) / 2) : ℂ))
    (hI : Integrable (fun ω => U ω * ouBracketExp ⟪a ω, Y ω⟫_ℝ (d * ‖a ω‖ ^ 2)) P) :
    (∫ ω, U ω * ouBracketExp ⟪a ω, Y ω⟫_ℝ (d * ‖a ω‖ ^ 2) ∂P) = ∫ ω, U ω ∂P := by
  let Z := fun ω => (U ω, a ω)
  let W := fun ω => (Z ω, Y ω)
  let F : (ℂ × H) × H → ℂ :=
    fun p => p.1.1 * ouBracketExp ⟪p.1.2, p.2⟫_ℝ (d * ‖p.1.2‖ ^ 2)
  have hZm : AEMeasurable Z P := hU.prodMk ha
  have hWm : AEMeasurable W P := hZm.prodMk hY
  have hmap : P.map W = (P.map Z).prod (P.map Y) := hInd.map_prod_eq_prod_map_map hZm hY
  have hF : Continuous F := by unfold F ouBracketExp; fun_prop
  have hFP : Integrable F (P.map W) :=
    (integrable_map_measure hF.aestronglyMeasurable hWm).2 hI
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZm).2 ‹_›
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›
  calc
    _ = ∫ p, F p ∂P.map W := (integral_map hWm hF.aestronglyMeasurable).symm
    _ = ∫ p, ∫ y, F (p, y) ∂P.map Y ∂P.map Z := by
      rw [hmap] at hFP ⊢
      exact integral_prod F hFP
    _ = ∫ p, p.1 ∂P.map Z := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [F, ouBracketExp]
      rw [integral_const_mul, integral_mul_const, hchar p.2,
        ← Complex.ofReal_mul, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, mul_one]
    _ = _ := integral_map hZm continuous_fst.aestronglyMeasurable

private noncomputable def ou_gaussian_partial_bracket (a : ℕ → Ω → H)
    (d : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range n, d j * ‖a j ω‖ ^ 2

private noncomputable def ou_gaussian_partial_sum (a Y : ℕ → Ω → H) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range n, ⟪a j ω, Y j ω⟫_ℝ

/-- The compensator for a finite sequence of predictable linear Gaussian
increments has unit mean when the conditional variance sum is bounded. -/
public theorem ou_gaussian_sum_compensation (ℱ : Filtration ℕ m)
    (a Y : ℕ → Ω → H) (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (ha : ∀ j, Measurable[ℱ j] (a j)) (hY : ∀ j, Measurable[ℱ (j + 1)] (Y j))
    (hInd : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (Y j) inferInstance) P)
    (hchar : ∀ j (x : H),
      (∫ y, Complex.exp ((⟪x, y⟫_ℝ : ℂ) * Complex.I) ∂P.map (Y j)) =
        (Real.exp (-(d j * ‖x‖ ^ 2) / 2) : ℂ))
    (N : ℕ) (K : ℝ) (hK : ∀ᵐ ω ∂P, ∑ j ∈ range N, d j * ‖a j ω‖ ^ 2 ≤ K) :
    (∫ ω, ouBracketExp (∑ j ∈ range N, ⟪a j ω, Y j ω⟫_ℝ)
      (∑ j ∈ range N, d j * ‖a j ω‖ ^ 2) ∂P) = 1 := by
  let S := ou_gaussian_partial_sum a Y
  let V := ou_gaussian_partial_bracket a d
  change (∫ ω, ouBracketExp (S N ω) (V N ω) ∂P) = _
  have hSm (n : ℕ) : Measurable[ℱ n] (S n) := by
    let : MeasurableSpace Ω := ℱ n
    exact Finset.measurable_fun_sum _ fun j hj =>
      (continuous_inner.measurable.comp
        (((ha j).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hj))) le_rfl).prodMk
          ((hY j).mono (ℱ.mono (mem_range.mp hj)) le_rfl)))
  have hVm (n : ℕ) : Measurable[ℱ n] (V n) := by
    let : MeasurableSpace Ω := ℱ n
    exact Finset.measurable_fun_sum _ fun j hj =>
      (((ha j).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hj))) le_rfl).norm.pow_const 2).const_mul _
  have hDom (n : ℕ) (hn : n ≤ N) : ∀ᵐ ω ∂P, V n ω ≤ K := by
    filter_upwards [hK] with ω hω
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun j _ _ => mul_nonneg (hd j) (sq_nonneg _)).trans hω
  have hContinuous : Continuous fun p : ℝ × ℝ => ouBracketExp p.1 p.2 := by unfold ouBracketExp; fun_prop
  have hstep (n : ℕ) (hn : n < N) :
      (∫ ω, ouBracketExp (S (n + 1) ω) (V (n + 1) ω) ∂P) =
        ∫ ω, ouBracketExp (S n ω) (V n ω) ∂P := by
    let U := fun ω => ouBracketExp (S n ω) (V n ω)
    have hUm : Measurable[ℱ n] U := hContinuous.measurable.comp ((hSm n).prodMk (hVm n))
    have hInd' : IndepFun (fun ω => (U ω, a n ω)) (Y n) P :=
      indep_of_indep_of_le_left (hInd n) (hUm.prodMk (ha n)).comap_le
    have hexp (ω : Ω) :
        U ω * ouBracketExp ⟪a n ω, Y n ω⟫_ℝ (d n * ‖a n ω‖ ^ 2) =
          ouBracketExp (S (n + 1) ω) (V (n + 1) ω) := by
      simp only [U, S, V, ou_gaussian_partial_sum, ou_gaussian_partial_bracket, sum_range_succ, ouBracketExp]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, add_div, Real.exp_add, Complex.ofReal_mul]
      ring
    have hi : Integrable (fun ω => U ω * ouBracketExp ⟪a n ω, Y n ω⟫_ℝ (d n * ‖a n ω‖ ^ 2)) P := by
      simp_rw [hexp]
      exact ou_compensated_exp_integrable ((hSm _).mono (ℱ.le _) le_rfl).aemeasurable
        ((hVm _).mono (ℱ.le _) le_rfl).aemeasurable (hDom _ (Nat.succ_le_of_lt hn))
    have h := ou_exp_compensated_step U (a n) (Y n) (d n) (hUm.mono (ℱ.le _) le_rfl).aemeasurable
      ((ha n).mono (ℱ.le _) le_rfl).aemeasurable ((hY n).mono (ℱ.le _) le_rfl).aemeasurable
      hInd' (hchar n) hi
    simpa only [hexp] using h
  have hmean (n : ℕ) (hn : n ≤ N) :
      (∫ ω, ouBracketExp (S n ω) (V n ω) ∂P) = 1 := by
    induction n with
    | zero =>
      simp only [S, V, ou_gaussian_partial_sum, ou_gaussian_partial_bracket, range_zero,
        sum_empty, ouBracketExp, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, integral_const, probReal_univ, one_smul]
    | succ n ih =>
      have hn' := Nat.lt_of_succ_le hn
      rw [hstep n hn', ih hn'.le]
  exact hmean N le_rfl


/-- A direct Gaussian characteristic-function estimate for predictable
Gaussian sums. Stopping weights before the variance would cross `v + 1`
reduces to the bounded compensation identity. -/
public theorem ou_gaussian_sum_characteristic (ℱ : Filtration ℕ m)
    (a Y : ℕ → Ω → H) (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (ha : ∀ j, Measurable[ℱ j] (a j)) (hY : ∀ j, Measurable[ℱ (j + 1)] (Y j))
    (hInd : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (Y j) inferInstance) P)
    (hchar : ∀ j (x : H),
      (∫ y, Complex.exp ((⟪x, y⟫_ℝ : ℂ) * Complex.I) ∂P.map (Y j)) =
        (Real.exp (-(d j * ‖x‖ ^ 2) / 2) : ℂ))
    (N : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (hVint : Integrable (fun ω => |(∑ j ∈ range N, d j * ‖a j ω‖ ^ 2) - v|) P) :
    ‖(∫ ω, Complex.exp (((∑ j ∈ range N, ⟪a j ω, Y j ω⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂P) -
      (Real.exp (-v / 2) : ℂ)‖ ≤ (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) *
        ∫ ω, |(∑ j ∈ range N, d j * ‖a j ω‖ ^ 2) - v| ∂P := by
  let V := ou_gaussian_partial_bracket a d
  let S := ou_gaussian_partial_sum a Y
  let K := v + 1
  let a' := fun j ω => if V (j + 1) ω ≤ K then a j ω else 0
  let V' := ou_gaussian_partial_bracket a' d
  let S' := ou_gaussian_partial_sum a' Y
  have ha' (j : ℕ) : Measurable[ℱ j] (a' j) := by
    let : MeasurableSpace Ω := ℱ j
    have hm : Measurable (V (j + 1)) := by
      exact Finset.measurable_fun_sum _ fun k hk =>
        (((ha k).mono (ℱ.mono (Nat.le_of_lt_succ (mem_range.mp hk))) le_rfl).norm.pow_const 2).const_mul _
    exact (ha j).ite (measurableSet_le hm measurable_const) measurable_const
  have hVmon (ω : Ω) : Monotone (fun j => V j ω) := by
    intro i j hij
    exact sum_le_sum_of_subset_of_nonneg (range_mono hij) fun k _ _ => mul_nonneg (hd k) (sq_nonneg _)
  have hV' (ω : Ω) (n : ℕ) : V' n ω ≤ V n ω := by
    refine sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_left _ (hd j)
    dsimp only [a']
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  have hK (ω : Ω) (n : ℕ) : V' n ω ≤ K := by
    induction n with
    | zero =>
      change 0 ≤ v + 1
      linarith only [hv]
    | succ n ih =>
      by_cases h : V (n + 1) ω ≤ K
      · exact (hV' ω _).trans h
      · change (∑ j ∈ range (n + 1), d j * ‖a' j ω‖ ^ 2) ≤ K
        rwa [sum_range_succ, show a' n ω = 0 from ite_eq_right h, norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  have hVn (ω : Ω) : 0 ≤ V' N ω := sum_nonneg fun j _ => mul_nonneg (hd j) (sq_nonneg _)
  have heq (ω : Ω) (hω : V N ω ≤ K) : V' N ω = V N ω ∧ S' N ω = S N ω := by
    have he (j) (hj : j ∈ range N) : a' j ω = a j ω := ite_eq_left
      ((hVmon ω (mem_range.mp hj)).trans hω)
    exact ⟨sum_congr rfl fun j hj => by rw [he j hj], sum_congr rfl fun j hj => by rw [he j hj]⟩
  have hm (w : ℕ → Ω → H) (hw : ∀ j, Measurable[ℱ j] (w j)) :
      Measurable (ou_gaussian_partial_sum w Y N) ∧ Measurable (ou_gaussian_partial_bracket w d N) := by
    exact ⟨Finset.measurable_fun_sum _ fun j _ =>
      continuous_inner.measurable.comp (((hw j).mono (ℱ.le _) le_rfl).prodMk ((hY j).mono (ℱ.le _) le_rfl)),
      Finset.measurable_fun_sum _ fun j _ => (((hw j).mono (ℱ.le _) le_rfl).norm.pow_const 2).const_mul _⟩
  let phase := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hnorm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hI (M : Ω → ℝ) (hM : Measurable M) : Integrable (fun ω => phase (M ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hphase.measurable.comp hM).aestronglyMeasurable
      (Eventually.of_forall fun ω => (hnorm _).le)
  have hpt1 (ω : Ω) : ‖phase (S N ω) - phase (S' N ω)‖ ≤ 2 * |V N ω - v| := by
    by_cases hω : V N ω ≤ K
    · rw [(heq ω hω).2, sub_self, norm_zero]
      positivity
    · have hgap : 1 ≤ |V N ω - v| := by
        have hdist : 1 ≤ V N ω - v := by
          have hh : v + 1 < V N ω := lt_of_not_ge hω
          linarith only [hh]
        exact hdist.trans (le_abs_self _)
      calc
        _ ≤ ‖phase (S N ω)‖ + ‖phase (S' N ω)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [hnorm, hnorm]; linarith only [hgap]
  have hpt2 (ω : Ω) : |V' N ω - v| ≤ (2 * v + 1) * |V N ω - v| := by
    by_cases hω : V N ω ≤ K
    · rw [(heq ω hω).1]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hv])
    · have hgap : 1 ≤ |V N ω - v| := by
        have hh : v + 1 < V N ω := lt_of_not_ge hω
        exact (show 1 ≤ V N ω - v by linarith only [hh]).trans (le_abs_self _)
      have hh := hK ω N
      have hh' := hVn ω
      have hb : |V' N ω - v| ≤ 2 * v + 1 := abs_le.mpr
        ⟨by linarith only [hh', hv], by dsimp only [K] at hh; linarith only [hh, hv]⟩
      exact hb.trans (le_mul_of_one_le_right (by positivity) hgap)
  have hVint' : Integrable (fun ω => |V' N ω - v|) P := by
    have hmeas : AEStronglyMeasurable (fun ω => |V' N ω - v|) P :=
      (continuous_abs.measurable.comp ((hm a' ha').2.sub_const v)).aestronglyMeasurable
    exact (hVint.const_mul _).mono' hmeas (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hpt2 ω)
  have he1 : ‖(∫ ω, phase (S N ω) ∂P) - ∫ ω, phase (S' N ω) ∂P‖ ≤
      2 * ∫ ω, |V N ω - v| ∂P := by
    rw [← integral_sub (hI _ (hm a ha).1) (hI _ (hm a' ha').1), ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hVint.const_mul _) (Eventually.of_forall hpt1)
  have hexp := ou_gaussian_sum_compensation ℱ a' Y d hd ha' hY hInd hchar N K
    (Eventually.of_forall fun ω => hK ω N)
  have he2 := ou_characteristic_of_compensated_exp (P := P)
    (X := S' N) (V := V' N) (hm a' ha').1.aemeasurable (hm a' ha').2.aemeasurable hv
    (Eventually.of_forall fun ω => ⟨hVn ω, hK ω N⟩)
  change (∫ ω, ouBracketExp (S' N ω) (V' N ω) ∂P) = 1 at hexp
  rw [hexp, sub_self, norm_zero, add_zero] at he2
  have he3 : (∫ ω, |V' N ω - v| ∂P) ≤ (2 * v + 1) * ∫ ω, |V N ω - v| ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hVint' (hVint.const_mul _) hpt2
  change ‖(∫ ω, phase (S N ω) ∂P) - (Real.exp (-v / 2) : ℂ)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ ω, phase (S' N ω) ∂P) _).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add he1 (he2.trans (mul_le_mul_of_nonneg_left he3 (by positivity)))

end Phi44.Proofs
