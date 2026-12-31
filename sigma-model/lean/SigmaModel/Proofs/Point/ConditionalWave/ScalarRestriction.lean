module

public import SigmaModel.Proofs.Point.ConditionalWave.FibreProjection
public import SigmaModel.Proofs.Point.ConditionalWave.PolynomialSymbols

/-!
# Scalar spectral restriction at L7407

Polynomial resolvent orbits restrict on almost every fibre. A subsequence with summable
squared errors transports the strong limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.ConditionalWave

open Bg Spectrum FormCalc

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)}
  (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "ν" => condLaw β Q
local notation "G" => FormCalc.partialGraph μ (Q : Set (Site t w))

attribute [local instance] partial_complete

private theorem read_add (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (a b : FunL2 μ) : ∀ᵐ η ∂μ,
    scalarRead Q (β := β) (a + b) η = scalarRead Q a η + scalarRead Q b η := by
  filter_upwards [scalarRead_ae Q hn hμ a, scalarRead_ae Q hn hμ b,
    scalarRead_ae Q hn hμ (a + b), ae_glue hn Q hμ (Lp.coeFn_add a b)] with η ha hb hab he
  apply Lp.ext
  filter_upwards [ha, hb, hab, he, Lp.coeFn_add (scalarRead Q a η) (scalarRead Q b η)]
    with q hqa hqb hqab hq heq
  rw [hqab, heq, Pi.add_apply, hqa, hqb, hq]
  rfl

theorem read_smul (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (c : ℂ) (a : FunL2 μ) : ∀ᵐ η ∂μ,
    scalarRead Q (β := β) (c • a) η = c • scalarRead Q a η := by
  filter_upwards [scalarRead_ae Q hn hμ a, scalarRead_ae Q hn hμ (c • a),
    ae_glue hn Q hμ (Lp.coeFn_smul c a)] with η ha hab he
  apply Lp.ext
  filter_upwards [ha, hab, he, Lp.coeFn_smul c (scalarRead Q a η)] with q hqa hqab hq heq
  rw [hqab, heq, Pi.smul_apply, hqa, hq]
  rfl

private theorem read_power [IsProbabilityMeasure μ] (hPF : PartialFibre.Stmt)
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) (a : FunL2 μ) (k : ℕ) :
    ∀ᵐ η ∂μ, (graphResolvent (gradGraph (ν η)) ^ k) (scalarRead Q a η) =
      scalarRead Q ((graphResolvent G ^ k) a) η := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih, resolvent_restrict Q hPF hn hμ ((graphResolvent G ^ k) a)] with η hη h
    rw [pow_succ', pow_succ', mul_apply_eq_comp, hη, h,
      mul_apply_eq_comp]

private theorem read_polynomial [IsProbabilityMeasure μ] (hPF : PartialFibre.Stmt)
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) (a : FunL2 μ) (p : Polynomial ℝ) :
    ∀ᵐ η ∂μ,
      Polynomial.aeval (graphResolvent (gradGraph (ν η))) p (scalarRead Q a η) =
        scalarRead Q (Polynomial.aeval (graphResolvent G) p a) η := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, read_add Q hn hμ
      (Polynomial.aeval (graphResolvent G) p a)
      (Polynomial.aeval (graphResolvent G) q a)] with η h₁ h₂ he
    simp only [map_add, add_apply, h₁, h₂, he]
  | monomial k c =>
    filter_upwards [read_power Q hPF hn hμ a k,
      read_smul Q hn hμ (c : ℂ) ((graphResolvent G ^ k) a)] with η h₁ h₂
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp,
      ContinuousLinearMap.algebraMap_apply, h₁]
    exact h₂.symm

private theorem lp_integral_sq (f : FunL2 μ) :
    (∫ q, ‖f q‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have he := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← lp_lintegral_sq] at he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] using congrArg ENNReal.toReal he

/-- A strongly convergent sequence has a subsequence converging in L² on almost every fibre. -/
theorem scalarRead_limit (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (a : ℕ → FunL2 μ) (b : FunL2 μ) (ht : Tendsto a atTop (𝓝 b)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ η ∂μ, Tendsto (fun j => scalarRead Q (β := β) (a (k j)) η) atTop
        (𝓝 (scalarRead Q b η)) := by
  have hex (j : ℕ) : ∃ k ≥ j, ‖a k - b‖ ≤ (1 / 2 : ℝ) ^ j := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht _ (by positivity : 0 < (1 / 2 : ℝ) ^ j)
    exact ⟨max j N, le_max_left _ _, by
      simpa only [dist_eq_norm] using (hN _ (le_max_right _ _)).le⟩
  choose k hk hnorm using hex
  refine ⟨k, tendsto_atTop_mono hk tendsto_id, ?_⟩
  let e (j : ℕ) (q : Ω) := (a (k j) - b) q
  have hs : Summable fun j => ∫ q, ‖e j q‖ ^ 2 ∂μ := by
    simp_rw [show (fun j => ∫ q, ‖e j q‖ ^ 2 ∂μ) =
      fun j => ‖a (k j) - b‖ ^ 2 from funext fun j => lp_integral_sq _]
    have hsum : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply hsum.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
    have hj : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hnorm j) 2).trans (by
      nlinarith [mul_nonneg (pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) j)
        (sub_nonneg.mpr hj)])
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hK : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ
  have he := ae_tendsto_eLpNorm_kernel_of_summable_sq K e
    (fun j => (Lp.stronglyMeasurable (a (k j) - b)).measurable)
    (fun j => hK.symm ▸ Lp.memLp (a (k j) - b)) (hK.symm ▸ hs)
  have ha := ae_all_iff.2 fun j => scalarRead_ae Q hn hμ (a (k j))
  have hd := ae_all_iff.2 fun j => ae_glue hn Q hμ (Lp.coeFn_sub (a (k j)) b)
  filter_upwards [he, ha, hd, scalarRead_ae Q hn hμ b] with η hη hA hD hB
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hη.congr fun j => ?_
  rw [hKe, condUpdate, eLpNorm_map_measure
    (Lp.stronglyMeasurable (a (k j) - b)).aestronglyMeasurable
    (continuous_glue Q η).measurable.aemeasurable]
  apply eLpNorm_congr_ae
  filter_upwards [hA j, hD j, hB] with q hq hq' hb
  change e j (glue Q q η) = scalarRead Q (a (k j)) η q - scalarRead Q b η q
  rw [hq, hb, show e j (glue Q q η) = (a (k j) - b) (glue Q q η) from rfl, hq']
  rfl

/-- Each bounded continuous real multiplier restricts to the same fibre multiplier. -/
theorem symbol_restrict [IsProbabilityMeasure μ] (hPF : PartialFibre.Stmt)
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ) (hP : IsFormCalculus G P)
    (m : ℝ≥0 → ℝ) (hm : Continuous m) (C : ℝ) (hC : ∀ r, |m r| ≤ C)
    (a : FunL2 μ) :
    ∀ᵐ η ∂μ, ∀ PI : (ℝ≥0 → ℂ) → FunL2 (ν η) →L[ℂ] FunL2 (ν η),
      IsFormCalculus (gradGraph (ν η)) PI →
      PI (fun r => (m r : ℂ)) (scalarRead Q a η) =
        scalarRead Q (P (fun r => (m r : ℂ)) a) η := by
  obtain ⟨p, hp, ht⟩ := exists_symbol_polynomials m hm C hC
  have hglob := polynomial_tendsto hP.calculus m hm C hC p hp ht a
  rw [calculus_resolvent hP] at hglob
  obtain ⟨k, hk, hlim⟩ := scalarRead_limit Q hn hμ _ _ hglob
  have hpoly := ae_all_iff.2 fun j => read_polynomial Q hPF hn hμ a (p (k j))
  filter_upwards [hlim, hpoly] with η hη hq
  intro PI hPI
  have hloc := polynomial_tendsto hPI.calculus m hm C hC p hp ht (scalarRead Q a η)
  rw [calculus_resolvent hPI] at hloc
  exact tendsto_nhds_unique (hloc.comp hk) (hη.congr fun j => (hq j).symm)

end SigmaModel.ConditionalWave
