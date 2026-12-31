module

public import YMFlow.M1.Proofs.ManySteps.Moments
public import YMFlow.M1.Proofs.ManySteps.Sums
public import YMFlow.M1.Proofs.ManySteps.Tsum
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Series.Series03

/-!
# Expectations of polynomials in a Gaussian field realized on a probability space

`gaussTermGen` is the integral over `Ω₀` of the term; the sum over the links and the integral commute
(the weighted norm of `P` is finite and the field has bounded moments).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- The term `F[A_{e_1} + Y_{e_1}, …, A_{e_l} + Y_{e_l}]`. -/
def termVal {l : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (A Y : Field ℤ (Lie N)) (es : Fin l → Link ℤ) : ℝ :=
  F (fun s => A (es s) + Y (es s))

/-- The sum of the coordinates along an orthonormal basis. -/
theorem sum_coord (v : Lie N) : ∑ a, inner ℝ (lieBasis N a) v • lieBasis N a = v :=
  (lieBasis N).sum_repr' v

theorem continuous_coordMap {l : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (μ : Field ℤ (Lie N)) (es : Fin l → Link ℤ) :
    Continuous fun x : EuclideanSpace ℝ (Fin l × LieIdx N) =>
      F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a) := by
  refine F.cont.comp ?_
  refine continuous_pi fun i => ?_
  refine continuous_const.add (continuous_finsetSum _ fun a _ => ?_)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (i, a)).continuous).smul continuous_const

/-- The law of the coordinates: an integral against `multivariateGaussian` is an integral over `Ω₀`. -/
theorem law_integral {P : Measure Ω₀} {Y : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hY : IsCentredGaussianField P Y Γ) {l : ℕ}
    (es : Fin l → Link ℤ) (G : EuclideanSpace ℝ (Fin l × LieIdx N) → ℝ) (hG : Continuous G) :
    (Integrable G (multivariateGaussian 0 (covMatGen Γ es)) ↔
      Integrable (fun ω => G (coordVec (Y ω) es)) P) ∧
    ∫ x, G x ∂(multivariateGaussian 0 (covMatGen Γ es)) = ∫ ω, G (coordVec (Y ω) es) ∂P := by
  have hm := Lib.Misc.measurable_coordVecC hY.1 es
  rw [← (hY.2 l es).2]
  exact ⟨integrable_map_measure hG.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hG.aestronglyMeasurable⟩

theorem coordMap_eq {l : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (μ Y : Field ℤ (Lie N)) (es : Fin l → Link ℤ) :
    F (fun i => μ (es i) + ∑ a, (coordVec Y es) (i, a) • lieBasis N a) = termVal F μ Y es := by
  unfold termVal
  congr 1
  funext i
  congr 1
  simpa [coordVec] using sum_coord (Y (es i))

theorem gaussTermGen_eq {P : Measure Ω₀} {Y : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hY : IsCentredGaussianField P Y Γ)
    (μ : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTermGen Γ μ es F = ∫ ω, termVal F μ (Y ω) es ∂P := by
  unfold gaussTermGen
  rw [(law_integral hY es _ (continuous_coordMap F μ es)).2]
  simp_rw [coordMap_eq]

theorem measurable_termVal {Y : Ω₀ → Field ℤ (Lie N)} (hYm : Measurable Y) {l : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (A : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) : Measurable fun ω => termVal F A (Y ω) es := by
  unfold termVal
  refine F.cont.measurable.comp (measurable_pi_lambda _ fun s => ?_)
  exact measurable_const.add (measurable_Y_apply hYm _)

/-- Bound of one term by moments (Fact 2.3 (a), Hölder in the form `∏ x_s ≤ Σ x_s^l`). -/
theorem term_bound {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    (hYm : Measurable Y) {M : ℕ → ℝ} (hM : MomBound P Y M) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ}
    (hCA : 0 ≤ CA) (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) {l : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (es : Fin l → Link ℤ) :
    Integrable (fun ω => termVal F A (Y ω) es) P ∧
      ∫ ω, |termVal F A (Y ω) es| ∂P ≤
        ‖F‖ * (1 + l * 2 ^ l * ((CA * (1 + (tupleRadius es : ℝ)) ^ q) ^ l + M l)) := by
  set a : ℝ := CA * (1 + (tupleRadius es : ℝ)) ^ q with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨hpi, hpb⟩ := prod_moment hYm hM ha0 es
  have hpt : ∀ ω, |termVal F A (Y ω) es| ≤ ‖F‖ * ∏ s, (a + ‖Y ω (es s)‖) := by
    intro ω
    unfold termVal
    rw [← Real.norm_eq_abs]
    refine (F.le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun s _ => norm_nonneg _) fun s _ => ?_) (norm_nonneg _)
    have h1 : ‖A (es s)‖ ≤ a := by
      refine (hA _).trans ?_
      rw [ha]
      gcongr
      exact_mod_cast Lib.Laplace.tupleRadius_ge es s
    calc ‖A (es s) + Y ω (es s)‖ ≤ ‖A (es s)‖ + ‖Y ω (es s)‖ := norm_add_le _ _
      _ ≤ a + ‖Y ω (es s)‖ := by linarith
  have hmeas := measurable_termVal hYm F A es
  have hint : Integrable (fun ω => termVal F A (Y ω) es) P := by
    refine (hpi.const_mul ‖F‖).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hpt ω
  refine ⟨hint, ?_⟩
  calc ∫ ω, |termVal F A (Y ω) es| ∂P ≤ ∫ ω, ‖F‖ * ∏ s, (a + ‖Y ω (es s)‖) ∂P :=
        integral_mono hint.abs (hpi.const_mul _) hpt
    _ = ‖F‖ * ∫ ω, ∏ s, (a + ‖Y ω (es s)‖) ∂P := integral_const_mul _ _
    _ ≤ ‖F‖ * (1 + l * 2 ^ l * (a ^ l + M l)) := by gcongr

/-- A function dominated by the moment bound of a term is summable over the links. -/
theorem summable_of_bound {P : Measure Ω₀} {Y : Ω₀ → Field ℤ (Lie N)}
    {M : ℕ → ℝ} (hM : MomBound P Y M) {d : ℕ} {Pl : Poly N d} {ν : ℝ}
    (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) {CA : ℝ} {q : ℕ} (hCA : 0 ≤ CA) (l : ℕ)
    {g : (Fin l → Link ℤ) → ℝ} (hg0 : ∀ es, 0 ≤ g es)
    (hg : ∀ es, g es ≤ ‖Pl.coef l es‖ *
      (1 + l * 2 ^ l * ((CA * (1 + (tupleRadius es : ℝ)) ^ q) ^ l + M l))) : Summable g := by
  have hMl : 0 ≤ M l := by
    have := (hM l ⟨0, 0⟩).2
    exact (integral_nonneg fun ω => by positivity).trans this
  set K : ℝ := 1 + l * 2 ^ l * (CA ^ l * (((q * l).factorial / ν ^ (q * l)) * Real.exp ν) + M l) with hK
  have hK0 : 0 ≤ K := by positivity
  refine Summable.of_nonneg_of_le hg0 (fun es => ?_) ((Lib.Series.summable_wnorm hP l).mul_left K)
  refine (hg es).trans ?_
  set r : ℝ := (tupleRadius es : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have he1 : 1 ≤ Real.exp (ν * r) := Real.one_le_exp (by positivity)
  have hpow : (CA * (1 + r) ^ q) ^ l ≤ CA ^ l * (((q * l).factorial / ν ^ (q * l)) * Real.exp ν) *
      Real.exp (ν * r) := by
    rw [mul_pow, ← pow_mul]
    calc CA ^ l * (1 + r) ^ (q * l)
        ≤ CA ^ l * (((q * l).factorial / ν ^ (q * l) * Real.exp ν) * Real.exp (ν * r)) :=
          mul_le_mul_of_nonneg_left (Lib.Series.exp_poly_le hν r hr0) (by positivity)
      _ = _ := by ring
  have hin : 1 + l * 2 ^ l * ((CA * (1 + r) ^ q) ^ l + M l) ≤ K * Real.exp (ν * r) := by
    rw [hK]
    have h2 : (0 : ℝ) ≤ l * 2 ^ l := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow h2, mul_le_mul_of_nonneg_left he1 (mul_nonneg h2 hMl)]
  calc ‖Pl.coef l es‖ * (1 + l * 2 ^ l * ((CA * (1 + r) ^ q) ^ l + M l))
      ≤ ‖Pl.coef l es‖ * (K * Real.exp (ν * r)) := by gcongr
    _ = K * (Real.exp (ν * r) * ‖Pl.coef l es‖) := by ring

/-- The expectations of the absolute values of the terms are summable over the links. -/
theorem term_summable {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    (hYm : Measurable Y) {M : ℕ → ℝ} (hM : MomBound P Y M) {d : ℕ} {Pl : Poly N d} {ν : ℝ}
    (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ} (hCA : 0 ≤ CA)
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) (l : ℕ) :
    Summable fun es : Fin l → Link ℤ => ∫ ω, |termVal (Pl.coef l es) A (Y ω) es| ∂P :=
  summable_of_bound hM hν hP hCA l (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun es => (term_bound hYm hM hCA hA (Pl.coef l es) es).2)

theorem integrable_term_tsum {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    (hYm : Measurable Y) {M : ℕ → ℝ} (hM : MomBound P Y M) {d : ℕ} {Pl : Poly N d} {ν : ℝ}
    (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ} (hCA : 0 ≤ CA)
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) (l : ℕ) :
    Integrable (fun ω => ∑' es : Fin l → Link ℤ, termVal (Pl.coef l es) A (Y ω) es) P := by
  refine integrable_tsum_real (fun es => (term_bound hYm hM hCA hA _ es).1) ?_
  refine (term_summable hYm hM hν hP hCA hA l).congr fun es => ?_
  simp only [Real.norm_eq_abs]

/-- The integral of the value of the polynomial is the sum of the integrals of the terms. -/
theorem integral_eval_eq {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    (hYm : Measurable Y) {M : ℕ → ℝ} (hM : MomBound P Y M) {d : ℕ} {Pl : Poly N d} {ν : ℝ}
    (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ} (hCA : 0 ≤ CA)
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    ∫ ω, Pl.eval (A + Y ω) ∂P =
      ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, ∫ ω, termVal (Pl.coef l es) A (Y ω) es ∂P := by
  have h1 : ∀ ω, Pl.eval (A + Y ω) =
      ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, termVal (Pl.coef l es) A (Y ω) es :=
    fun ω => rfl
  simp_rw [h1]
  rw [integral_finsetSum _ fun l _ => integrable_term_tsum hYm hM hν hP hCA hA l]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (integral_tsum_of_summable_integral_norm (fun es => (term_bound hYm hM hCA hA _ es).1) ?_).symm
  refine (term_summable hYm hM hν hP hCA hA l).congr fun es => ?_
  simp only [Real.norm_eq_abs]

theorem gaussPolyExpGen_eq {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hY : IsCentredGaussianField P Y Γ)
    {M : ℕ → ℝ} (hM : MomBound P Y M) {d : ℕ} {Pl : Poly N d} {ν : ℝ}
    (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ} (hCA : 0 ≤ CA)
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    gaussPolyExpGen Pl A Γ = ∫ ω, Pl.eval (A + Y ω) ∂P := by
  rw [integral_eval_eq hY.1 hM hν hP hCA hA]
  unfold gaussPolyExpGen
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun es => ?_
  exact gaussTermGen_eq hY A es _

/-- The guard `GaussPolyAbsConv` for a realized Gaussian field. -/
theorem gaussPolyAbsConv_of_field {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hY : IsCentredGaussianField P Y Γ)
    {M : ℕ → ℝ} (hM : MomBound P Y M) {d : ℕ} {Pl : Poly N d} {ν : ℝ}
    (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ} (hCA : 0 ≤ CA)
    (hA : ∀ e, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) : GaussPolyAbsConv Pl A Γ := by
  intro l _
  refine ⟨fun es => ⟨(hY.2 l es).1, ?_⟩, ?_⟩
  · have := (law_integral hY es _ (continuous_coordMap (Pl.coef l es) A es)).1
    rw [this]
    refine (term_bound hY.1 hM hCA hA (Pl.coef l es) es).1.congr
      (Filter.Eventually.of_forall fun ω => ?_)
    exact (coordMap_eq _ _ _ _).symm
  · refine (term_summable hY.1 hM hν hP hCA hA l).congr fun es => ?_
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin l × LieIdx N) =>
        |Pl.coef l es (fun i => A (es i) + ∑ a, x (i, a) • lieBasis N a)| :=
      (continuous_coordMap _ A es).abs
    rw [(law_integral hY es _ hc).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [coordMap_eq]

end YMFlow.M1.ManySteps
