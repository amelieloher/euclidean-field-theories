module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10

/-!
# YMFlow.Lib.Misc.Misc11

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.F2_2`
- `YMFlow.M1.Proofs.F2_3.Limit`
- `YMFlow.M1.Proofs.F2_6.LogAnalytic`
- `YMFlow.M1.Proofs.Joint.Cond`
- `YMFlow.M1.Proofs.Kcompare.CMeas`
- `YMFlow.M1.Proofs.Km.Closed`
- `YMFlow.M1.Proofs.Lift.HsqB`
- `YMFlow.M1.Proofs.LinkRP.Action`
- `YMFlow.M1.Proofs.Normal.Torus`
- `YMFlow.M1.Proofs.Byparts.SliceAux`
- `YMFlow.M1.Proofs.Chessboard`
- `YMFlow.M1.Proofs.F2_3`
- `YMFlow.M1.Proofs.F2_6.LogBound`
- `YMFlow.M1.Proofs.Joint`
- `YMFlow.M1.Proofs.Lift.Box`
- `YMFlow.M1.Proofs.Lift.Ind`
- `YMFlow.M1.Proofs.Tail.Obs`
- `YMFlow.M1.Proofs.Cubes.Depth`
- `YMFlow.M1.Proofs.F2_6.LogBound2`
- `YMFlow.M1.Proofs.Quadratic.Maxwell`
- `YMFlow.M1.Proofs.TreeGauge.StageL`
- `YMFlow.M1.Proofs.Fluctuation.Setup`
- `YMFlow.M1.Proofs.LinkRP.Coord`
- `YMFlow.M1.Proofs.ManySteps.Bounds`
- `YMFlow.M1.Proofs.Symbols.GreenShift`
- `YMFlow.M1.Proofs.Symbols.GreenBound`
- `YMFlow.M1.Proofs.Tail.Final`
- `YMFlow.M1.Proofs.Analytic.PartD`
- `YMFlow.M1.Proofs.Maxwell.Step1`
- `YMFlow.M1.Proofs.Normal.Assemble`
- `YMFlow.M1.Proofs.PerRule.Reidx`
- `YMFlow.M1.Proofs.CondExp.Field`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

/-- Fact 2.2(a), Cauchy's estimate on a polydisc. -/
theorem cauchyProof : Facts.Holo.CauchyStmt := by
  intro d ρ w f M U hρ hU hP hf hM
  exact ⟨contDiffOn_sepHolo hU hf, fun γ => isSepHolo_pderivMulti hU γ hf,
    fun γ => cauchy_bound hU hρ hP hf hM γ⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [DecidableEq ι] in
theorem tendsto_charFun {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω → EuclideanSpace ℝ ι}
    (hZ : ∀ n, Measurable (Z n)) (hZ' : Measurable Z')
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - Z' ω) 2 P) atTop (𝓝 0))
    (u : EuclideanSpace ℝ ι) :
    Tendsto (fun n => ∫ ω, Complex.exp ((inner ℝ (Z n ω) u : ℝ) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp ((inner ℝ (Z' ω) u : ℝ) * Complex.I) ∂P)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hfin : ∀ᶠ n in atTop, eLpNorm (fun ω => Z n ω - Z' ω) 2 P < ⊤ :=
    h.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hc : Continuous fun x : EuclideanSpace ℝ ι =>
      Complex.exp ((inner ℝ x u : ℝ) * Complex.I) := by fun_prop
  have hint : ∀ (W : Ω → EuclideanSpace ℝ ι), Measurable W →
      Integrable (fun ω => Complex.exp ((inner ℝ (W ω) u : ℝ) * Complex.I)) P := by
    intro W hW
    refine Integrable.of_bound (C := 1) (hc.measurable.comp hW).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by simp
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
    (by simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul ‖u‖)
  filter_upwards [hfin] with n hn
  have hm : AEStronglyMeasurable (fun ω => Z n ω - Z' ω) P :=
    ((hZ n).sub hZ').aestronglyMeasurable
  have hi : Integrable (fun ω => ‖Z n ω - Z' ω‖) P :=
    ((MemLp.integrable one_le_two (⟨hm, hn⟩ : MemLp (fun ω => Z n ω - Z' ω) 2 P))).norm
  rw [← integral_sub (hint (Z n) (hZ n)) (hint Z' hZ')]
  calc ‖∫ ω, (Complex.exp ((inner ℝ (Z n ω) u : ℝ) * Complex.I) -
          Complex.exp ((inner ℝ (Z' ω) u : ℝ) * Complex.I)) ∂P‖
      ≤ ∫ ω, ‖u‖ * ‖Z n ω - Z' ω‖ ∂P := by
        refine norm_integral_le_of_norm_le (hi.const_mul ‖u‖) (Filter.Eventually.of_forall fun ω => ?_)
        refine (norm_exp_sub_le _ _).trans ?_
        rw [← inner_sub_left]
        simpa [mul_comm] using abs_real_inner_le_norm (Z n ω - Z' ω) u
    _ = ‖u‖ * ∫ ω, ‖Z n ω - Z' ω‖ ∂P := integral_const_mul _ _
    _ ≤ ‖u‖ * (eLpNorm (fun ω => Z n ω - Z' ω) 2 P).toReal :=
        mul_le_mul_of_nonneg_left (integral_norm_le_eLpNorm hm hn.ne) (norm_nonneg _)

omit [DecidableEq ι] in
theorem quadform_tendsto {Γ : ℕ → Matrix ι ι ℝ} {Γ' : Matrix ι ι ℝ}
    (h : ∀ i j, Tendsto (fun n => Γ n i j) atTop (𝓝 (Γ' i j))) (x : ι → ℝ) :
    Tendsto (fun n => x ⬝ᵥ Γ n *ᵥ x) atTop (𝓝 (x ⬝ᵥ Γ' *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  exact tendsto_finsetSum _ fun j _ => (h i j).mul_const _

omit [IsProbabilityMeasure P] in
theorem memLp_coord {Z : Ω → EuclideanSpace ℝ ι} {Γ : Matrix ι ι ℝ} (hZ : Measurable Z)
    (hlaw : P.map Z = multivariateGaussian 0 Γ) (i : ι) :
    MemLp (fun ω => Z ω i) 2 P := by
  have h := memLp_cc (0 : EuclideanSpace ℝ ι) (Γ := Γ) i
  rw [← hlaw] at h
  simpa [Function.comp_def] using h.comp_of_map hZ.aemeasurable

omit [IsProbabilityMeasure P] in
theorem cov_eq {Z : Ω → EuclideanSpace ℝ ι} {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (hZ : Measurable Z) (hlaw : P.map Z = multivariateGaussian 0 Γ) (i j : ι) :
    ∫ ω, Z ω i * Z ω j ∂P = Γ i j := by
  have h := second_moment (0 : EuclideanSpace ℝ ι) hΓ i j
  have hc : Continuous fun x : EuclideanSpace ℝ ι => (x i - (0 : EuclideanSpace ℝ ι) i) *
      (x j - (0 : EuclideanSpace ℝ ι) j) :=
    ((PiLp.continuous_apply 2 _ i).sub continuous_const).mul
      ((PiLp.continuous_apply 2 _ j).sub continuous_const)
  rw [← hlaw, integral_map hZ.aemeasurable hc.aestronglyMeasurable] at h
  simpa using h

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem diff_coord {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω → EuclideanSpace ℝ ι}
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - Z' ω) 2 P) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun n => eLpNorm (fun ω => Z n ω i - Z' ω i) 2 P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun n => eLpNorm_mono fun ω => by simpa using PiLp.norm_apply_le (Z n ω - Z' ω) i)

omit [IsProbabilityMeasure P] in
theorem memLp_limit {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω → EuclideanSpace ℝ ι}
    {Γ : ℕ → Matrix ι ι ℝ} (hZ : ∀ n, Measurable (Z n))
    (hlaw : ∀ n, P.map (Z n) = multivariateGaussian 0 (Γ n)) (hZ' : Measurable Z')
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - Z' ω) 2 P) atTop (𝓝 0)) (i : ι) :
    MemLp (fun ω => Z' ω i) 2 P := by
  obtain ⟨N, hN⟩ := (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hm : AEStronglyMeasurable (fun ω => Z N ω - Z' ω) P := ((hZ N).sub hZ').aestronglyMeasurable
  have hd : MemLp (fun ω => Z N ω - Z' ω) 2 P := ⟨hm, hN⟩
  have hd' : MemLp (fun ω => Z N ω i - Z' ω i) 2 P :=
    hd.of_le (((PiLp.continuous_apply 2 _ i).measurable.comp ((hZ N).sub hZ')).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by simpa using PiLp.norm_apply_le (Z N ω - Z' ω) i)
  exact ((memLp_coord (hZ N) (hlaw N) i).sub hd').ae_eq
    (Filter.Eventually.of_forall fun ω => by simp)

theorem limit_thm (Z : ℕ → Ω → EuclideanSpace ℝ ι) (Z' : Ω → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι ι ℝ)
    (hZ : ∀ n, (Γ n).PosSemidef ∧ Measurable (Z n) ∧ P.map (Z n) = multivariateGaussian 0 (Γ n))
    (hZ' : Measurable Z')
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - Z' ω) 2 P) atTop (𝓝 0)) :
    let Γ' : Matrix ι ι ℝ := fun i j => ∫ ω, Z' ω i * Z' ω j ∂P
    (∀ i j, Tendsto (fun n => Γ n i j) atTop (𝓝 (Γ' i j))) ∧
      Γ'.PosSemidef ∧ P.map Z' = multivariateGaussian 0 Γ' := by
  intro Γ'
  have hm : ∀ n, Measurable (Z n) := fun n => (hZ n).2.1
  have hl : ∀ n, P.map (Z n) = multivariateGaussian 0 (Γ n) := fun n => (hZ n).2.2
  have hP : ∀ n, (Γ n).PosSemidef := fun n => (hZ n).1
  have hconv : ∀ i j, Tendsto (fun n => Γ n i j) atTop (𝓝 (Γ' i j)) := by
    intro i j
    have := tendsto_integral_mul (P := P) (f := fun n ω => Z n ω i) (g := fun n ω => Z n ω j)
      (f' := fun ω => Z' ω i) (g' := fun ω => Z' ω j) (fun n => memLp_coord (hm n) (hl n) i)
      (fun n => memLp_coord (hm n) (hl n) j) (memLp_limit hm hl hZ' h i)
      (memLp_limit hm hl hZ' h j) (diff_coord h i) (diff_coord h j)
    simpa [cov_eq (hP _) (hm _) (hl _)] using this
  have hsym : Γ'.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Γ', mul_comm]
  have hpsd : Γ'.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hsym, fun x => ?_⟩
    have hq := quadform_tendsto hconv x
    simp only [star_trivial]
    exact ge_of_tendsto' hq fun n => by simpa using (hP n).dotProduct_mulVec_nonneg x
  refine ⟨hconv, hpsd, ?_⟩
  haveI : IsProbabilityMeasure (P.map Z') := Measure.isProbabilityMeasure_map hZ'.aemeasurable
  apply Measure.ext_of_charFun
  ext u
  have hlim := tendsto_charFun hm hZ' h u
  have e1 : ∀ n, ∫ ω, Complex.exp ((inner ℝ (Z n ω) u : ℝ) * Complex.I) ∂P =
      Complex.exp (inner ℝ u (0 : EuclideanSpace ℝ ι) * Complex.I -
        ((u.ofLp ⬝ᵥ (Γ n) *ᵥ u.ofLp : ℝ) : ℂ) / 2) := by
    intro n
    have := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) (hP n) u
    rw [← hl n, charFun_apply, integral_map (hm n).aemeasurable (by fun_prop)] at this
    simpa using this
  have hq := quadform_tendsto hconv u.ofLp
  have hlim2 : Tendsto (fun n => Complex.exp (inner ℝ u (0 : EuclideanSpace ℝ ι) * Complex.I -
        ((u.ofLp ⬝ᵥ (Γ n) *ᵥ u.ofLp : ℝ) : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (inner ℝ u (0 : EuclideanSpace ℝ ι) * Complex.I -
        ((u.ofLp ⬝ᵥ Γ' *ᵥ u.ofLp : ℝ) : ℂ) / 2))) := by
    refine ((Complex.continuous_exp.tendsto _).comp ?_)
    exact tendsto_const_nhds.sub (((Complex.continuous_ofReal.tendsto _).comp hq).div_const 2)
  have hu := tendsto_nhds_unique hlim (hlim2.congr fun n => (e1 n).symm)
  rw [charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hpsd u, charFun_apply,
    integral_map hZ'.aemeasurable (by fun_prop), hu]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The coefficients of the logarithm series. -/
def logCoef (n : ℕ) : ℝ := if n = 0 then 0 else (-1) ^ (n + 1) / n

theorem tendsto_logCoef_ratio :
    Tendsto (fun n : ℕ => ‖logCoef (n + 1)‖ / ‖logCoef n‖) atTop (𝓝 1) := by
  have h := tendsto_natCast_div_add_atTop (1 : ℝ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp only [logCoef, if_neg hn0, if_neg (Nat.succ_ne_zero n), Real.norm_eq_abs, abs_div,
    abs_pow, abs_neg, abs_one, one_pow]
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)), abs_of_pos this]
  push_cast
  field_simp

theorem one_le_radius_logCoef :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars (Matrix (Fin N) (Fin N) ℂ) logCoef).radius := by
  have := FormalMultilinearSeries.inv_le_ofScalars_radius_of_tendsto
    (Matrix (Fin N) (Fin N) ℂ) logCoef (r := 1) one_ne_zero (by simpa using tendsto_logCoef_ratio)
  exact le_trans (by simp) this

theorem analyticAt_logSum {W : Matrix (Fin N) (Fin N) ℂ} (hW : ‖W‖ < 1) :
    AnalyticAt ℝ (FormalMultilinearSeries.ofScalarsSum (E := Matrix (Fin N) (Fin N) ℂ) logCoef) W := by
  have hr : 0 < (FormalMultilinearSeries.ofScalars (Matrix (Fin N) (Fin N) ℂ) logCoef).radius :=
    lt_of_lt_of_le zero_lt_one one_le_radius_logCoef
  have h := (FormalMultilinearSeries.ofScalars (Matrix (Fin N) (Fin N) ℂ) logCoef).hasFPowerSeriesOnBall hr
  refine h.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ one_le_radius_logCoef
  rw [← ENNReal.ofReal_one, ← ofReal_norm]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _) |>.2 hW

theorem tsum_shift {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    (f : ℕ → E) (h0 : f 0 = 0) : ∑' n, f n = ∑' k, f (k + 1) := by
  by_cases hs : Summable (fun k : ℕ => f (k + 1))
  · rw [((summable_nat_add_iff 1).1 hs).tsum_eq_zero_add, h0, zero_add]
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable]
    exact fun h => hs ((summable_nat_add_iff 1).2 h)

theorem logSeries_eq (V : Matrix (Fin N) (Fin N) ℂ) :
    logSeries V = FormalMultilinearSeries.ofScalarsSum (E := Matrix (Fin N) (Fin N) ℂ) logCoef (V - 1) := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq,
    tsum_shift (fun n => logCoef n • (V - 1) ^ n) (by simp [logCoef])]
  unfold logSeries
  refine tsum_congr fun k => ?_
  rw [← Complex.coe_smul]
  congr 1
  simp only [logCoef, Nat.succ_ne_zero, if_false]
  push_cast
  rw [show (-1 : ℂ) ^ (k + 1 + 1) = (-1) ^ k by ring]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

theorem integral_mix {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (μ : Measure β) [IsProbabilityMeasure μ] (κ : Kernel β α) [IsMarkovKernel κ]
    (hP : P = κ ∘ₘ μ) {g : α → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    ∫ x, g x ∂P = ∫ b, ∫ x, g x ∂κ b ∂μ := by
  subst hP
  rw [← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  have hi : Integrable (fun p : β × α => g p.2) (μ ⊗ₘ κ) :=
    Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable M
      (ae_of_all _ fun p => by simpa using hM p.2)
  exact Measure.integral_compProd hi

theorem integral_bound {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {g : α → ℝ} (M : ℝ) (hM : ∀ x, |g x| ≤ M) : |∫ x, g x ∂P| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := g) (C := M)
    (ae_of_all _ fun x => by simpa using hM x)
  simpa [Real.norm_eq_abs] using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem chainLaw_eq_comp (j : ℕ) (h : F.Def j) :
    F.chainLaw j h = (⟨F.chainFrom j, measurable_chainFrom F j⟩ :
      Kernel (Field (Torus (F.side 0)) (SU N)) (F.chainSpace j)) ∘ₘ
        wilsonLaw (F.side 0) (F.βs 0) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  have := lintegral_chainLaw F j h (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at this
  rw [this]
  refine lintegral_congr fun U => ?_
  rw [lintegral_indicator_one hs]
  rfl

theorem ae_chainBase_eq (j : ℕ) (U : Field (Torus (F.side 0)) (SU N)) :
    ∀ᵐ x ∂(F.chainFrom j U), F.chainBase j x = U := by
  have h := (indep_chainFrom F j U).2.1
  have hm : MeasurableSet {x | F.chainBase j x = U} :=
    (measurable_chainBase F j) (measurableSet_singleton U)
  rw [ae_iff]
  have : ((F.chainFrom j U).map (F.chainBase j)) {U}ᶜ = (Measure.dirac U) {U}ᶜ := by
    have h' : (F.chainFrom j U).map (F.chainBase j) = Measure.dirac U := h
    rw [h']
  rw [Measure.map_apply (measurable_chainBase F j) (measurableSet_singleton U).compl] at this
  rw [Measure.dirac_apply' _ (measurableSet_singleton U).compl] at this
  have e : {a | ¬F.chainBase j a = U} = (F.chainBase j ⁻¹' {U})ᶜ := rfl
  rw [e]
  simpa using this

instance isProbabilityMeasure_kernelFrom0 (j : ℕ) (h : F.Def j)
    (U : Field (Torus (F.side 0)) (SU N)) : IsProbabilityMeasure (F.kernelFrom0 j h U) := by
  haveI := isProbabilityMeasure_chainFrom F j U
  rw [kernelFrom0_eq F j h U]
  exact Measure.isProbabilityMeasure_map (F.measurable_chainU j h).aemeasurable

theorem setIntegral_chainU (j : ℕ) (h : F.Def j) {G : Field (Torus (F.side j)) (SU N) → ℝ}
    (hG : Measurable G) (M : ℝ) (hM : ∀ x, |G x| ≤ M) {S : Set (Field (Torus (F.side 0)) (SU N))}
    (hS : MeasurableSet S) :
    ∫ x in F.chainBase j ⁻¹' S, G (F.chainU j h x) ∂(F.chainLaw j h) =
      ∫ U in S, ∫ V, G V ∂(F.kernelFrom0 j h U) ∂(wilsonLaw (F.side 0) (F.βs 0)) := by
  haveI := F.isProbabilityMeasure_chainLaw j h
  have hU := F.measurable_chainU j h
  have hB := measurable_chainBase F j
  have hpre : MeasurableSet (F.chainBase j ⁻¹' S) := hB hS
  rw [← integral_indicator hpre, ← integral_indicator hS]
  haveI : IsMarkovKernel (⟨F.chainFrom j, measurable_chainFrom F j⟩ :
      Kernel (Field (Torus (F.side 0)) (SU N)) (F.chainSpace j)) :=
    ⟨fun U => isProbabilityMeasure_chainFrom F j U⟩
  haveI := isProbabilityMeasure_wilsonLaw N (F.side 0) (F.βs 0)
  have hgm : Measurable fun x => G (F.chainU j h x) := hG.comp hU
  rw [integral_mix (F.chainLaw j h) (wilsonLaw (F.side 0) (F.βs 0))
    (⟨F.chainFrom j, measurable_chainFrom F j⟩ :
      Kernel (Field (Torus (F.side 0)) (SU N)) (F.chainSpace j)) (chainLaw_eq_comp F j h)
    (hgm.indicator hpre) |M| (fun x => by
      by_cases hx : x ∈ F.chainBase j ⁻¹' S
      · rw [Set.indicator_of_mem hx]; exact (hM _).trans (le_abs_self M)
      · rw [Set.indicator_of_notMem hx]; simp)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change ∫ x, (F.chainBase j ⁻¹' S).indicator (fun x => G (F.chainU j h x)) x ∂(F.chainFrom j U) =
    S.indicator (fun U => ∫ V, G V ∂(F.kernelFrom0 j h U)) U
  have hk : ∫ V, G V ∂(F.kernelFrom0 j h U) = ∫ x, G (F.chainU j h x) ∂(F.chainFrom j U) := by
    rw [kernelFrom0_eq F j h U, integral_map hU.aemeasurable hG.aestronglyMeasurable]
  by_cases hUS : U ∈ S
  · rw [Set.indicator_of_mem hUS, hk]
    refine integral_congr_ae ?_
    filter_upwards [ae_chainBase_eq F j U] with x hx
    rw [Set.indicator_of_mem (show x ∈ F.chainBase j ⁻¹' S by rw [Set.mem_preimage, hx]; exact hUS)]
  · rw [Set.indicator_of_notMem hUS]
    have : ∀ᵐ x ∂(F.chainFrom j U),
        (F.chainBase j ⁻¹' S).indicator (fun x => G (F.chainU j h x)) x = 0 := by
      filter_upwards [ae_chainBase_eq F j U] with x hx
      exact Set.indicator_of_notMem (by rw [Set.mem_preimage, hx]; exact hUS) _
    rw [integral_congr_ae this]
    simp

theorem condExp_chain (j : ℕ) (h : F.Def j) (G : Field (Torus (F.side j)) (SU N) → ℝ)
    (hG : IsBoundedBorel G) :
    condExp (MeasurableSpace.comap (F.chainBase j) inferInstance) (F.chainLaw j h)
        (G ∘ F.chainU j h) =ᵐ[F.chainLaw j h]
      fun x => ∫ V, G V ∂(F.kernelFrom0 j h (F.chainBase j x)) := by
  obtain ⟨hGm, M, hM⟩ := hG
  haveI := F.isProbabilityMeasure_chainLaw j h
  have hU := F.measurable_chainU j h
  have hB := measurable_chainBase F j
  have hm : MeasurableSpace.comap (F.chainBase j) inferInstance ≤ (inferInstance : MeasurableSpace (F.chainSpace j)) :=
    hB.comap_le
  let κ0 : Kernel (Field (Torus (F.side 0)) (SU N)) (Field (Torus (F.side j)) (SU N)) :=
    ⟨F.kernelFrom0 j h, F.measurable_kernelFrom0 j h⟩
  have hEm : Measurable fun U => ∫ V, G V ∂(F.kernelFrom0 j h U) :=
    (hGm.stronglyMeasurable.integral_kernel (κ := κ0)).measurable
  have hEb : ∀ U, |∫ V, G V ∂(F.kernelFrom0 j h U)| ≤ M := fun U => integral_bound _ M hM
  have hgm : Measurable fun x => ∫ V, G V ∂(F.kernelFrom0 j h (F.chainBase j x)) := hEm.comp hB
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (f := G ∘ F.chainU j h) ?_ ?_ ?_ ?_).symm
  · exact Integrable.of_bound (hGm.comp hU).aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa using hM _)
  · intro s _ _
    exact (Integrable.of_bound hgm.aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa using hEb _)).integrableOn
  · intro s hs _
    obtain ⟨S, hS, rfl⟩ := hs
    have hmap : (F.chainLaw j h).map (F.chainBase j) = wilsonLaw (F.side 0) (F.βs 0) :=
      (indep_chainLaw F j h).2.1
    rw [← setIntegral_map hS hEm.aestronglyMeasurable hB.aemeasurable, hmap]
    exact (setIntegral_chainU F j h hGm M hM hS).symm
  · have hmeas : Measurable[MeasurableSpace.comap (F.chainBase j) inferInstance]
        (fun x => ∫ V, G V ∂(F.kernelFrom0 j h (F.chainBase j x))) :=
      hEm.comp (comap_measurable (F.chainBase j))
    exact hmeas.stronglyMeasurable.aestronglyMeasurable

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

open Classical in
/-- `χ̂(U')`: the cut-off as a function of the gauge transformed field. -/
def chiHat (S : EventSetting F m hm1 c₁ χ₀ D) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  ∏ e ∈ Finset.univ.filter (LinkOfCellsT (F.side_succ hm1) S.o S.RY),
    χ₀ (‖Ahat S U e‖ / Real.log (F.βs m) ^ (2 * D + 7))

theorem chi_nonneg (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    0 ≤ S.chi U V := by
  classical
  unfold EventSetting.chi
  exact Finset.prod_nonneg fun e _ => (hχ.2.1 _).1

theorem chi_le_one (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    S.chi U V ≤ 1 := by
  classical
  unfold EventSetting.chi
  exact Finset.prod_le_one (fun e _ => (hχ.2.1 _).1) fun e _ => (hχ.2.1 _).2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem piK_herm (k : Dir → ℝ) : (piK k)ᴴ = piK k := piOf_herm _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {L : ℕ+} {h : ℕ}

theorem hol_congr_LinkRP {W U : Field (Torus L) (SU N)} {p : Plaq (Torus L)}
    (hWU : ∀ k, W (p.links k) = U (p.links k)) : YMFlow.hol W p = YMFlow.hol U p := by
  rw [hol_eq, hol_eq, hWU, hWU, hWU, hWU]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ}

theorem proj_unit (L : ℕ+) (i : Dir) : YMFlow.proj L (YMFlow.unit i : Pt ℤ) = YMFlow.unit i := by
  funext k
  by_cases h : k = i
  · subst h; simp [YMFlow.proj, YMFlow.unit]
  · simp [YMFlow.proj, YMFlow.unit, h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem continuous_coordGrad {R : Type} [DecidableEq R] [Fintype R]
    {g : Field R (Lie N) → ℝ} (hg : ContDiff ℝ 1 g) (e : Link R) :
    Continuous fun A => coordGrad g A e := by
  have h1 : ∀ A, fderiv ℝ (fun X : Lie N => g (A + atLink e X)) 0 =
      (fderiv ℝ g A).comp (ContinuousLinearMap.single ℝ (fun _ : Link R => Lie N) e) := by
    intro A
    have hl : HasFDerivAt (fun X : Lie N => A + atLink e X)
        (ContinuousLinearMap.single ℝ (fun _ : Link R => Lie N) e) 0 := by
      have := (ContinuousLinearMap.single ℝ (fun _ : Link R => Lie N) e).hasFDerivAt
        (x := (0 : Lie N))
      exact (this.const_add A).congr_of_eventuallyEq (Filter.Eventually.of_forall fun X => by
        simp [atLink])
    have h0 : A + atLink e (0 : Lie N) = A := by simp [atLink]
    have hg' : HasFDerivAt g (fderiv ℝ g A) (A + atLink e (0 : Lie N)) := by
      rw [h0]; exact ((hg.differentiable one_ne_zero) _).hasFDerivAt
    exact (hg'.comp (0 : Lie N) hl).fderiv
  have hc : Continuous fun A => fderiv ℝ g A := hg.continuous_fderiv one_ne_zero
  simp only [coordGrad, h1]
  exact (InnerProductSpace.toDual ℝ (Lie N)).symm.continuous.comp
    (hc.clm_comp continuous_const)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow Filter Topology

/-- `δ ↦ E[∏_x (g_x + δ)]` is continuous at `0` (note:1131, "a polynomial in `δ`"). -/
theorem continuousAt_integral_prod {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {ι : Type} [Fintype ι] (g : ι → Ω → ℝ) (hm : ∀ x, Measurable (g x))
    {M : ℝ} (hM : ∀ x ω, |g x ω| ≤ M) :
    ContinuousAt (fun δ : ℝ => ∫ ω, ∏ x, (g x ω + δ) ∂ν) 0 := by
  refine continuousAt_of_dominated (bound := fun _ => (M + 1) ^ Fintype.card ι) ?_ ?_
    (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun δ =>
      (Finset.measurable_prod _ fun x _ => (hm x).add_const δ).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with δ hδ
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ x, |g x ω + δ| ≤ ∏ _x : ι, (M + 1) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun x _ => by
            calc |g x ω + δ| ≤ |g x ω| + |δ| := abs_add_le _ _
              _ ≤ M + 1 := add_le_add (hM x ω) (_root_.abs_le.2 ⟨hδ.1.le, hδ.2.le⟩)
      _ = (M + 1) ^ Fintype.card ι := by simp
  · exact Filter.Eventually.of_forall fun ω =>
      (continuous_finsetProd _ fun x _ => continuous_const.add continuous_id).continuousAt

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory

theorem momentStmt : _root_.YMFlow.Facts.Gauss.MomentStmt := by
  intro ι _ _ m Γ hΓ
  exact ⟨mgf_eq m hΓ, fun i p hp => abs_moment m hΓ i p hp, third_moment m hΓ,
    fun i j k l => fourth_moment m hΓ i j k l, integrable_exp m hΓ,
    fun i p hp => ⟨integrable_abs m hΓ i p hp, integrable_abs_std p hp⟩⟩

theorem modelStmt : _root_.YMFlow.Facts.Gauss.ModelIntegralStmt :=
  ⟨fun t R ht => model_one t R ht, fun t ht => model_two t ht⟩

theorem limitStmt : _root_.YMFlow.Facts.Gauss.LimitStmt := by
  intro ι _ _ Ω _ P _ Z Z' Γ hZ hZ' h
  exact limit_thm Z Z' Γ hZ hZ' h

theorem realizeStmt : _root_.YMFlow.Facts.Gauss.RealizeStmt := by
  intro ι _ _ m A Γ h
  exact YMFlow.Lib.Gaussian.realize m A Γ h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace Filter Topology Set
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem exp_scale_mul_neg (s : ℝ) (A : Lie N) :
    exp (scaleMat N s A) * exp (scaleMat N (-s) A) = 1 := by
  have h : exp (scaleMat N s A + scaleMat N (-s) A) =
      exp (scaleMat N s A) * exp (scaleMat N (-s) A) :=
    Matrix.exp_add_of_commute _ _ (by
      simp only [scaleMat_apply, neg_smul]
      exact (Commute.refl _).neg_right)
  rw [← h]
  have : scaleMat N s A + scaleMat N (-s) A = 0 := by
    simp only [scaleMat_apply, neg_smul]; abel
  rw [this, exp_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The clauses (1)-(6) of `Given`, note:418. -/
theorem given (F : Flow K) (j : ℕ) (h : F.Def j) : _root_.YMFlow.Joint.Given F j h :=
  ⟨kernelFrom0_eq F j h, indep_chainFrom F j,
    fun f hf => lintegral_chainLaw F j h f hf,
    fun k hk => map_chainDrop F j h k hk,
    measurable_chainFrom F j, fun U => isProbabilityMeasure_kernelFrom0 F j h U,
    fun G hG => condExp_chain F j h G hG⟩

theorem step (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) : _root_.YMFlow.Joint.Step F m hm1 := by
  haveI : IsProbabilityMeasure (F.law m hm1.prev) := by
    rw [← F.chainLaw_map_chainU m hm1.prev]
    haveI := F.isProbabilityMeasure_chainLaw m hm1.prev
    exact Measure.isProbabilityMeasure_map (F.measurable_chainU m hm1.prev).aemeasurable
  refine ⟨?_, ?_, F.chainLaw_map_pair m hm1⟩
  · exact prod_map_eq_bind (F.law m hm1.prev) (lawR F m) (F.measurable_stepMap m hm1)
  · intro f hf
    exact lintegral_pair_map (F.law m hm1.prev) (lawR F m) (F.measurable_stepMap m hm1) hf

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow MeasureTheory

theorem isCompact_kbox : IsCompact kbox := by
  rw [YMFlow.Lib.Misc.kbox_eq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix MeasureTheory

theorem idK_act (B : Field ℤ ℝ) : Kern.idK.act B = B := by
  funext e
  simp [Kern.act, Kern.idK]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open YMFlow

theorem absSU_le_two {N : ℕ} (V : SU N) : absSU V ≤ 2 := by
  unfold absSU
  calc Real.sqrt (2 * rho V) ≤ Real.sqrt (2 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [(rho_mem_Icc V).2])
    _ = 2 := Real.sqrt_sq (by norm_num)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

theorem ldist_le_sdiam {X : Finset (Link (Torus L))} {e e' : Link (Torus L)} (he : e ∈ X)
    (he' : e' ∈ X) : ldist e e' ≤ sdiam X := by
  unfold sdiam
  exact Finset.le_sup (f := fun ee : Link (Torus L) × Link (Torus L) => ldist ee.1 ee.2) (b := (e, e'))
    (Finset.mem_product.2 ⟨he, he'⟩)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace Filter Topology Set
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem norm_exp_sub_le_F2_6 {Z Z' : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ lieSub N)
    (hZ' : Z' ∈ lieSub N) : ‖exp Z' - exp Z‖ ≤ ‖Z' - Z‖ := by
  refine (lieSub N).convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun Z : Matrix (Fin N) (Fin N) ℂ => exp Z) (C := 1)
    (fun x _ => ((contDiff_exp 1).differentiable one_ne_zero) x) (fun x hx => ?_) hZ hZ' |>.trans
    (by rw [one_mul])
  have h := norm_iteratedFDeriv_exp_le (X := x) hx.1 (j := 1) le_rfl
  rwa [norm_iteratedFDeriv_one] at h

/-- right multiplication by a matrix. -/
def rightMul (c : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A * c
      map_add' := fun _ _ => add_mul _ _ _
      map_smul' := fun r A => by simp }

theorem norm_rightMul_apply_le {c : Matrix (Fin N) (Fin N) ℂ} (hc : c * star c = 1)
    (A : Matrix (Fin N) (Fin N) ℂ) : ‖rightMul c A‖ ≤ ‖A‖ := by
  have : rightMul c A = A * c := rfl
  rw [this, frob_mul_unitary_right hc A]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {F : Kern}

theorem norm_entry_le_mnorm (M : Matrix Dir Dir ℂ) (i i' : Dir) : ‖M i i'‖ ≤ mnorm M := by
  unfold mnorm
  exact (norm_le_pi_norm (fun j => M i j) i').trans (norm_le_pi_norm (fun i j => M i j) i)

theorem small_of_forall (δ M : ℝ) (hM : 0 ≤ M) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → δ ≤ M * t) : δ ≤ 0 := by
  by_contra hδ
  push Not at hδ
  have hM1 : 0 < M + 1 := by linarith
  set t := min 1 (δ / (2 * (M + 1))) with ht
  have h0 : 0 < t := lt_min one_pos (by positivity)
  have h1 : t ≤ 1 := min_le_left _ _
  have h2 : t ≤ δ / (2 * (M + 1)) := min_le_right _ _
  have := h t h0 h1
  have h3 : M * t ≤ M * (δ / (2 * (M + 1))) := by gcongr
  have h4 : M * (δ / (2 * (M + 1))) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

theorem natAbs_le_of_abs_le {z : ℤ} {B : ℕ} (h : |z| ≤ B) : z.natAbs ≤ B := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem abs_unit_le (i : Dir) (a : Dir) : |(YMFlow.unit i : Pt ℤ) a| ≤ 1 := by
  rw [unit_apply]
  split_ifs <;> simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- `ℓ²` of the links. -/
abbrev LL : Type := L2 (Link ℤ)

/-- A square summable field as an element of `ℓ²`. -/
def ofF (A : Field ℤ ℝ) (hA : Memℓ2 A) : LL := ⟨A, memℓp_two_iff.2 hA⟩

theorem ofF_apply (A : Field ℤ ℝ) (hA : Memℓ2 A) (e : Link ℤ) : ofF A hA e = A e := rfl

theorem memℓ2_coe (x : LL) : Memℓ2 ⇑x := L2.summable_sq x

theorem l2inner_eq (A B : Field ℤ ℝ) (hA : Memℓ2 A) (hB : Memℓ2 B) :
    l2inner A B = inner ℝ (ofF A hA) (ofF B hB) := by
  rw [L2.inner_eq]; rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow MeasureTheory
variable {N : ℕ} {L : ℕ+} {h : ℕ}

/-- The index set of the real and imaginary parts of the entries. -/
abbrev Idx (N : ℕ) := Fin N × Fin N × Bool

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal
variable {N : ℕ}

theorem vanishes_smul {l : ℕ} (c : ℝ) {F : Form N l} (h : F.VanishesOnGrad) :
    (c • F).VanishesOnGrad := by
  intro A i φ
  have := h A i φ
  unfold Form.evalFin at this ⊢
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, this, mul_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

/-- Reduction of an integer modulo `2m+1` into `[-m, m]`. -/
def cenInt (m : ℕ) (n : ℤ) : ℤ := (n + m) % (2 * m + 1) - m

/-- `|k|²` for a real momentum. -/
noncomputable def sqn (k : Dir → ℝ) : ℝ := ∑ i, k i ^ 2

theorem sqn_nonneg (k : Dir → ℝ) : 0 ≤ sqn k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsq_eq_Symbols (κ : Dir → ℝ) : hsq κ = ∑ i, (2 - 2 * Real.cos (κ i)) := by
  unfold hsq hvec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_apply]
  have h1 : (Complex.exp (Complex.I * (κ i : ℂ)) - 1).re = Real.cos (κ i) - 1 := by
    rw [mul_comm, Complex.sub_re, Complex.exp_ofReal_mul_I_re]; simp
  have h2 : (Complex.exp (Complex.I * (κ i : ℂ)) - 1).im = Real.sin (κ i) := by
    rw [mul_comm, Complex.sub_im, Complex.exp_ofReal_mul_I_im]; simp
  rw [h1, h2]
  nlinarith [Real.sin_sq_add_cos_sq (κ i)]

theorem two_sub_le (u : ℝ) : 2 - 2 * Real.cos u ≤ u ^ 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem measurable_absHol {L : ℕ+} (q : Plaq (Torus L)) :
    Measurable fun V : Field (Torus L) (SU N) => absSU (YMFlow.hol V q) := by
  apply YMFlow.Lib.Gaussian.measurable_absSU.comp
  unfold YMFlow.hol
  fun_prop

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem isOpen_stripS (W : ℝ) : IsOpen (stripS W) := by
  have : stripS W = ⋂ α, {k : Dir → ℂ | |(k α).im| < W} := by ext k; simp [stripS]
  rw [this]
  exact isOpen_iInter_of_finite fun α =>
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply α)))
      continuous_const

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Set Metric Filter Topology MeasureTheory Matrix
open YMFlow

theorem measurableSet_kbox : MeasurableSet kbox := by
  unfold kbox
  exact measurableSet_Icc

theorem piK_apply (k : Dir → ℝ) (i j : Dir) :
    piK k i j = (1 : Matrix Dir Dir ℂ) i j - ((hsq k : ℂ))⁻¹ * (hvec k i * star (hvec k j)) := by
  unfold piK piOf projOf
  rw [YMFlow.Lib.Misc.hsq_dot, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rfl

theorem norm_hvec_sq_le (k : Dir → ℝ) (i : Dir) : ‖hvec k i‖ ^ 2 ≤ hsq k := by
  unfold hsq
  rw [Complex.sq_norm]
  exact Finset.single_le_sum (f := fun j => Complex.normSq (hvec k j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem continuous_hvec_Maxwell (i : Dir) : Continuous fun k : Dir → ℝ => hvec k i := by
  unfold hvec
  fun_prop

theorem measurable_piK (i j : Dir) : Measurable fun k => piK k i j := by
  simp_rw [piK_apply]
  exact measurable_const.sub ((Complex.measurable_ofReal.comp continuous_hsq.measurable).inv.mul
    ((YMFlow.Lib.Misc.continuous_hvec_Maxwell i).mul (YMFlow.Lib.Misc.continuous_hvec_Maxwell j).star).measurable)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The data with the function `W` replaced (note, proof of Statement 2.16). -/
def mkData {α : ℝ} {L : ℕ+} {H : Field (Torus L) (SU N) → ℝ} {C : ℝ} {Cj' : ℕ → ℝ}
    (d0 : AdmissibleData N c C Cj L α H) (W' : LocalTerms N c Cj')
    (hW : ∀ U : Field (Torus L) (SU N), W'.onTorus U = d0.W.onTorus U - d0.W.onTorus (1 : Field (Torus L) (SU N)))
    (hsd : SecondDerivBounds W' C) : AdmissibleData N c C Cj' L α H where
  three_le := d0.three_le
  continuous := d0.continuous
  τ := d0.τ
  tau_bounds := d0.tau_bounds
  W := W'
  W_inv := by
    have funext_eq : (W'.onTorus (L := L)) = fun U => d0.W.onTorus U - d0.W.onTorus 1 :=
      funext hW
    rw [funext_eq]
    refine ⟨fun g U => ?_, fun Θ U => ?_⟩
    · simp only [d0.W_inv.1 g U]
    · simp only [d0.W_inv.2 Θ U]
  W_second := hsd
  E := d0.E
  E_inv := d0.E_inv
  E_gauge := d0.E_gauge
  E_dep := d0.E_dep
  E_smooth := d0.E_smooth
  E_flat := d0.E_flat
  E_bound := d0.E_bound
  E_affine := d0.E_affine
  HS_const := by
    obtain ⟨k, hk⟩ := d0.HS_const
    refine ⟨k + α * d0.W.onTorus (1 : Field (Torus L) (SU N)), fun U hU => ?_⟩
    have := hk U hU
    rw [hW U]
    linarith
  large_one := fun U => by
    have h1 := d0.large_one U
    rw [hW U, hW (1 : Field (Torus L) (SU N))]
    linarith
  large_two := d0.large_two

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius
variable {L : ℕ+} {j : ℕ}

theorem proj_add (a b : Pt ℤ) : YMFlow.proj L (a + b) = YMFlow.proj L a + YMFlow.proj L b := by
  funext i; simp [YMFlow.proj]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}

theorem projLink_tgt (L : ℕ+) (e : Link ℤ) : (projLink L e).tgt = YMFlow.proj L e.tgt := by
  simp [projLink, Link.tgt, YMFlow.Lib.Misc.proj_add, proj_unit]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius
variable {L : ℕ+} {j : ℕ}

theorem proj_sub (a b : Pt ℤ) : YMFlow.proj L (a - b) = YMFlow.proj L a - YMFlow.proj L b := by
  funext i; simp [YMFlow.proj]

end YMFlow.Lib.Misc
