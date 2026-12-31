module

public import SigmaModel.Statements.Stable.Positivity
public import SigmaModel.Proofs.Bg.Sphere.Moments.Signs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# RotorMonomialNonnegative and RotorCorrelationNonnegative

L5527, L6190 and L6512 use the bond expansion and sphere coordinate signs.
The polynomial truncations have nonnegative coefficients in the spin coordinates.
-/

public section

open Filter MeasureTheory MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace SigmaModel

private theorem integral_coordinate_powers_nonnegative {V : Type*} [Fintype V] {n : ℕ}
    (hn : 0 < n) (a : V × Fin n → ℕ) :
    0 ≤ ∫ q : Config V n, (∏ x, ∏ i, (q x : Amb n) i ^ a (x, i)) ∂productUnif V n := by
  have := isProbabilityMeasure_sphUnif hn
  rw [productUnif, integral_fintype_prod_eq_prod (fun x (q : Sph n) =>
    ∏ i, (q : Amb n) i ^ a (x, i))]
  exact Finset.prod_nonneg fun x _ => (Bg.SphereMonomialSigns.proof n (fun i => a (x, i))).2.2

private noncomputable def evalAt {V : Type*} {n : ℕ} (q : Config V n) :
    MvPolynomial (V × Fin n) ℝ≥0 →+* ℝ :=
  eval₂Hom NNReal.toRealHom fun z => (q z.1 : Amb n) z.2

private theorem evalAt_monomial {V : Type*} [Fintype V] {n : ℕ}
    (q : Config V n) (a : V × Fin n →₀ ℕ) (c : ℝ≥0) :
    evalAt q (monomial a c) = (c : ℝ) * ∏ x, ∏ i, (q x : Amb n) i ^ a (x, i) := by
  rw [evalAt, eval₂Hom_monomial, Finsupp.prod_fintype a _ (fun _ => pow_zero _),
    ← Finset.univ_product_univ, Finset.prod_product]
  rfl

private theorem integrable_continuous_config {V : Type*} [Fintype V] {n : ℕ}
    {μ : Measure (Config V n)} [IsFiniteMeasure μ] {f : Config V n → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_evalAt_nonnegative {V : Type*} [Fintype V] {n : ℕ}
    (hn : 0 < n) (p : MvPolynomial (V × Fin n) ℝ≥0) :
    0 ≤ ∫ q, evalAt q p ∂productUnif V n := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif V n) := by unfold productUnif; infer_instance
  let term (a : V × Fin n →₀ ℕ) (q : Config V n) :=
    (p.coeff a : ℝ) * ∏ x, ∏ i, (q x : Amb n) i ^ a (x, i)
  have heval (q : Config V n) : evalAt q p = ∑ a ∈ p.support, term a q := by
    calc
      evalAt q p = evalAt q (∑ a ∈ p.support, monomial a (p.coeff a)) :=
        congrArg (evalAt q) p.as_sum
      _ = _ := by rw [map_sum]; simp only [evalAt_monomial, term]
  have hterm (a : V × Fin n →₀ ℕ) : Integrable (term a) (productUnif V n) := by
    apply integrable_continuous_config
    unfold term
    fun_prop
  simp_rw [heval]
  rw [integral_finsetSum _ fun a _ => hterm a]
  refine Finset.sum_nonneg fun a _ => ?_
  dsimp only [term]
  rw [integral_const_mul]
  exact mul_nonneg (p.coeff a).coe_nonneg (integral_coordinate_powers_nonnegative hn a)

private theorem inner_eq_sum_coordinates {n : ℕ} (u v : Amb n) :
    inner ℝ u v = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

private noncomputable def interactionPolynomial {V : Type*} (g : SpinGraph V) (n : ℕ) :
    MvPolynomial (V × Fin n) ℝ≥0 :=
  ∑ e ∈ g.edges, C (Real.toNNReal (g.weight e)) * ∑ i : Fin n, X (e.1, i) * X (e.2, i)

private theorem evalAt_interactionPolynomial {V : Type*} [Fintype V] {n : ℕ}
    {g : SpinGraph V} (hg : g.Ferromagnetic) (q : Config V n) :
    evalAt q (interactionPolynomial g n) = g.interaction q := by
  rw [SpinGraph.interaction]
  simp only [interactionPolynomial, evalAt, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X',
    inner_eq_sum_coordinates]
  refine Finset.sum_congr rfl fun e he => ?_
  change (Real.toNNReal (g.weight e) : ℝ) * _ = _
  rw [Real.coe_toNNReal _ (hg e he).2]

private noncomputable def expPartial (t : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ)

private noncomputable def expPartialPolynomial {σ : Type*}
    (p : MvPolynomial σ ℝ≥0) (N : ℕ) : MvPolynomial σ ℝ≥0 :=
  ∑ k ∈ Finset.range N, p ^ k * C ((k.factorial : ℝ≥0)⁻¹)

private theorem evalAt_expPartial {V : Type*} {n : ℕ}
    (q : Config V n) (p : MvPolynomial (V × Fin n) ℝ≥0) (N : ℕ) :
    evalAt q (expPartialPolynomial p N) = expPartial (evalAt q p) N := by
  simp only [expPartialPolynomial, expPartial, evalAt, map_sum, map_mul, map_pow, eval₂Hom_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ * (↑((k.factorial : ℝ≥0)⁻¹) : ℝ) = _
  rw [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv]

private theorem hasSum_exponential (t : ℝ) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

private theorem abs_expPartial_le (t : ℝ) (N : ℕ) :
    |expPartial t N| ≤ Real.exp |t| := by
  have h := hasSum_exponential |t|
  calc
    |expPartial t N| ≤ ∑ k ∈ Finset.range N, |t ^ k / (k.factorial : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = expPartial |t| N := by
      simp only [expPartial, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    _ ≤ Real.exp |t| := by
      rw [← h.tsum_eq]
      exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)

private theorem tendsto_integral_expPartial {V : Type*} [Fintype V] {n : ℕ}
    (g : SpinGraph V) {f : Config V n → ℝ} (hf : Continuous f) :
    Tendsto (fun N => ∫ q, expPartial (g.interaction q) N * f q ∂productUnif V n)
      atTop (𝓝 (∫ q, Real.exp (g.interaction q) * f q ∂productUnif V n)) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif V n) := by unfold productUnif; infer_instance
  refine tendsto_integral_of_dominated_convergence
    (fun q => Real.exp |g.interaction q| * |f q|) ?_ ?_ ?_ ?_
  · intro N
    apply Continuous.aestronglyMeasurable
    unfold expPartial
    exact (continuous_finsetSum _ fun k _ =>
      (g.continuous_interaction.pow k).div_const _).mul hf
  · exact integrable_continuous_config (g.continuous_interaction.abs.rexp.mul hf.abs)
  · intro N
    refine .of_forall fun q => ?_
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_expPartial_le _ _) (abs_nonneg _)
  · exact .of_forall fun q => (hasSum_exponential _).tendsto_sum_nat.mul_const (f q)

theorem RotorMonomialNonnegative.proof : RotorMonomialNonnegative.Stmt := by
  intro n hn V _ g hg m a
  let f (q : Config V n) := ∏ j, (q (a j).1 : Amb n) (a j).2
  have hf : Continuous f := by
    unfold f
    fun_prop
  let p : MvPolynomial (V × Fin n) ℝ≥0 := ∏ j, X (a j)
  have hp (q : Config V n) : evalAt q p = f q := by
    simp only [p, f, evalAt, map_prod, eval₂Hom_X']
  have hnum : 0 ≤ ∫ q, Real.exp (g.interaction q) * f q ∂productUnif V n := by
    refine ge_of_tendsto (tendsto_integral_expPartial g hf) (.of_forall fun N => ?_)
    simpa only [map_mul, hp, evalAt_expPartial, evalAt_interactionPolynomial hg] using
      integral_evalAt_nonnegative hn (expPartialPolynomial (interactionPolynomial g n) N * p)
  refine ⟨integrable_continuous_config hf, ?_⟩
  have hρ : Measurable (fun q : Config V n => ENNReal.ofReal (Real.exp (g.interaction q))) :=
    g.continuous_interaction.rexp.measurable.ennreal_ofReal
  change 0 ≤ ∫ q, f q ∂g.law n
  rw [SpinGraph.law, normalize, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hρ (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using
    mul_nonneg ENNReal.toReal_nonneg hnum

theorem RotorCorrelationNonnegative.proof : RotorCorrelationNonnegative.Stmt := by
  intro n hn V _ g hg x y
  have h (i : Fin n) : Integrable (fun q => (q x : Amb n) i * (q y : Amb n) i) (g.law n) ∧
      0 ≤ ∫ q, (q x : Amb n) i * (q y : Amb n) i ∂g.law n := by
    simpa [Fin.prod_univ_two] using
      RotorMonomialNonnegative.proof n hn V g hg 2 ![(x, i), (y, i)]
  simp only [SpinGraph.correlation, inner_eq_sum_coordinates]
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_nonneg fun i _ => (h i).2

end SigmaModel
