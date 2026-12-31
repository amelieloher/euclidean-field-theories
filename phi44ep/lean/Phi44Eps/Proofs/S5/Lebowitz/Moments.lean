module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Lebowitz.Covariance
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The inequalities of Newman and Lebowitz, and the Gaussian bounds (Lemma 5.1, third part)

Paper `paper/phi44eps.tex`, lines 786–793 and 804. For one spin `φ(z)`, whose mean vanishes, (e.ferro.cov) is Newman's inequality. For a linear form `Y` with coefficients
`≥ 0` it gives `E[Y^{2k+2}] ≤ (2k+1) E[Y²] E[Y^{2k}]`, hence (e.ferro.moments); the sum over `k` is (e.ferro.gauss), since `E[e^X] = E[cosh X]`. The bounds of Lebowitz
are Newman's inequality for four spins and `cov(φ(x₁)φ(x₂), φ(x₃)φ(x₄)) ≥ 0`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open Lebowitz

/-- The symmetry `φ ↦ -φ` at zero field. -/
private theorem integral_flip {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, F (-φ) ∂ferroLaw g b J 0 = ∫ φ, F φ ∂ferroLaw g b J 0 := by
  have hp : MeasurePreserving (fun φ : X → ℝ => -φ) (ferroRef g b X) (ferroRef g b X) :=
    measurePreserving_pi _ _ fun x => ⟨measurable_neg, isEvenSpin_singleSpin (X := X) g b x⟩
  have h1 := hp.integral_comp (MeasurableEquiv.neg (X → ℝ)).measurableEmbedding fun φ => F φ * Real.exp (ferroExponent J 0 φ)
  have h3 (φ : X → ℝ) : ferroExponent J 0 (-φ) = ferroExponent J 0 φ := by simp [ferroExponent]
  simp only [h3] at h1
  rw [integral_ferroLaw hg, integral_ferroLaw hg, h1]

section Law

variable {X : Type*} {μ : Measure (X → ℝ)}

private theorem mean_eq_zero (hflip : ∀ F : (X → ℝ) → ℝ, ∫ φ, F (-φ) ∂μ = ∫ φ, F φ ∂μ) {F : (X → ℝ) → ℝ} (hF : ∀ φ, F (-φ) = -F φ) :
    ∫ φ, F φ ∂μ = 0 := by
  have h := hflip F
  simp only [hF, integral_neg] at h
  linarith

variable [Fintype X]

private theorem newman (hμ : HasExpMoments μ) (hC : CovarianceBound μ) (hflip : ∀ F : (X → ℝ) → ℝ, ∫ φ, F (-φ) ∂μ = ∫ φ, F φ ∂μ) :
    NewmanInequality μ := by
  intro m x z
  have h := hC 1 m (fun _ => z) x
  rw [covariance_spinProd hμ] at h
  have he : (univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, he, prod_empty, one_mul] at h
  rw [mean_eq_zero hflip (F := fun φ => φ z) fun φ => rfl, zero_mul, sub_zero] at h
  exact h

private theorem lebowitz (hμ : HasExpMoments μ) (hG : GriffithsInequalities μ) (hN : NewmanInequality μ)
    (hflip : ∀ F : (X → ℝ) → ℝ, ∫ φ, F (-φ) ∂μ = ∫ φ, F φ ∂μ) : LebowitzInequality μ := by
  intro x
  rw [TwoCurrents.signedCumulant_four μ x fun i => mean_eq_zero hflip fun φ => rfl]
  have h1 := hN 3 ![x 1, x 2, x 3] (x 0)
  have h2 := (hG 2 2 ![x 0, x 1] ![x 2, x 3]).2
  rw [covariance_spinProd hμ] at h2
  have e0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have p1 (f : Fin 3 → ℝ) : ∏ i ∈ ({1, 2} : Finset (Fin 3)), f i = f 1 * f 2 := prod_pair (by decide)
  have p2 (f : Fin 3 → ℝ) : ∏ i ∈ ({0, 2} : Finset (Fin 3)), f i = f 0 * f 2 := prod_pair (by decide)
  have p3 (f : Fin 3 → ℝ) : ∏ i ∈ ({0, 1} : Finset (Fin 3)), f i = f 0 * f 1 := prod_pair (by decide)
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, spinMoment, e0, e1, e2, p1, p2, p3, Matrix.cons_val] at h1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  simp only [Fin.prod_univ_four, pairMoment, mul_assoc] at h1 h2 ⊢
  constructor <;> linarith

/-- The step of the iteration: `E[Y^{2k+2}] ≤ (2k+1) E[Y²] E[Y^{2k}]` for a linear form with coefficients `≥ 0`. -/
private theorem moment_step (hμ : HasExpMoments μ) (hC : CovarianceBound μ) (hflip : ∀ F : (X → ℝ) → ℝ, ∫ φ, F (-φ) ∂μ = ∫ φ, F φ ∂μ)
    {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) (k : ℕ) :
    ∫ φ, (∑ x, c x * φ x) ^ (2 * (k + 1)) ∂μ ≤ (2 * k + 1 : ℕ) * (∫ φ, (∑ x, c x * φ x) ^ 2 ∂μ) * ∫ φ, (∑ x, c x * φ x) ^ (2 * k) ∂μ := by
  have h := covarianceBound_linear hμ hC (m := 1) (n := 2 * k + 1) (c := fun _ => c) (d := fun _ => c) (fun _ => hc) fun _ => hc
  have h0 : ∫ φ : X → ℝ, ∑ x, c x * φ x ∂μ = 0 := mean_eq_zero hflip fun φ => by simp
  simp only [prod_const, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ _), pow_one, Nat.sub_self, pow_zero, one_mul, h0, zero_mul,
    sub_zero, sum_const, nsmul_eq_mul, Nat.cast_one, Nat.add_sub_cancel, ← pow_succ', ← pow_two] at h
  rw [mul_assoc]
  exact h

private theorem moment_bound (hμ : HasExpMoments μ) (hC : CovarianceBound μ) (hflip : ∀ F : (X → ℝ) → ℝ, ∫ φ, F (-φ) ∂μ = ∫ φ, F φ ∂μ)
    {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) (k : ℕ) :
    ∫ φ, (∑ x, c x * φ x) ^ (2 * k) ∂μ ≤ (2 * k - 1).doubleFactorial * (∫ φ, (∑ x, c x * φ x) ^ 2 ∂μ) ^ k := by
  have hQ : 0 ≤ ∫ φ, (∑ x, c x * φ x) ^ 2 ∂μ := integral_nonneg fun φ => sq_nonneg _
  induction k with
  | zero =>
    have := hμ.1
    simp
  | succ k ih =>
    refine (moment_step hμ hC hflip hc k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans (le_of_eq ?_))
    have hf : (2 * (k + 1) - 1).doubleFactorial = (2 * k + 1) * (2 * k - 1).doubleFactorial := by
      cases k with
      | zero => rfl
      | succ j => exact Nat.doubleFactorial_add_two (2 * j + 1)
    rw [hf, Nat.cast_mul, pow_succ]
    ring

/-- The absolute values of the coefficients give larger moments. -/
private theorem moment_abs (hμ : HasExpMoments μ) (hG : GriffithsInequalities μ) (c : X → ℝ) (n : ℕ) :
    ∫ φ, (∑ x, c x * φ x) ^ n ∂μ ≤ ∫ φ, (∑ x, |c x| * φ x) ^ n ∂μ := by
  have h (c : X → ℝ) := integral_prod_linear hμ fun _ : Fin n => c
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [h, h]
  refine sum_le_sum fun α _ => mul_le_mul_of_nonneg_right ?_ (hG n 0 α Fin.elim0).1
  rw [← abs_prod]
  exact le_abs_self _

private theorem expBounded_pow_linear (c : X → ℝ) (n : ℕ) : ExpBounded fun φ : X → ℝ => (∑ x, c x * φ x) ^ n := by
  have h1 : ExpBounded fun φ : X → ℝ => ∑ x, c x * φ x := by
    have h : (fun φ : X → ℝ => ∑ x, c x * φ x) = ferroExponent 0 c := by
      funext φ
      simp [ferroExponent]
    exact h ▸ expBounded_ferroExponent 0 c
  induction n with
  | zero => simpa using expBounded_const (X := X) 1
  | succ n ih =>
    simp only [pow_succ]
    exact expBounded_mul ih h1

private theorem gaussian_term (Q : ℝ) (k : ℕ) : (2 * k - 1).doubleFactorial * Q ^ k / (2 * k).factorial = (Q / 2) ^ k / k.factorial := by
  have h : (2 * k).factorial = (2 * k - 1).doubleFactorial * (2 ^ k * k.factorial) := by
    cases k with
    | zero => rfl
    | succ j =>
      rw [← Nat.doubleFactorial_two_mul, mul_comm (Nat.doubleFactorial _)]
      exact Nat.factorial_eq_mul_doubleFactorial (2 * j + 1)
  have h1 : ((2 * k - 1).doubleFactorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have h2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [h, div_pow]
  push_cast
  field_simp

private theorem gaussian (hμ : HasExpMoments μ) (hG : GriffithsInequalities μ) (hC : CovarianceBound μ)
    (hflip : ∀ F : (X → ℝ) → ℝ, ∫ φ, F (-φ) ∂μ = ∫ φ, F φ ∂μ) : GaussianMomentBounds μ := by
  classical
  intro s f
  set c : X → ℝ := fun x => if x ∈ s then f x else 0 with hc
  have hlin (φ : X → ℝ) : linearSum s f φ = ∑ x, c x * φ x := by simp [linearSum, hc, ite_mul, sum_ite_mem]
  have hQ : absQuadratic μ s f = ∫ φ, (∑ x, |c x| * φ x) ^ 2 ∂μ := by
    have hpair (x y : X) : Integrable (fun φ : X → ℝ => φ x * φ y) μ := by
      simpa using integrable_prod_mul_prod hμ {()} {()} (fun _ => x) fun _ => y
    have h1 (φ : X → ℝ) : (∑ x, |c x| * φ x) ^ 2 = ∑ x, ∑ y, |c x| * |c y| * (φ x * φ y) := by
      rw [pow_two, sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    simp only [h1]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hpair x y).const_mul _]
    simp only [integral_finsetSum _ fun y _ => (hpair _ y).const_mul _, integral_const_mul]
    have h2 (x : X) : |c x| = if x ∈ s then |f x| else 0 := by simp only [hc]; split_ifs <;> simp
    simp only [h2, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_mem, univ_inter, absQuadratic, pairMoment, sum_ite_irrel, sum_const_zero]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hmom (k : ℕ) : ∫ φ, linearSum s f φ ^ (2 * k) ∂μ ≤ (2 * k - 1).doubleFactorial * absQuadratic μ s f ^ k := by
    simp only [hlin, hQ]
    exact (moment_abs hμ hG c _).trans (moment_bound hμ hC hflip (fun x => abs_nonneg _) k)
  refine ⟨fun k _ => hmom k, ?_⟩
  set Q := absQuadratic μ s f
  have hexp : ∫ φ, Real.exp (linearSum s f φ) ∂μ = ∫ φ, Real.cosh (linearSum s f φ) ∂μ := by
    have hb (c : X → ℝ) : Integrable (fun φ : X → ℝ => Real.exp (∑ x, c x * φ x)) μ := by
      refine ((hμ.2 univ (∑ x, |c x|))).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun φ => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, mul_sum]
      refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun x => |c x|) (fun y _ => abs_nonneg _) (mem_univ x)) (abs_nonneg _)
    have h1 := hflip fun φ => Real.exp (linearSum s f φ)
    have h2 (φ : X → ℝ) : linearSum s f (-φ) = ∑ x, (-c x) * φ x := by simp [hlin]
    have h3 (φ : X → ℝ) : Real.cosh (linearSum s f φ) = (Real.exp (∑ x, c x * φ x) + Real.exp (∑ x, (-c x) * φ x)) / 2 := by
      rw [Real.cosh_eq, hlin]
      simp only [neg_mul, sum_neg_distrib]
    simp only [h3, integral_div]
    rw [integral_add (hb c) (hb fun x => -c x)]
    simp only [h2] at h1
    rw [h1]
    simp only [hlin]
    ring
  have hle (k : ℕ) : ∫ φ, linearSum s f φ ^ (2 * k) / (2 * k).factorial ∂μ ≤ (Q / 2) ^ k / k.factorial := by
    rw [integral_div, ← gaussian_term]
    exact div_le_div_of_nonneg_right (hmom k) (by positivity)
  have hnn (k : ℕ) (φ : X → ℝ) : 0 ≤ linearSum s f φ ^ (2 * k) / (2 * k).factorial := div_nonneg ((even_two_mul k).pow_nonneg _) (by positivity)
  have hs : HasSum (fun k : ℕ => (Q / 2) ^ k / k.factorial) (Real.exp (Q / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (Q / 2)
  have hint (k : ℕ) : Integrable (fun φ : X → ℝ => linearSum s f φ ^ (2 * k) / (2 * k).factorial) μ := by
    simp only [hlin]
    exact (integrable_of_expBounded hμ (by fun_prop) (expBounded_pow_linear c (2 * k))).div_const _
  have hsum := hasSum_integral_of_summable_integral_norm hint (by
    simp only [Real.norm_of_nonneg (hnn _ _)]
    exact Summable.of_nonneg_of_le (fun k => integral_nonneg (hnn k)) hle hs.summable)
  simp only [(Real.hasSum_cosh _).tsum_eq] at hsum
  rw [hexp]
  exact hasSum_le hle hsum hs

end Law

/-- **Lemma 5.1**, part 3: (e.ferro.newman), (e.ferro.moments), (e.ferro.gauss) and (e.ferro.leb). -/
theorem correlationInequalitiesMoments : Phi44Eps.CorrelationInequalities.partMoments.Stmt := fun X _ g b J hgb hJ => by
  obtain ⟨hμ, hG⟩ := (correlationInequalitiesGriffiths X g).1 b J hgb hJ
  have hC := (correlationInequalitiesCovariance X g b J hgb hJ).2
  have hflip := integral_flip hgb.1 b J
  have hN := newman hμ hC hflip
  exact ⟨hμ, hN, gaussian hμ hG hC hflip, lebowitz hμ hG hN hflip⟩

end Phi44Eps.Proofs
