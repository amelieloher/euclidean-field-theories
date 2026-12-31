module

public import Phi44Eps.Proofs.S8.Replica.Words
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Ginibre.Replica
import Phi44Eps.Proofs.S1314.MassDerivative.Pair
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The inequality for one site in a finite ferromagnet

Paper `paper/phi44eps.tex`, lines 4905–4937 (e.magn.onesite, e.magn.site). For two copies of a finite ferromagnet with `J(o,o) > 0` and every word `w`, the mean of
`φ₊(o) φ₋(o) w (φ₊(o)² + φ₋(o)² - (1 + 1/200) J(o,o)/g)` is nonnegative (`integral_word_site_nonneg`).

The exponent without its diagonal part is a polynomial with nonnegative coefficients in `φ ± φ̃`. The exponential of this polynomial is expanded for all sites at once. The integral of every monomial is a product over the sites
(`monomial_nonneg`), and at the site `o` both powers are positive. Sum and integral are interchanged by dominated convergence: the sum of the absolute values has the exponent `|P|`, which is at most quadratic.
-/

public section

open MeasureTheory MvPolynomial
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.MassDerivative

open Ginibre ReplicaWords

variable {X : Type*} [Fintype X]

/-! ### Functions of two copies with a quadratic exponent -/

/-- `∑ (1 + φ²) + ∑ (1 + φ̃²)`. -/
private noncomputable def pairWeight (ψ : (X → ℝ) × (X → ℝ)) : ℝ := quadWeight ψ.1 + quadWeight ψ.2

private theorem pairWeight_nonneg (ψ : (X → ℝ) × (X → ℝ)) : 0 ≤ pairWeight ψ := add_nonneg (quadWeight_nonneg _) (quadWeight_nonneg _)

/-- A continuous function with at most the growth `C exp(K ∑ (1 + φ² + 1 + φ̃²))`. -/
private def QuadBounded (f : (X → ℝ) × (X → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ, |f ψ| ≤ C * Real.exp (K * pairWeight ψ)

private theorem QuadBounded.integrable {f : (X → ℝ) × (X → ℝ) → ℝ} (hf : QuadBounded f) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) :
    Integrable f ((ferroRef g b X).prod (ferroRef g b X)) := by
  obtain ⟨hc, C, K, -, -, h⟩ := hf
  have hs : SFinite (ferroRef g b X) := by unfold ferroRef; infer_instance
  refine (((integrable_exp_quadWeight hg b K).mul_prod (integrable_exp_quadWeight hg b K)).const_mul C).mono' hc.aestronglyMeasurable (.of_forall fun ψ => ?_)
  refine (h ψ).trans_eq ?_
  rw [pairWeight, mul_add, Real.exp_add]

private theorem QuadBounded.mul {f f' : (X → ℝ) × (X → ℝ) → ℝ} (h : QuadBounded f) (h' : QuadBounded f') : QuadBounded fun ψ => f ψ * f' ψ := by
  obtain ⟨hc, C, K, hC, hK, h⟩ := h
  obtain ⟨hc', C', K', hC', hK', h'⟩ := h'
  refine ⟨hc.mul hc', C * C', K + K', mul_nonneg hC hC', add_nonneg hK hK', fun ψ => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h ψ) (h' ψ) (abs_nonneg _) (by positivity)

private theorem QuadBounded.add {f f' : (X → ℝ) × (X → ℝ) → ℝ} (h : QuadBounded f) (h' : QuadBounded f') : QuadBounded fun ψ => f ψ + f' ψ := by
  obtain ⟨hc, C, K, hC, hK, h⟩ := h
  obtain ⟨hc', C', K', hC', hK', h'⟩ := h'
  refine ⟨hc.add hc', C + C', K + K', add_nonneg hC hC', add_nonneg hK hK', fun ψ => (abs_add_le _ _).trans ?_⟩
  have hW := pairWeight_nonneg ψ
  have e1 : Real.exp (K * pairWeight ψ) ≤ Real.exp ((K + K') * pairWeight ψ) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hK']) hW)
  have e2 : Real.exp (K' * pairWeight ψ) ≤ Real.exp ((K + K') * pairWeight ψ) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hK]) hW)
  rw [add_mul]
  exact add_le_add ((h ψ).trans (mul_le_mul_of_nonneg_left e1 hC)) ((h' ψ).trans (mul_le_mul_of_nonneg_left e2 hC'))

private theorem quadBounded_const (c : ℝ) : QuadBounded fun _ : (X → ℝ) × (X → ℝ) => c :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, le_rfl, fun ψ => by simp⟩

/-- The exponential of a function that is at most quadratic. -/
private theorem quadBounded_exp {q : (X → ℝ) × (X → ℝ) → ℝ} (hq : Continuous q) {K : ℝ} (hK : 0 ≤ K) (h : ∀ ψ, |q ψ| ≤ K * pairWeight ψ) :
    QuadBounded fun ψ => Real.exp (q ψ) :=
  ⟨by fun_prop, 1, K, zero_le_one, hK, fun ψ => by
    rw [Real.abs_exp, one_mul]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (h ψ))⟩

private theorem quadBounded_fst (x : X) : QuadBounded fun ψ : (X → ℝ) × (X → ℝ) => ψ.1 x := by
  refine ⟨by fun_prop, 1, 1, zero_le_one, zero_le_one, fun ψ => ?_⟩
  have h1 := abs_apply_le_quadWeight ψ.1 x
  have h2 := quadWeight_nonneg ψ.2
  have h3 := Real.add_one_le_exp (pairWeight ψ)
  rw [one_mul, one_mul]
  exact (h1.trans (le_add_of_nonneg_right h2)).trans ((le_add_of_nonneg_right zero_le_one).trans h3)

private theorem quadBounded_snd (x : X) : QuadBounded fun ψ : (X → ℝ) × (X → ℝ) => ψ.2 x := by
  refine ⟨by fun_prop, 1, 1, zero_le_one, zero_le_one, fun ψ => ?_⟩
  have h1 := abs_apply_le_quadWeight ψ.2 x
  have h2 := quadWeight_nonneg ψ.1
  have h3 := Real.add_one_le_exp (pairWeight ψ)
  rw [one_mul, one_mul]
  exact (h1.trans (le_add_of_nonneg_left h2)).trans ((le_add_of_nonneg_right zero_le_one).trans h3)

private theorem quadBounded_coords (i : X ⊕ X) : QuadBounded fun ψ : (X → ℝ) × (X → ℝ) => replicaCoords ψ i := by
  rcases i with x | x
  · exact (quadBounded_fst x).add (quadBounded_snd x)
  · have h := (quadBounded_fst x).add ((quadBounded_const (-1)).mul (quadBounded_snd x))
    simpa only [replicaCoords, Sum.elim_inr, neg_one_mul, ← sub_eq_add_neg] using h

private theorem quadBounded_eval (p : MvPolynomial (X ⊕ X) ℝ≥0) : QuadBounded fun ψ : (X → ℝ) × (X → ℝ) => evalPos (replicaCoords ψ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [evalPos_C] using quadBounded_const (a : ℝ)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, evalPos_X] using hp.mul (quadBounded_coords i)

/-! ### The exponent -/

private theorem diagPart_le (J : Matrix X X ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : X → ℝ, |diagPart J φ| ≤ K * quadWeight φ := by
  refine ⟨∑ x, |J x x| / 2, Finset.sum_nonneg fun x _ => by positivity, fun φ => ?_⟩
  rw [diagPart, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have h : 1 + φ x ^ 2 ≤ quadWeight φ := Finset.single_le_sum (f := fun x => 1 + φ x ^ 2) (fun y _ => by positivity) (Finset.mem_univ x)
  rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg (φ x))]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)

private theorem diag_le (J : Matrix X X ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : (X → ℝ) × (X → ℝ), |diagPart J ψ.1 + diagPart J ψ.2| ≤ K * pairWeight ψ := by
  obtain ⟨K, hK, h⟩ := diagPart_le J
  refine ⟨K, hK, fun ψ => (abs_add_le _ _).trans ?_⟩
  rw [pairWeight, mul_add]
  exact add_le_add (h _) (h _)

/-- The part of the exponent that is not diagonal is at most quadratic. -/
private theorem twoPoly_le {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : (X → ℝ) × (X → ℝ), |evalPos (replicaCoords ψ) (twoPoly J 0)| ≤ K * pairWeight ψ := by
  obtain ⟨K, hK, h⟩ := diag_le J
  refine ⟨((∑ x, ∑ y, |J x y|) + ∑ x : X, |(0 : X → ℝ) x|) + K, by positivity, fun ψ => ?_⟩
  have e := ferroExponent_add (h := (0 : X → ℝ)) hJ (fun _ => le_rfl) ψ
  have h1 := abs_ferroExponent_le J 0 ψ.1
  have h2 := abs_ferroExponent_le J 0 ψ.2
  have h3 := h ψ
  rw [pairWeight] at h3 ⊢
  rw [abs_le] at h1 h2 h3 ⊢
  constructor
  · linarith only [e, h1.1, h2.1, h3.2]
  · linarith only [e, h1.2, h2.2, h3.1]

/-! ### Monomials -/

/-- The factor `x² + y² - (1 + 1/200) q`. -/
@[expose] noncomputable def siteFactor (q : ℝ) (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2 - 201 / 200 * q

private theorem monomial_nonneg {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) (J : Matrix X X ℝ) {o : X} (ho : 0 < J o o) (n : X ⊕ X →₀ ℕ) :
    0 ≤ ∫ ψ : (X → ℝ) × (X → ℝ), replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * (∏ i, replicaCoords ψ i ^ n i) *
      (siteFactor (J o o / g.toReal) (ψ.1 o, ψ.2 o) * Real.exp (diagPart J ψ.1 + diagPart J ψ.2)) ∂(ferroRef g b X).prod (ferroRef g b X) := by
  classical
  let e : X → ℕ := fun x => if x = o then 1 else 0
  let k : X → ℝ × ℝ → ℝ := fun x z => (z.1 + z.2) ^ (n (.inl x) + e x) * (z.1 - z.2) ^ (n (.inr x) + e x) *
    ((if x = o then siteFactor (J o o / g.toReal) z else 1) * Real.exp (J x x / 2 * (z.1 ^ 2 + z.2 ^ 2)))
  have hm := measurePreserving_arrowProdEquivProdArrow ℝ ℝ X (fun _ => singleSpin g b) fun _ => singleSpin g b
  have h1 (ζ : X → ℝ × ℝ) : (replicaCoords (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ) (.inl o) * replicaCoords (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ) (.inr o) *
      (∏ i, replicaCoords (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ) i ^ n i) *
      (siteFactor (J o o / g.toReal) ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).1 o, (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).2 o) *
        Real.exp (diagPart J (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).1 + diagPart J (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).2))) = ∏ x, k x (ζ x) := by
    have c1 (x : X) : replicaCoords (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ) (.inl x) = (ζ x).1 + (ζ x).2 := rfl
    have c2 (x : X) : replicaCoords (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ) (.inr x) = (ζ x).1 - (ζ x).2 := rfl
    have c3 : diagPart J (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).1 + diagPart J (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).2 =
        ∑ x, J x x / 2 * ((ζ x).1 ^ 2 + (ζ x).2 ^ 2) := by
      simp only [diagPart, mul_add, Finset.sum_add_distrib]
      rfl
    have c4 : siteFactor (J o o / g.toReal) ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).1 o, (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X ζ).2 o) =
        siteFactor (J o o / g.toReal) (ζ o) := rfl
    rw [Fintype.prod_sum_type, c3, c4, Real.exp_sum]
    simp only [c1, c2, k, e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [ferroRef, ← hm.integral_comp']
  simp only [h1]
  rw [integral_fintype_prod_eq_prod]
  refine Finset.prod_nonneg fun x _ => ?_
  by_cases hx : x = o
  · subst hx
    simp only [k, e, ite_true]
    exact pair_site_nonneg hg ht b ho _ _
  · simp only [k, e, hx, ite_false, one_mul, add_zero]
    exact pair_nonneg g b _ _ _

/-- The weight without the exponential of the part that is not diagonal. -/
private noncomputable def siteWeight (g : ℝ≥0∞) (J : Matrix X X ℝ) (o : X) (ψ : (X → ℝ) × (X → ℝ)) : ℝ :=
  siteFactor (J o o / g.toReal) (ψ.1 o, ψ.2 o) * Real.exp (diagPart J ψ.1 + diagPart J ψ.2)

private theorem quadBounded_siteWeight (g : ℝ≥0∞) (J : Matrix X X ℝ) (o : X) : QuadBounded (siteWeight g J o) := by
  obtain ⟨K, hK, h⟩ := diag_le J
  have h1 := ((quadBounded_fst o).mul (quadBounded_fst o)).add (((quadBounded_snd o).mul (quadBounded_snd o)).add (quadBounded_const (-(201 / 200 * (J o o / g.toReal)))))
  have h2 := h1.mul (quadBounded_exp (by unfold diagPart; fun_prop) hK h)
  have e : siteWeight g J o = fun ψ => (ψ.1 o * ψ.1 o + (ψ.2 o * ψ.2 o + -(201 / 200 * (J o o / g.toReal)))) * Real.exp (diagPart J ψ.1 + diagPart J ψ.2) :=
    funext fun ψ => by rw [siteWeight, siteFactor]; ring
  rw [e]
  exact h2

/-- The same for polynomials with nonnegative coefficients. -/
private theorem poly_nonneg {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) (J : Matrix X X ℝ) {o : X} (ho : 0 < J o o) (p : MvPolynomial (X ⊕ X) ℝ≥0) :
    0 ≤ ∫ ψ : (X → ℝ) × (X → ℝ), replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * evalPos (replicaCoords ψ) p * siteWeight g J o ψ ∂(ferroRef g b X).prod (ferroRef g b X) := by
  have hm (n : X ⊕ X →₀ ℕ) : QuadBounded fun ψ : (X → ℝ) × (X → ℝ) => replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * (∏ i, replicaCoords ψ i ^ n i) * siteWeight g J o ψ := by
    refine (((quadBounded_coords _).mul (quadBounded_coords _)).mul ?_).mul (quadBounded_siteWeight g J o)
    have h := quadBounded_eval (monomial n (1 : ℝ≥0))
    simpa only [evalPos, coe_eval₂Hom, eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] using h
  have e (ψ : (X → ℝ) × (X → ℝ)) : replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * evalPos (replicaCoords ψ) p * siteWeight g J o ψ =
      ∑ n ∈ p.support, (p.coeff n : ℝ) * (replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * (∏ i, replicaCoords ψ i ^ n i) * siteWeight g J o ψ) := by
    simp only [evalPos, coe_eval₂Hom, eval₂_eq', NNReal.coe_toRealHom, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun n _ => ((hm n).integrable hg b).const_mul _]
  refine Finset.sum_nonneg fun n _ => ?_
  rw [integral_const_mul]
  exact mul_nonneg NNReal.zero_le_coe (monomial_nonneg hg ht b J ho n)

/-- The exponential of the part that is not diagonal is expanded. -/
private theorem poly_exp_nonneg {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {o : X} (ho : 0 < J o o) (p : MvPolynomial (X ⊕ X) ℝ≥0) :
    0 ≤ ∫ ψ : (X → ℝ) × (X → ℝ), replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * evalPos (replicaCoords ψ) p * siteWeight g J o ψ *
      Real.exp (evalPos (replicaCoords ψ) (twoPoly J 0)) ∂(ferroRef g b X).prod (ferroRef g b X) := by
  obtain ⟨K, hK, hP⟩ := twoPoly_le hJ
  have hB := (((quadBounded_coords (X := X) (.inl o)).mul (quadBounded_coords (.inr o))).mul (quadBounded_eval p)).mul (quadBounded_siteWeight g J o)
  have hq := quadBounded_eval (X := X) (twoPoly J 0)
  have hs (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  set B : (X → ℝ) × (X → ℝ) → ℝ := fun ψ => replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * evalPos (replicaCoords ψ) p * siteWeight g J o ψ with hBdef
  set P : (X → ℝ) × (X → ℝ) → ℝ := fun ψ => evalPos (replicaCoords ψ) (twoPoly J 0) with hPdef
  have habs : QuadBounded fun ψ => Real.exp |P ψ| := quadBounded_exp hq.1.abs hK fun ψ => (abs_abs _).le.trans (hP ψ)
  have h := hasSum_integral_of_dominated_convergence (μ := (ferroRef g b X).prod (ferroRef g b X)) (F := fun (n : ℕ) ψ => B ψ * (P ψ ^ n / n.factorial))
    (f := fun ψ => B ψ * Real.exp (P ψ)) (fun n ψ => |B ψ| * (|P ψ| ^ n / n.factorial))
    (fun n => (hB.1.mul ((hq.1.pow n).div_const _)).aestronglyMeasurable)
    (fun n => .of_forall fun ψ => by rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast])
    (.of_forall fun ψ => ((hs _).mul_left _).summable)
    (((hB.mul habs).integrable hg b).abs.congr (.of_forall fun ψ => by
      simp only [((hs |P ψ|).mul_left |B ψ|).tsum_eq, abs_mul, Real.abs_exp]))
    (.of_forall fun ψ => (hs _).mul_left _)
  refine h.nonneg fun n => ?_
  have h1 := poly_nonneg hg ht b J ho (p * twoPoly J 0 ^ n)
  have e (ψ : (X → ℝ) × (X → ℝ)) : B ψ * (P ψ ^ n / n.factorial) = (replicaCoords ψ (.inl o) * replicaCoords ψ (.inr o) * evalPos (replicaCoords ψ) (p * twoPoly J 0 ^ n) *
      siteWeight g J o ψ) * (n.factorial : ℝ)⁻¹ := by
    simp only [hBdef, hPdef, map_mul, map_pow]
    ring
  simp only [e]
  rw [integral_mul_const]
  exact mul_nonneg h1 (by positivity)

/-! ### Two copies of the law -/

/-- The law of two copies has a density with respect to the product of the reference measures, up to a factor (as in `S8/Replica/Positivity.lean`). -/
private theorem exists_prod_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) : ∃ c : ℝ≥0∞,
    (ferroLaw g b J 0).prod (ferroLaw g b J 0) = c • ((ferroRef g b X).prod (ferroRef g b X)).withDensity fun ψ =>
      ENNReal.ofReal (Real.exp (ferroExponent J 0 ψ.1) * Real.exp (ferroExponent J 0 ψ.2)) := by
  have h0 := (ferroPartition_pos hg b J 0).ne'
  have hs : SFinite (ferroRef g b X) := by unfold ferroRef; infer_instance
  refine ⟨(ferroPartition g b J 0)⁻¹ * (ferroPartition g b J 0)⁻¹, ?_⟩
  have hs' : SFinite (ferroMeasure g b J 0) := by unfold ferroMeasure; infer_instance
  rw [ferroLaw, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ferroMeasure_eq, prod_withDensity (by fun_prop) (by fun_prop)]
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem prod_map_div {T : Type*} (r : T → ℝ) (c : ℝ) (w : List T) : (w.map fun u => r u / c).prod = (w.map r).prod / c ^ w.length := by
  induction w with
  | nil => simp
  | cons u w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
    ring

/-- **The inequality for one site** in a finite ferromagnet (e.magn.site, summed over the expansion e.magn.onesite). -/
theorem integral_word_site_nonneg {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {o : X} (ho : 0 < J o o) (w : List (Bool × X)) :
    0 ≤ ∫ ψ, word ((true, o) :: (false, o) :: w) ψ * siteFactor (J o o / g.toReal) (ψ.1 o, ψ.2 o) ∂(ferroLaw g b J 0).prod (ferroLaw g b J 0) := by
  obtain ⟨c, hc⟩ := exists_prod_ferroLaw hg b J
  rw [hc, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine smul_nonneg ENNReal.toReal_nonneg ?_
  let ix : Bool × X → X ⊕ X := fun u => if u.1 then .inl u.2 else .inr u.2
  have hletter (u : Bool × X) (ψ : (X → ℝ) × (X → ℝ)) : letter u ψ = replicaCoords ψ (ix u) / √2 := by
    rcases u with ⟨τ, x⟩
    cases τ <;> simp [letter, ix, replicaCoords, sgn, sub_eq_add_neg]
  let p : MvPolynomial (X ⊕ X) ℝ≥0 := (w.map fun u => MvPolynomial.X (ix u)).prod
  have hword (ψ : (X → ℝ) × (X → ℝ)) : word w ψ = evalPos (replicaCoords ψ) p / √2 ^ w.length := by
    simp only [word, hletter, p, map_list_prod, List.map_map, Function.comp_def, evalPos_X, prod_map_div]
  have h := mul_nonneg (poly_exp_nonneg hg ht b hJ ho p) (by positivity : 0 ≤ (√2 * √2 * √2 ^ w.length)⁻¹)
  rw [← integral_mul_const] at h
  refine h.trans_eq (integral_congr_ae (.of_forall fun ψ => ?_))
  have e1 : letter (true, o) ψ = replicaCoords ψ (.inl o) / √2 := hletter (true, o) ψ
  have e2 : letter (false, o) ψ = replicaCoords ψ (.inr o) / √2 := hletter (false, o) ψ
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← Real.exp_add, ferroExponent_add (h := (0 : X → ℝ)) hJ (fun _ => le_rfl), Real.exp_add, word_cons, word_cons, hword, e1, e2,
    siteWeight]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Phi44Eps.Proofs.MassDerivative
