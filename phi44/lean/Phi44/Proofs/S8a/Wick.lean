module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S8a.Wick.Conditional
import Phi44.Proofs.S8a.Wick.Coefficients
import Phi44.Proofs.S8a.Expand.Jets
import Mathlib.Tactic.Ring

/-!
# Lemma 8.7, the Gaussian terms of a step

Paper lines 1897–1930. The conditional covariance is a Wick polynomial of
degree at most six. Averaging its translates gives the three homogeneous
terms whose jets determine the claimed coefficients.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

open StepWick

private theorem coarse_quartic_hessian {b m N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}
    (hC : (refCov b m N ν t).PosDef) (xs : Fin 2 → TorusSite N) :
    Integrable (fun z => derivEntry 2 (quarticPart b m N ν t g) z xs) (refLaw b m N ν t) ∧
    (∫ z, derivEntry 2 (quarticPart b m N ν t g) z xs ∂refLaw b m N ν t) = 0 := by
  let J := condMean b 0 m N ν t
  let C := refCov b m N ν t
  let μ := centered C
  let H := fun x z => hermite (pairing C (J x) (J x)) 2 (row (J x) z)
  have he (z : TorusField N) : derivEntry 2 (quarticPart b m N ν t g) z xs =
      (3 * ν ^ 2 * g) * ∑ x, (J x (xs 0) * J x (xs 1)) * H x z := by
    rw [Expand.quartic_entry_two]
    simp only [H, hermite_two, StepWick.row_apply, pairing_entry, levelZeroCov, Matrix.mulVec, J, C]
  have hi (x) : Integrable (H x) μ :=
    memLp_one_iff_integrable.mp (hermite_memLp
      (fun p hp => IsGaussian.memLp_dual μ (row (J x)) p hp) _ 2 1 (by simp))
  have hz (x) : (∫ z, H x z ∂μ) = 0 := by
    have hzero (a x : ℝ) : hermite a 0 x = 1 := rfl
    have hneq : (2 : ℕ) ≠ 0 := by decide
    simpa only [H, hzero, mul_one, hneq, ite_false] using hermite_inner C hC (J x) (J x) 2 0
  have hii (x) : Integrable (fun z => (J x (xs 0) * J x (xs 1)) * H x z) μ := (hi x).const_mul _
  change Integrable _ μ ∧ (∫ z, derivEntry 2 (quarticPart b m N ν t g) z xs ∂μ) = _
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun x _ => hii x).const_mul _, ?_⟩
  simp only [integral_const_mul, integral_finsetSum _ (fun x _ => hii x), hz, mul_zero, sum_const_zero]

/-- Lemma 8.7 from the fixed Gaussian reference and cumulant hypotheses. -/
public theorem gaussianStepTerms_of (h1 : Phi44.GaussianReference.Stmt) (h2 : Phi44.ReferenceChain.Stmt)
    (h3 : Phi44.ReferenceChain.compose.Stmt) (h4 : Phi44.GibbsLaw.quadratic.Stmt)
    (_h5 : Phi44.GaussianCumulants.Stmt) (_h6 : Phi44.JointCumulant.multilinear.Stmt)
    (h7 : Phi44.ReferenceTotals.partRef.Stmt) : Phi44.GaussianStepTerms.Stmt := by
  intro b _ hb ho N _ hN m ν hν t ht hsize r g μ V Q t' ref' J var₀ cov₀
  let U := fineProfile b m N ν t
  let B := U * refGamma b m N ν t * Uᵀ
  let A := levelZeroCov b (m + 1) N ν t'
  let a := ν ^ 2 * g / 4
  let c := quadraticScale b m
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht₀ : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  have ht' : t' ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos (by positivity) ht.1, by
    change (b : ℝ) ^ 2 * t ≤ 1
    exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans_eq (mul_inv_cancel₀ (by positivity))⟩
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hsize' : 1 ≤ t' * (N : ℝ) ^ 2 := by
    convert hsize using 1
    push_cast
    dsimp only [t']
    ring
  obtain ⟨_, _, _, _, hG⟩ := h1
  obtain ⟨hC, _, _, _, _, _, _, _, _, hM, _⟩ := (hG b hb ho).1 (b * N) (hN.mul_left _) m ν hν t ht₀
  obtain ⟨hC', _, _, _, _, _, _, _, hrow, hM', _⟩ := (hG b hb ho).1 N hN (m + 1) ν hν t' ht'
  obtain ⟨_, _, _, _, hT⟩ := h7
  obtain ⟨_, _, _, _, _, _, hP, _⟩ := hT b hb ho N hN (m + 1) ν hν t' ht' hsize'
  have ⟨hMom, hQ, hV, hvar', hcov'⟩ := conditional_vertices h2 h3 h4 ho hνpos ht.1 hC hM hM' r g
  have hvar (z : TorusField N) : var₀ z = a ^ 2 * vertexDrop 4 4 J A B 0 z := hvar' z
  have hcov (z : TorusField N) : cov₀ z = (c * a) * vertexDrop 2 4 J A B 0 z := hcov' z
  have hsplit := covariance_split (N := N) (m := m) h2 h3 ho hνpos ht.1
  change _ = A + B at hsplit
  have hD (j : ℕ) : powerDrop (B + A) (0 + A) j = stepDecrease b m N ν t j := by
    rw [add_comm B A, ← hsplit, zero_add]
    ext x y
    rfl
  have hvarAvg (k : ℕ) (xs : Fin k → TorusSite N) :
      Integrable (fun z => derivEntry k var₀ z xs) ref' ∧
      (∫ z, derivEntry k var₀ z xs ∂ref') =
        a ^ 2 * derivEntry k (vertexDrop 4 4 J 0 (B + A) (0 + A)) 0 xs := by
    rw [funext hvar]
    exact vertexDrop_average_jet _ hC' J B 0 _ 4 (Or.inr rfl) k xs
  have hcovAvg (xs : Fin 2 → TorusSite N) :
      Integrable (fun z => derivEntry 2 cov₀ z xs) ref' ∧
      (∫ z, derivEntry 2 cov₀ z xs ∂ref') =
        (c * a) * (12 * derivEntry 2 (powerSum J (stepDecrease b m N ν t 2) 0 2) 0 xs) := by
    rw [funext hcov]
    obtain ⟨hi, ha⟩ := vertexDrop_average_jet _ hC' J B 0 (c * a) 2 (Or.inl rfl) 2 xs
    change _ = (c * a) * derivEntry 2 (vertexDrop 2 4 J 0 (B + A) (0 + A)) 0 xs at ha
    rw [vertexDrop24_jet_two, hD] at ha
    exact ⟨hi, ha⟩
  let P := MvPolynomial.C (a ^ 2) * vertexDropPoly 4 4 J A B 0
  let R := MvPolynomial.C (c * a) * vertexDropPoly 2 4 J A B 0
  have hPval (z : TorusField N) : MvPolynomial.eval z P = var₀ z := by
    simp only [P, map_mul, MvPolynomial.eval_C, eval_vertexDropPoly, hvar]
  have hRval (z : TorusField N) : MvPolynomial.eval z R = cov₀ z := by
    simp only [R, map_mul, MvPolynomial.eval_C, eval_vertexDropPoly, hcov]
  obtain ⟨hCovTotal, hBeta⟩ := step_totals (m := m) hb ho hN hν ht₀ ht' g hrow hP
  refine ⟨⟨hC, hC', fun z => ⟨posterior_density h4 hC z, (hMom z).1, (hMom z).2⟩,
      by simpa only [hRval] using polynomial_smooth R,
      fun x y => ⟨(coarse_quartic_hessian hC' ![x, y]).1,
        (hvarAvg 2 ![x, y]).1, (hcovAvg ![x, y]).1⟩,
      fun xs => (hvarAvg 4 xs).1, fun xs => (hvarAvg 6 xs).1⟩,
    ?_, hV, fun x y => (coarse_quartic_hessian hC' ![x, y]).2,
    fun z xs => Expand.quartic_entry_four z xs, ?_, ?_, ?_, ?_, ?_, hBeta⟩
  · obtain ⟨q, hq⟩ := hQ
    refine ⟨q, fun z => (hq z).trans ?_⟩
    unfold massQuad
    ring
  · refine ⟨P, (MvPolynomial.totalDegree_mul _ _).trans ?_, fun z => (hPval z).symm⟩
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact degree_vertexDropPoly J A B 0
  · intro x y
    change (∫ z, derivEntry 2 var₀ z ![x, y] ∂ref') = _
    rw [(hvarAvg 2 ![x, y]).2, vertexDrop44_jet, hD, hD, hD, hD,
      powerSum_jet_zero _ _ 2 3 3 (by decide), powerSum_jet_zero _ _ 2 2 2 (by decide),
      powerSum_jet_zero _ _ 2 0 0 (by decide), jet_powerSum_cross _ _ (stepDecrease_symm hC hC' 3)]
    simp only [mul_zero, zero_add, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (ν ^ 2 * g / 4) ^ 2 * (96 * (2 * stepS b m N ν t x y)) = _
    ring
  · intro xs
    rw [(hvarAvg 4 xs).2, vertexDrop44_jet, hD, hD, hD, hD,
      powerSum_jet_zero _ _ 4 3 3 (by decide), powerSum_jet_zero _ _ 4 1 1 (by decide),
      powerSum_jet_zero _ _ 4 0 0 (by decide), stepN_as_jet]
    dsimp only [a]
    ring
  · intro xs
    rw [(hvarAvg 6 xs).2, vertexDrop44_jet, hD, hD, hD, hD,
      powerSum_jet_zero _ _ 6 2 2 (by decide), powerSum_jet_zero _ _ 6 1 1 (by decide),
      powerSum_jet_zero _ _ 6 0 0 (by decide), powerSum_eq]
    dsimp only [a]
    ring
  · convert hCovTotal using 2
    ext x y
    exact (hcovAvg ![x, y]).2

end Phi44.Proofs
