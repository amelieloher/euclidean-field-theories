module

public import Phi44Eps.Proofs.S9.Covariance.Terms
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.PathPosed.FreeMean
import Phi44Eps.Proofs.S9.TaylorSeries.Main
import Phi44Eps.Proofs.S9.TaylorSeries.Pairing

/-!
# The Taylor series of the covariance, and its terms of order one and two

Paper `paper/phi44eps.tex`, lines 2938–2939: "we use Lemma 9.5 with `ℓ = 2` and with small multiples of the indicators of `0` and `y`. The terms with `n = 1` and `n = 2` are `G_R(0,y)` and the quadratic term."

* `Decaying.pair_series`: the series of `G_R(k)(x,y)`.
* `Decaying.pair_first`, `Decaying.pair_second`: its first two terms.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceCov

open Derivatives

variable {c C ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- Constant factors of the entries of a cumulant. -/
private theorem jointCumulant_factor {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (a : ι → ℝ) (F : ι → Ω → ℝ) :
    jointCumulant μ (fun i ω => a i * F i ω) = (∏ i, a i) * jointCumulant μ F := by
  unfold jointCumulant
  rw [mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have h1 : ∏ Q ∈ P.parts, ∏ i ∈ Q, a i = ∏ i, a i := by
    conv_rhs => rw [← P.biUnion_parts]
    exact (prod_biUnion P.supIndep.pairwiseDisjoint).symm
  have h2 (Q : Finset ι) : ∫ ω, ∏ i ∈ Q, a i * F i ω ∂μ = (∏ i ∈ Q, a i) * ∫ ω, ∏ i ∈ Q, F i ω ∂μ := by
    simp only [prod_mul_distrib, integral_const_mul]
  rw [prod_congr rfl fun Q _ => h2 Q, prod_mul_distrib, h1]
  ring

private theorem fieldPairing_smul (t : ℝ) (q φ : Field) : fieldPairing (t • q) φ = t * fieldPairing q φ := by
  simp only [fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- The covariance as a cumulant of two pairings. -/
theorem logZDeriv_pair {μ : Measure Field} (hμ : HasExpMoments μ) (x y : Site) : logZDeriv μ ![Pi.single x 1, Pi.single y 1] = fieldCov μ x y := by
  rw [logZDeriv, jointCumulant_fin_two, PathPosed.fieldCov_eq hμ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LogZ.fieldPairing_single]

/-- **The Taylor series of the covariance** at a source `k` with finite support, if `|k|`, and a multiple of the indicators of `x` and `y`, are at most `f`. -/
theorem Decaying.pair_series (H : Decaying c C ε g lam R) {f : Field} (hf0 : ∀ z, 0 ≤ f z) (hff : f.support.Finite)
    (hX : -logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => f) < 12) (x y : Site) {k : Field} {t : ℝ} (ht : 0 < t)
    (hk : ∀ z, |k z| + 2 * (if z = x ∨ z = y then t else 0) ≤ f z) (hks : IsSource k) :
    HasSum (fun n : ℕ => if 1 ≤ n then ((2 * n - 2).factorial : ℝ)⁻¹ * logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k (2 * n - 2)) else 0) (fieldCov (cutLaw ε g lam R k) x y) := by
  let q : Fin 2 → Field := ![t • Pi.single x 1, t • Pi.single y 1]
  have hsingle (w z : Site) (hw : w = x ∨ w = y) : |(t • (Pi.single w 1 : Field)) z| ≤ if z = x ∨ z = y then t else 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : z = w
    · rw [h, Pi.single_eq_same, mul_one, abs_of_pos ht, ite_eq_left hw]
    · rw [Pi.single_eq_of_ne h, mul_zero, abs_zero]
      split_ifs
      · exact ht.le
      · rfl
  have hq (z : Site) : |k z| + ∑ i, |q i z| ≤ f z := by
    refine le_trans (add_le_add_right ?_ _) (hk z)
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hsingle x z (Or.inl rfl)) (hsingle y z (Or.inr rfl))
  have key := ((taylorSeriesAtZero ε H.eps5 g lam R H.param H.pos H.chi f hf0 hff hX).2.2 2 k q (by norm_num) hq).2
  have e1 (μ : Measure Field) : logZDeriv μ q = t ^ 2 * logZDeriv μ ![Pi.single x 1, Pi.single y 1] := by
    have h := jointCumulant_factor μ (fun _ : Fin 2 => t) fun i => fieldPairing ((![Pi.single x 1, Pi.single y 1] : Fin 2 → Field) i)
    rw [prod_const, card_univ, Fintype.card_fin] at h
    rw [logZDeriv, logZDeriv, ← h]
    refine congrArg (jointCumulant μ) (funext fun i => funext fun φ => ?_)
    fin_cases i <;> exact fieldPairing_smul t _ φ
  have e2 (μ : Measure Field) (m : ℕ) : logZDeriv μ (Sum.elim q fun _ : Fin m => k) = t ^ 2 * logZDeriv μ (pairFamily x y k m) := by
    have h := jointCumulant_factor μ (Sum.elim (fun _ : Fin 2 => t) fun _ : Fin m => 1) fun i => fieldPairing (pairFamily x y k m i)
    rw [Fintype.prod_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin, one_pow, mul_one] at h
    rw [logZDeriv, logZDeriv, ← h]
    refine congrArg (jointCumulant μ) (funext fun i => funext fun φ => ?_)
    rcases i with i | j
    · fin_cases i <;> exact fieldPairing_smul t _ φ
    · exact (one_mul _).symm
  rw [e1, logZDeriv_pair (H.facts hks).2.1] at key
  simp only [e2] at key
  have ht2 : t ^ 2 ≠ 0 := (pow_pos ht 2).ne'
  have h1 := key.mul_left (t ^ 2)⁻¹
  rw [inv_mul_cancel_left₀ ht2] at h1
  have h2 := (hasSum_subtype_iff_indicator (s := {n : ℕ | 1 ≤ n ∧ 2 ≤ 2 * n})
    (f := fun n : ℕ => ((2 * n - 2).factorial : ℝ)⁻¹ * logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k (2 * n - 2)))).1 (h1.congr_fun fun n => by
      simp only [Function.comp_apply]
      field_simp)
  refine h2.congr_fun fun n => ?_
  by_cases hn : 1 ≤ n
  · rw [ite_eq_left hn, Set.indicator_of_mem (show n ∈ {n : ℕ | 1 ≤ n ∧ 2 ≤ 2 * n} from ⟨hn, by omega⟩)]
  · rw [ite_eq_right hn, Set.indicator_of_notMem fun h => hn h.1]

/-- The first term is `G_R(x,y)`. -/
theorem Decaying.pair_first (H : Decaying c C ε g lam R) (x y : Site) (k : Field) :
    logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k 0) = pairMoment (cutLaw ε g lam R 0) x y := by
  have H0 := H.facts (isSource_of_finite (q := 0) (by simp))
  have h1 : logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k 0) = logZDeriv (cutLaw ε g lam R 0) ![Pi.single x 1, Pi.single y 1] := by
    rw [logZDeriv, logZDeriv, ← LogLaplace.jointCumulant_equiv _ (Equiv.sumEmpty (Fin 2) (Fin 0))]
    refine congrArg (jointCumulant _) (funext fun i => ?_)
    rcases i with i | j
    · rfl
    · exact j.elim0
  have h2 : ∫ φ : Field, φ x ∂cutLaw ε g lam R 0 = 0 := by
    have h3 : logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 1 => Pi.single x 1) = 0 :=
      TaylorSeries.logZDeriv_eq_zero_of_odd (s := {x}) H.param.1 H0.1 (fun _ z hz => Pi.single_eq_of_ne (by simpa using hz) _) (by simp)
    rw [logZDeriv, jointCumulant_fin_one] at h3
    simpa only [LogZ.fieldPairing_single] using h3
  rw [h1, logZDeriv_pair H0.2.1, PathPosed.fieldCov_eq H0.2.1, h2, zero_mul, sub_zero, pairMoment]

/-- The second term is the quadratic term. -/
theorem Decaying.pair_second (H : Decaying c C ε g lam R) (x y : Site) {k : Field} (hk : k.support.Finite) :
    logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k 2) = -∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * k p.1 * k p.2 := by
  classical
  have hμ := (H.facts (isSource_of_finite (q := 0) (by simp))).2.1
  have := hμ.1
  let q : Fin 4 → Field := ![Pi.single x 1, Pi.single y 1, k, k]
  let T : Finset Site := {x, y} ∪ hk.toFinset
  have hkT (z : Site) (hz : z ∉ T) : k z = 0 := by
    by_contra h
    exact hz (mem_union_right _ (by simpa using h))
  have hq (i : Fin 4) (z : Site) (hz : z ∉ T) : q i z = 0 := by
    have hx : z ≠ x := fun h => hz (mem_union_left _ (by simp [h]))
    have hy : z ≠ y := fun h => hz (mem_union_left _ (by simp [h]))
    fin_cases i
    · exact Pi.single_eq_of_ne hx _
    · exact Pi.single_eq_of_ne hy _
    · exact hkT z hz
    · exact hkT z hz
  have h1 : logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k 2) = logZDeriv (cutLaw ε g lam R 0) q := by
    rw [logZDeriv, logZDeriv, ← LogLaplace.jointCumulant_equiv _ (finSumFinEquiv (m := 2) (n := 2))]
    refine congrArg (jointCumulant _) (funext fun i => ?_)
    rcases i with i | i <;> fin_cases i <;> rfl
  have h2 : logZDeriv (cutLaw ε g lam R 0) q = ∑ v : Fin 4 → T, (∏ i, q i (v i)) * jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (v i) := by
    rw [← (jointCumulantMultilinear Field (cutLaw ε g lam R 0) (Fin 4) T (fun i z => q i z) (fun _ z φ => φ z) fun y Q =>
      (GrowingSource.isLocal_prod Q fun i => GrowingSource.isLocal_apply (y i : Site)).integrable hμ).2]
    unfold logZDeriv
    refine congrArg (jointCumulant _) (funext fun i => funext fun φ => ?_)
    rw [LogZ.fieldPairing_eq_linearSum (hq i), linearSum, sum_coe_sort T fun z => q i z * φ z]
  let J : (Fin 4 → Site) → ℝ := fun v => (∏ i, q i (v i)) * jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (v i)
  have hinj : Function.Injective fun (v : Fin 4 → T) i => (v i : Site) := fun v v' h => funext fun i => Subtype.ext (congrFun h i)
  have h3 : ∑ v : Fin 4 → T, J (fun i => (v i : Site)) = ∑' v, J v := by
    rw [← hinj.tsum_eq (f := J) fun v hv => ?_, tsum_fintype]
    have h : ∀ i, v i ∈ T := fun i => by
      by_contra hi
      exact hv (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (hq i _ hi)) _)
    exact ⟨fun i => ⟨v i, h i⟩, rfl⟩
  have hinj2 : Function.Injective fun p : Site × Site => ![x, y, p.1, p.2] := fun p p' h => Prod.ext (congrFun h 2) (congrFun h 3)
  have h4 : ∑' p : Site × Site, J ![x, y, p.1, p.2] = ∑' v, J v := by
    refine hinj2.tsum_eq (f := J) fun v hv => ?_
    have h5 : ∀ i, q i (v i) ≠ 0 := fun i hi => hv (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) hi) _)
    have h6 : v 0 = x := by
      by_contra h
      exact h5 0 (Pi.single_eq_of_ne h _)
    have h7 : v 1 = y := by
      by_contra h
      exact h5 1 (Pi.single_eq_of_ne h _)
    refine ⟨(v 2, v 3), funext fun i => ?_⟩
    fin_cases i
    · exact h6.symm
    · exact h7.symm
    · rfl
    · rfl
  rw [h1, h2, h3, ← h4, ← tsum_neg]
  refine tsum_congr fun p => ?_
  have h8 : ∏ i, q i (![x, y, p.1, p.2] i) = k p.1 * k p.2 := by
    rw [Fin.prod_univ_four]
    simp [q]
  simp only [J, h8, signedCumulant, Fintype.card_fin]
  norm_num
  ring

end Phi44Eps.Proofs.SourceCov
