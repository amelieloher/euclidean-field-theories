module

public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Haar.Haar03
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Torus.PF1

/-!
# ℓ¹ fields, kernels of the class and Fourier transforms (x.linearsolution, steps 2-3 of the notes)

* `L1 A`: `Σ|A_e| < ∞`; a kernel with bounded absolute row and column sums (`KGood`, from (e.class)) maps
  ℓ¹ to ℓ¹ and its rows are summable against ℓ¹ fields;
* the transform is linear on ℓ¹ fields, and `(P(K)A)^ = P(K̂)Â` (`ff_polyApply`, from Lib `l1_conv`);
* polarised Plancherel `Σ A B = (2π)⁻⁴ Re ∫_kbox Â*B̂` (`l2inner_fourier`, from Lib `l1_plancherel`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Polynomial

namespace YMFlow.M456.Proofs.LinearSolution

variable {K : Kern} {S : ℝ}

theorem KGood.polyApply_L1 (hK : Lib.Torus.KGood K S) {A : Field ℤ ℝ} (hA : Lib.Torus.L1 A) (P : ℝ[X]) :
    Lib.Torus.L1 (polyApply P (K.act (M := ℝ)) A) :=
  Lib.Torus.L1.sum _ _ fun i _ => (hK.iterate_L1 hA i).smul _

/-! ## Fourier transforms -/

theorem ff_smul (c : ℝ) (A : Field ℤ ℝ) (k : Dir → ℝ) :
    fourierField (c • A) k = c • fourierField A k := by
  funext i
  simp only [fourierField, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, Complex.real_smul]
  exact tsum_mul_left

theorem ff_sub {A B : Field ℤ ℝ} (hA : Lib.Torus.L1 A) (hB : Lib.Torus.L1 B) (k : Dir → ℝ) :
    fourierField (A - B) k = fourierField A k - fourierField B k :=
  YMFlow.Lib.Torus.fourierField_sub A B hA hB k

theorem ff_neg (B : Field ℤ ℝ) (k : Dir → ℝ) : fourierField (-B) k = -fourierField B k := by
  rw [show -B = (-1 : ℝ) • B by simp, ff_smul]; simp

theorem ff_sum {ι : Type} (s : Finset ι) (f : ι → Field ℤ ℝ) (hf : ∀ i ∈ s, Lib.Torus.L1 (f i)) (k : Dir → ℝ) :
    fourierField (∑ i ∈ s, f i) k = ∑ i ∈ s, fourierField (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext i; simp [fourierField]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← sub_neg_eq_add,
      ff_sub (hf a (Finset.mem_insert_self a s))
        (Lib.Torus.L1.sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)).neg,
      ff_neg, ih fun i hi => hf i (Finset.mem_insert_of_mem hi), sub_neg_eq_add]

theorem aeval_eq_sum (M : Matrix Dir Dir ℂ) (P : ℝ[X]) :
    aeval M P = ∑ i ∈ P.support, P.coeff i • M ^ i := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]

theorem KGood.ff_polyApply (hK : Lib.Torus.KGood K S) {A : Field ℤ ℝ} (hA : Lib.Torus.L1 A) (P : ℝ[X]) (k : Dir → ℝ) :
    fourierField (polyApply P (K.act (M := ℝ)) A) k = aeval (K.symbolK k) P *ᵥ fourierField A k := by
  unfold polyApply
  rw [ff_sum _ _ (fun i _ => (hK.iterate_L1 hA i).smul _), aeval_eq_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ff_smul, hK.ff_iterate hA, smul_mulVec]

/-! ## Plancherel -/

theorem continuous_dot {A B : Field ℤ ℝ} (hA : Lib.Torus.L1 A) (hB : Lib.Torus.L1 B) :
    Continuous fun k => star (fourierField A k) ⬝ᵥ fourierField B k := by
  simp only [dotProduct, Pi.star_apply]
  exact continuous_finsetSum _ fun i _ => ((Lib.Torus.continuous_ff hA i).star).mul (Lib.Torus.continuous_ff hB i)

private theorem pol_pt (a b : Dir → ℂ) :
    ∑ i, ‖(a + b) i‖ ^ 2 - ∑ i, ‖(a - b) i‖ ^ 2 = 4 * (star a ⬝ᵥ b).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Pi.add_apply, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem l2inner_fourier {A B : Field ℤ ℝ} (hA : Lib.Torus.L1 A) (hB : Lib.Torus.L1 B) :
    l2inner A B = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, star (fourierField A k) ⬝ᵥ fourierField B k).re := by
  have h1 := YMFlow.Lib.Misc.l1_plancherel (A + B) (hA.add hB)
  have h2 := YMFlow.Lib.Misc.l1_plancherel (A - B) (hA.sub hB)
  have hs1 : Summable fun e => (A + B) e ^ 2 := (hA.add hB).memℓ2
  have hs2 : Summable fun e => (A - B) e ^ 2 := (hA.sub hB).memℓ2
  have e1 : l2inner A B = ((∑' e, (A + B) e ^ 2) - ∑' e, (A - B) e ^ 2) / 4 := by
    rw [← hs1.tsum_sub hs2, ← tsum_div_const]
    unfold l2inner
    refine tsum_congr fun e => ?_
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hc : ∀ C : Field ℤ ℝ, Lib.Torus.L1 C → IntegrableOn (fun k => ∑ i, ‖fourierField C k i‖ ^ 2) kbox :=
    fun C hC => Lib.Torus.integrableOn_of_continuous
      (continuous_finsetSum _ fun i _ => ((Lib.Torus.continuous_ff hC i).norm).pow 2)
  rw [e1, h1, h2, ← mul_sub, ← integral_sub (hc _ (hA.add hB)) (hc _ (hA.sub hB))]
  have e2 : ∀ k, ∑ i, ‖fourierField (A + B) k i‖ ^ 2 - ∑ i, ‖fourierField (A - B) k i‖ ^ 2 =
      4 * (star (fourierField A k) ⬝ᵥ fourierField B k).re := fun k => by
    rw [← sub_neg_eq_add A B, ff_sub hA hB.neg, ff_neg, sub_neg_eq_add, ff_sub hA hB]
    exact pol_pt _ _
  simp_rw [e2]
  have hre : ∫ k in kbox, (star (fourierField A k) ⬝ᵥ fourierField B k).re =
      (∫ k in kbox, star (fourierField A k) ⬝ᵥ fourierField B k).re := by
    have := integral_re (Lib.Torus.integrableOn_of_continuous (continuous_dot hA hB))
    simpa using this
  rw [integral_const_mul, hre]
  ring

end YMFlow.M456.Proofs.LinearSolution
