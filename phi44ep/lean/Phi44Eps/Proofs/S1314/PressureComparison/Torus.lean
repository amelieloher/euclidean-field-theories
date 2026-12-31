module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S1314.LeeYang.Finite
import Phi44Eps.Proofs.S1314.LeeYang.Volumes
import Phi44Eps.Proofs.S1314.PressureComparison.Jensen
import Phi44Eps.Proofs.S1314.PressureComparison.Trace
import Phi44Eps.Proofs.S1314.UniformField.Partition
import Phi44Eps.Proofs.S1314.UniformField.TorusMatrix
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant

/-!
# The pressures with and without cutoff on a torus

Paper `paper/phi44eps.tex`, lines 4752–4777 (Step 2 of the proof of Lemma 13.2), before the limit `N → ∞`.

* `torus_lower`: `p_R(h') + ½ d_R M² + (h-h')M ≤ p(h)`, where `M` is the mean with the cutoff in the field `h' ≥ 0`;
* `torus_upper`: `p(h) ≤ p_R(h') + ½ d_R M² + (h-h')M + ½(…)`, where `M` is the mean without cutoff in the field `h > 0` and the bracket is the energy of the fluctuations.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.PressureComparison

open UniformField

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem card_torus : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]

/-- All sites have the same mean. -/
private theorem mean_eq (D : TorusSite N → ℝ) (h : ℝ) (a : TorusSite N) :
    fieldMean (torusLaw N ε g lam D fun _ => h) a = fieldMean (torusLaw N ε g lam D fun _ => h) 0 := by
  have hm : Measurable fun (φ : TorusField N) (x : TorusSite N) => φ (x + a) := by fun_prop
  conv_rhs => rw [← freeStateInvariant.2 N ε g lam D h a, fieldMean, integral_map hm.aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
  simp only [zero_add, fieldMean]

/-- For `g = ∞` the mass on the diagonal does not change the law. -/
private theorem law_eq (hgb : IsFerroParam g (-lam)) (l : ℝ) (hl : g ≠ ⊤ → l = lam) (S : ℝ≥0∞) (h : TorusField N) :
    ferroLaw g (-lam) (torusCutInteraction N ε l S) h = torusCutLawTop N ε g lam S h :=
  UniformLeeYang.ferroLaw_congr_diagonal hgb (fun hg => by rw [hl hg]; rfl) (fun x y hxy => by simp only [torusCutInteraction, torusMatrix, hxy, ite_false]) h

private theorem interaction_sub (hR : 0 < R) (l : ℝ) (x y : TorusSite N) :
    torusCutInteraction N ε l ⊤ x y - torusCutInteraction N ε l (ENNReal.ofReal R) x y = torusCutKernel N ε R (x - y) := by
  simp only [torusCutInteraction, torusMatrix, torusCutKernelTop, ite_true, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le, Pi.zero_apply]
  ring

/-- `∑_{x,y} D_R(x-y)(m² + c(x,y)) = N³ d_R m² + ∑ D_R(x-y) c(x,y)`. -/
private theorem sum_kernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (m : ℝ) (c : TorusSite N → TorusSite N → ℝ) :
    ∑ x, ∑ y, torusCutKernel N ε R (x - y) * (m ^ 2 + c x y) = (N : ℝ) ^ 3 * (cutMass ε R * m ^ 2) + ∑ x, ∑ y, torusCutKernel N ε R (x - y) * c x y := by
  have hs (x : TorusSite N) : ∑ y, torusCutKernel N ε R (x - y) = cutMass ε R :=
    ((Equiv.subLeft x).sum_comp (torusCutKernel N ε R)).trans (((kernelRowSums ε hε).2.2.2 N).2 R hR).2
  simp only [mul_add, sum_add_distrib, ← sum_mul, hs, sum_const, card_univ, nsmul_eq_mul, card_torus, mul_assoc]

theorem torus_lower (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (h h' : ℝ) :
    let M := fieldMean (torusCutLawTop N ε g lam (ENNReal.ofReal R) fun _ => h') 0
    torusPressure N ε g lam (ENNReal.ofReal R) h' + cutMass ε R / 2 * M ^ 2 + (h - h') * M ≤ torusPressure N ε g lam ⊤ h := by
  classical
  intro M
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  set l : ℝ := if g = ⊤ then 0 else lam with hl
  have hl' : g ≠ ⊤ → l = lam := fun hg => by rw [hl, ite_eq_right hg]
  have hlaw := law_eq (N := N) (ε := ε) hgb l hl' (ENNReal.ofReal R) fun _ => h'
  have hm (x : TorusSite N) : fieldMean (ferroLaw g (-lam) (torusCutInteraction N ε l (ENNReal.ofReal R)) fun _ => h') x = M := by
    rw [hlaw]
    exact mean_eq _ h' x
  have h1 := log_partition_uniform hgb.1 (-lam) _ (torusCutInteraction N ε l ⊤) h' h hm
  simp only [interaction_sub hR, sum_kernel hε hR, card_torus] at h1
  have hF := isFerromagnetic_torusCutInteraction (N := N) hε l (ENNReal.ofReal_pos.2 hR)
  have h2 : 0 ≤ ∑ x, ∑ y, torusCutKernel N ε R (x - y) * fieldCov (ferroLaw g (-lam) (torusCutInteraction N ε l (ENNReal.ofReal R)) fun _ => h') x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg ((((kernelRowSums ε hε).2.2.2 N).2 R hR).1 _)
      ((arbitraryFieldCovariance (TorusSite N) g (-lam) _ (fun _ => h') hgb hF).2.2 x y).1
  rw [torusPressure, torusPressure, log_ferroPartition hgb.1, log_ferroPartition hgb.1, ← hl, le_inv_mul_iff₀ hN]
  have h3 : (N : ℝ) ^ 3 * (((N : ℝ) ^ 3)⁻¹ * Real.log (partitionIntegral g (-lam) (torusCutInteraction N ε l (ENNReal.ofReal R)) fun _ => h')) =
      Real.log (partitionIntegral g (-lam) (torusCutInteraction N ε l (ENNReal.ofReal R)) fun _ => h') := mul_inv_cancel_left₀ hN.ne' _
  refine le_trans (le_of_eq ?_) (le_trans (sub_le_self _ (div_nonneg h2 zero_le_two)) h1)
  rw [mul_add, mul_add, h3]
  ring

theorem torus_upper (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hN2 : Even N) (hR : 0 < R) {h : ℝ} (hh : 0 < h) (h' : ℝ) :
    let M := fieldMean (torusCutLawTop N ε g lam ⊤ fun _ => h) 0
    torusPressure N ε g lam ⊤ h ≤ torusPressure N ε g lam (ENNReal.ofReal R) h' + cutMass ε R / 2 * M ^ 2 + (h - h') * M +
      (cutMass ε R * ((N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, Real.exp (-R ^ 2 * lapSymbol (torusMomentum k)) * (latticeSymbol ε (torusMomentum k))⁻¹) +
        (N : ℝ)⁻¹ ^ 3 * (cutMass ε R * (M / h))) / 2 := by
  classical
  intro M
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  set l : ℝ := if g = ⊤ then 0 else lam with hl
  have hl' : g ≠ ⊤ → l = lam := fun hg => by rw [hl, ite_eq_right hg]
  have e0 : torusCutLawTop N ε g lam ⊤ (fun _ => h) = torusLaw N ε g lam 0 fun _ => h := by simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  have hlaw := law_eq (N := N) (ε := ε) hgb l hl' ⊤ fun _ => h
  have hm (x : TorusSite N) : fieldMean (ferroLaw g (-lam) (torusCutInteraction N ε l ⊤) fun _ => h) x = M := by
    rw [hlaw]
    exact mean_eq _ h x
  have h1 := log_partition_uniform hgb.1 (-lam) _ (torusCutInteraction N ε l (ENNReal.ofReal R)) h h' hm
  have e1 (x y : TorusSite N) : torusCutInteraction N ε l (ENNReal.ofReal R) x y - torusCutInteraction N ε l ⊤ x y = -torusCutKernel N ε R (x - y) := by
    rw [← interaction_sub hR l, neg_sub]
  simp only [e1, neg_mul, sum_neg_distrib, sum_kernel hε hR, card_torus] at h1
  have h2 := torus_trace_le hε hgb hN2 hR hh
  simp only at h2
  rw [← e0, ← hlaw, inv_mul_le_iff₀ hN, hm 0] at h2
  rw [torusPressure, torusPressure, log_ferroPartition hgb.1, log_ferroPartition hgb.1, ← hl, inv_mul_le_iff₀ hN]
  have h3 : (N : ℝ) ^ 3 * (((N : ℝ) ^ 3)⁻¹ * Real.log (partitionIntegral g (-lam) (torusCutInteraction N ε l (ENNReal.ofReal R)) fun _ => h')) =
      Real.log (partitionIntegral g (-lam) (torusCutInteraction N ε l (ENNReal.ofReal R)) fun _ => h') := mul_inv_cancel_left₀ hN.ne' _
  simp only [mul_add] at h2 h3 ⊢
  linarith

end Phi44Eps.Proofs.PressureComparison
