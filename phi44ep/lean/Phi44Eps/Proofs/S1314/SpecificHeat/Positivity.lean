module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.SpecificHeat.LinearPart
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Symmetric
import Phi44Eps.Proofs.S5.ThirdCumulant.Formula
import Phi44Eps.Proofs.S1314.UniformField.Law

/-!
# The second derivative of `F_{r,R}` at the source zero is nonnegative

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (line 5395): "The function `v_R ≔ ∂²F(0) q_R` is nonnegative". The derivative `∂²F(0)(δ_a,δ_b)` is a sum of covariances of `φ(y)φ(z)` and `φ(a)φ(b)`, by the symmetry `φ → -φ`, and these
are nonnegative by the second inequality of Griffiths.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.SpecificHeat

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

private theorem pairing_single (x : Site) (φ : Field) : fieldPairing (Pi.single x 1) φ = φ x := by
  rw [fieldPairing, tsum_eq_single x fun y hy => by rw [Pi.single_eq_of_ne hy, zero_mul], Pi.single_eq_same, one_mul]

theorem pairMeanDeriv_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (y z a b : Site) : 0 ≤ pairMeanDeriv ε g lam R y z 2 0 ![Pi.single a 1, Pi.single b 1] := by
  have hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) := by
    have h := ((interactionIncreases ε hε lam).1 _ (ENNReal.ofReal_pos.2 hR)).1
    simpa [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le] using h
  have hG : GriffithsInequalities (cutLaw ε g lam R 0) := UniformField.griffithsInequalities_freeState hg hJ le_rfl
  have hexp : HasExpMoments (cutLaw ε g lam R 0) := (freeStateLimit g (-lam) _ hg hJ).2.1
  have hP := hexp.1
  have hneg : (cutLaw ε g lam R 0).map (fun φ => -φ) = cutLaw ε g lam R 0 := Sources.freeState_map_neg hg.1 (freeStateLimit g (-lam) _ hg hJ).1
  have hodd (x : Site) : ∫ φ : Field, φ x ∂cutLaw ε g lam R 0 = 0 := by
    have h : ∫ φ : Field, φ x ∂cutLaw ε g lam R 0 = ∫ φ : Field, (-φ) x ∂cutLaw ε g lam R 0 := by
      conv_lhs => rw [← hneg]
      exact integral_map measurable_neg.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
    simp only [Pi.neg_apply, integral_neg] at h
    linarith
  have hL (x y : Site) : MemLp (fun φ : Field => φ x * φ y) 2 (cutLaw ε g lam R 0) := by
    have h := FreeInequalities.memLp_prod hexp univ ![x, y]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hF : (Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ y * φ z) fun (i : Fin 2) φ => fieldPairing ((![Pi.single a 1, Pi.single b 1] : Fin 2 → Field) i) φ) = ![fun φ => φ y * φ z, fun φ => φ a, fun φ => φ b] := by
    funext i
    fin_cases i
    · rfl
    · funext φ; exact pairing_single a φ
    · funext φ; exact pairing_single b φ
  rw [pairMeanDeriv, hF, ThirdCumulant.jointCumulant_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hodd, mul_zero, sub_zero, add_zero]
  have h := (hG 2 2 ![y, z] ![a, b]).2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [covariance_eq_sub (hL _ _) (hL _ _)] at h
  simp only [Pi.mul_apply, ← mul_assoc] at h
  linarith

theorem responseJet_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (hr : 0 < r) (hθ : 0 < response ε g lam R r) (a b : Site) :
    0 ≤ responseJet ε g lam R r 2 0 ![Pi.single a 1, Pi.single b 1] := by
  refine div_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun p => mul_nonneg ?_ (pairMeanDeriv_nonneg hε hg hR _ _ _ _))) hθ.le
  have h1 : 0 ≤ alphaExp ε := by rw [alphaExp]; linarith [hε.1]
  have h2 : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith [hε.2])
  exact mul_nonneg (mul_nonneg h1 (div_nonneg (Real.rpow_nonneg hr.le _) h2.le)) (Kernels.heatKernel_nonneg (sq_nonneg r) _)

theorem linPart_nonneg {F : SourceJet} (hF : ∀ a b : Site, 0 ≤ F 2 0 ![Pi.single a 1, Pi.single b 1]) {w : Field} (hw : ∀ x, 0 ≤ w x) (y : Site) : 0 ≤ linPart F w y := by
  refine tsum_nonneg fun x => ?_
  have e : (fun i : Fin 2 => (Pi.single (x i) 1 : Field)) = ![Pi.single (x 0) 1, Pi.single (x 1) 1] := by funext i; fin_cases i <;> rfl
  rw [jetTerm, e, Fin.prod_univ_two]
  refine mul_nonneg (mul_nonneg (hw _) ?_) (hF _ _)
  change 0 ≤ (Pi.single y 1 : Field) (x 1)
  rw [Pi.single_apply]
  split_ifs <;> norm_num

end Phi44Eps.Proofs.SpecificHeat
