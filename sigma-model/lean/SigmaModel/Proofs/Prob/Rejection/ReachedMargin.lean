module

public import SigmaModel.Proofs.Prob.Rejection.Prefix
public import SigmaModel.Proofs.Prob.Rejection.Acceptance
public import SigmaModel.Proofs.Prob.Rejection.Margin

/-!
# ProbReachedMargin
P2:L5674–5677. The prefix-restricted fresh proposal has the original margin
moment multiplied by the probability of reaching that proposal.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open ProbRejectionTools

theorem ProbReachedMargin.proof : ProbReachedMargin.Stmt := by
  intro X _ ν _ f C s hC hs hs' hf hb hi
  dsimp only
  let ρ := ν.prod (volume : Measure unitInterval)
  let R : Set (X × unitInterval) := {z | f z.1 / C < (z.2 : ℝ)}
  let q := ENNReal.ofReal (1 - 1/C)
  let M : X × unitInterval → ℝ≥0∞ :=
    fun z => (ENNReal.ofReal |(z.2 : ℝ) - f z.1 / C|) ^ (-s)
  have hCp : 0 < C := by linarith
  have ht : Measurable (fun x => f x / C) := hf.div_const C
  have hR : MeasurableSet R :=
    measurableSet_lt (ht.comp measurable_fst) (measurable_subtype_coe.comp measurable_snd)
  have hρ : ρ R = q := rejection_mass ν f C hC hf hb hi
  have hM : Measurable M :=
    ENNReal.continuous_rpow_const.measurable.comp
      ((continuous_abs.measurable.comp ((measurable_subtype_coe.comp measurable_snd).sub
        (ht.comp measurable_fst))).ennreal_ofReal)
  have hbound : (∫⁻ z, M z ∂ρ) ≤ ENNReal.ofReal (2 / (1-s)) := by
    rw [MeasureTheory.lintegral_prod M hM.aemeasurable]
    calc
      _ ≤ ∫⁻ _x : X, ENNReal.ofReal (2 / (1-s)) ∂ν := by
        apply lintegral_mono
        intro x
        exact ProbRejectionMargin.proof s hs hs' (f x / C)
          (div_nonneg (hb x).1 hCp.le) ((div_le_one hCp).mpr (hb x).2)
      _ = _ := by simp
  have hmoment (k : ℕ) :
      (∫⁻ z in {z | ∀ j < k, f (z j).1 / C < (z j).2.val},
        M (z k) ∂probProposalLaw ν) = q ^ k * ∫⁻ z, M z ∂ρ := by
    have hp := prefix_map_eval ρ R hR k
    rw [hρ] at hp
    simp only [ρ, R, Set.mem_ofPred_eq] at hp
    unfold probProposalLaw
    rw [← lintegral_map hM (measurable_pi_apply k), hp,
      lintegral_smul_measure, smul_eq_mul]
  calc
    _ = ∑' k, q ^ k * ∫⁻ z, M z ∂ρ := tsum_congr hmoment
    _ ≤ ∑' k, q ^ k * ENNReal.ofReal (2 / (1-s)) :=
      ENNReal.tsum_le_tsum fun _ => mul_le_mul_right hbound _
    _ = ENNReal.ofReal (2 * C / (1-s)) := by
      rw [ENNReal.tsum_mul_right, rejection_geometric C hC, ← ENNReal.ofReal_mul hCp.le]
      congr 1
      ring

end SigmaModel
