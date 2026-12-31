module

public import SigmaModel.Proofs.Prob.Rejection.Prefix
public import SigmaModel.Proofs.Prob.Rejection.Acceptance

/-!
# ProbRejection
P2:L5670–5674. First acceptance law and total expected number of draws.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open ProbRejectionTools

theorem ProbRejection.proof : ProbRejection.Stmt := by
  intro X _ ν _ f C hC hf hb hi
  dsimp only
  let ρ := ν.prod (volume : Measure unitInterval)
  let R : Set (X × unitInterval) := {z | f z.1 / C < (z.2 : ℝ)}
  let q := ENNReal.ofReal (1 - 1/C)
  have hCp : 0 < C := by linarith
  have hq : 0 ≤ 1 - 1/C := sub_nonneg.mpr ((div_le_one hCp).mpr hC)
  have ht : Measurable (fun x => f x / C) := hf.div_const C
  have hR : MeasurableSet R :=
    measurableSet_lt (ht.comp measurable_fst) (measurable_subtype_coe.comp measurable_snd)
  have hρ : ρ R = q := rejection_mass ν f C hC hf hb hi
  have hmass (k : ℕ) :
      probProposalLaw ν {z | ∀ j < k, f (z j).1 / C < (z j).2.val} = q ^ k := by
    have h := prefix_mass ρ R hR k
    rw [hρ] at h
    simpa only [probProposalLaw, ρ, R, Set.mem_ofPred_eq] using h
  refine ⟨fun k => by rw [hmass, ENNReal.ofReal_pow hq], ?_, ?_⟩
  · simp_rw [hmass]
    exact rejection_geometric C hC
  · intro B hB
    let A : Set (X × unitInterval) := {z | (z.2 : ℝ) ≤ f z.1 / C ∧ z.1 ∈ B}
    have hA : MeasurableSet A :=
      (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
        (ht.comp measurable_fst)).inter (measurable_fst hB)
    have hA_mass : ρ A = (ν.withDensity fun x => ENNReal.ofReal (f x)) B /
        ENNReal.ofReal C := by
      rw [acceptance_mass ν (fun x => f x / C) ht (fun x =>
        ⟨div_nonneg (hb x).1 hCp.le, (div_le_one hCp).mpr (hb x).2⟩) B hB,
        withDensity_apply _ hB]
      simp_rw [ENNReal.ofReal_div_of_pos hCp, div_eq_mul_inv]
      rw [lintegral_mul_const _ hf.ennreal_ofReal]
    have hfirst (k : ℕ) :
        probProposalLaw ν ({z | ∀ j < k, f (z j).1 / C < (z j).2.val} ∩
          {z | (z k).2.val ≤ f (z k).1 / C ∧ (z k).1 ∈ B}) =
        q ^ k * ρ A := by
      have h := congrArg (fun m : Measure (X × unitInterval) => m A)
        (prefix_map_eval ρ R hR k)
      rw [Measure.map_apply (measurable_pi_apply k) hA,
        Measure.restrict_apply ((measurable_pi_apply k) hA),
        Measure.smul_apply, hρ, smul_eq_mul] at h
      simpa only [probProposalLaw, ρ, R, A, Set.mem_ofPred_eq,
        Set.preimage_ofPred_eq, Set.inter_comm] using h
    simp_rw [hfirst]
    rw [ENNReal.tsum_mul_right, rejection_geometric C hC, hA_mass]
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr hCp) ENNReal.ofReal_ne_top, mul_one]

end SigmaModel
