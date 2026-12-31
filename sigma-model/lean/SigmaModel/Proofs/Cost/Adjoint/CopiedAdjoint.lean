module

public import SigmaModel.Proofs.Cost.Adjoint.SlowTest
public import SigmaModel.Proofs.Cost.Adjoint.Pairing

/-! CostCopiedAdjoint, L4940–L4947. Conditional adjunction against measurable slow resolvent
tests gives the sum of the two-label estimates with inverse speed and the one-label errors. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open FormCalc Bg CostAdjoint

private theorem norm_restricted_le {ι : Type*} [Fintype ι] {n p : ℕ}
    (Q : Finset ι) (A : Idx ι n p → ℝ) :
    ‖arr (fun I : Idx Q n p => A (idxIn Q I))‖ ≤ ‖arr A‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change (∑ I : Idx Q n p, ‖arr A (idxIn Q I)‖ ^ 2) ≤ _
  rw [← Finset.sum_map Finset.univ (idxIn Q) (fun I => ‖arr A I‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem local_array_eq {t w n p : ℕ} (Q : Finset (Site t w))
    (U : Config (Site t w) n → Idx (Site t w) n p → ℝ) (η : Config (Site t w) n) :
    boxArr Q U η (Q.restrict η) = fun I => U η (idxIn Q I) := by
  have h : glue Q (Q.restrict η) η = η := by
    funext x
    by_cases hx : x ∈ Q <;> simp [glue, hx]
  funext I
  change U (glue Q (Q.restrict η) η) (idxIn Q I) = _
  rw [h]

theorem CostCopiedAdjoint.proof_of (hDual : NormDual.Stmt) : CostCopiedAdjoint.Stmt := by
  classical
  intro n R N _ hn hR β r m hβ hr hm Q ν U T E hU hTE hUm hTm hZ a b hab hbound
  have hn' : 0 < n := by omega
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn' β R R
  have hμ := (TorusDisintegration.proof n hn' β R R).2 Q
  have hU₂ : MemLp (fun η => arr (U η)) 2 ν :=
    hUm.mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  have hloc : MemLp (fun η => arr (boxArr Q U η (Q.restrict η))) 2 ν := by
    simp_rw [local_array_eq]
    have hM : Measurable (fun η => arr (fun I : Idx Q n 1 => U η (idxIn Q I))) :=
      FibreFields.continuous_arr.measurable.comp
        (Measurable.of_eval fun I => (measurable_pi_apply (idxIn Q I)).comp hU)
    exact hU₂.mono hM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => norm_restricted_le Q (U η))
  have hc : 0 < r / Real.sqrt β := div_pos hr (Real.sqrt_pos.2 hβ)
  have hcoef : 0 ≤ Real.sqrt β / r := div_nonneg (Real.sqrt_nonneg _) hr.le
  have hC : 0 ≤ ∑ l, (Real.sqrt β / r * a l + b l) :=
    Finset.sum_nonneg fun l _ => add_nonneg (mul_nonneg hcoef (hab l).1) (hab l).2
  apply ((hDual ℝ n 1 R R hn' β r hβ hr Q ν hμ m hm U hU hloc).2.2.2 _ hC).2
  intro v hv Φ hΦ hΦnorm
  simp_rw [local_array_eq] at hΦnorm
  obtain ⟨V, D, hV, hD, hVmem, hDmem, hrep, hnorm, henergy⟩ :=
    exists_slow_test (β := β) (r := r) Q hn' Φ hΦ hΦnorm
  have hg (η : Config (Site R R) n) : WithLp.toLp 2 (boxCls β Q V η, boxCls β Q D η) ∈
      extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1 := by
    rw [(hrep η).2.2.1, (hrep η).2.2.2]
    change boxPair β r Q Φ η ∈ _
    exact Submodule.starProjection_apply_mem _ _
  have hb := hbound v hv V D hV hD
    (Filter.Eventually.of_forall fun η => ⟨(hrep η).1, (hrep η).2.1, hg η⟩) hnorm henergy
  have he := weightedAdjoint_sum (Q := Q) hn' hc.ne' U V D T E hVmem hDmem hTm hZ
    (Filter.Eventually.of_forall hg) v hv.measurable hv.bounded
  rw [inv_div] at he
  change |∫ η, Real.sqrt (v η) * ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_ℝ ∂ν| ≤ _
  have hp : (∫ η, Real.sqrt (v η) *
      ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_ℝ ∂ν) =
      costBoxPairing β Q v U V := by
    unfold costBoxPairing
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => by simp only [(hrep η).2.2.1]
  rw [hp, he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hcoef]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb l).1 hcoef) (hb l).2

end SigmaModel
