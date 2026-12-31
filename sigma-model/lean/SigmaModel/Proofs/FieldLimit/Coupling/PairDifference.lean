module

public import SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
import all SigmaModel.Proofs.FieldLimit.Coupling.LimitSamples

/-! # Taking the difference of the two separately stopped tests,
L8186–L8203 and L8236. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.FieldCouplingProof

noncomputable section

/-- Pair the profile and anchor releases, retaining both sets of labels. -/
def pairedFamily {J : ℕ} {E : Type*} (a b : Fin J → E) : Fin (J + J) → E :=
  Fin.addCases a b

/-- Subtract each anchor sample from its matching field sample. -/
def pairDifference {J n : ℕ} (v : EuclideanSpace ℝ (Fin (J + J) × Fin n)) :
    EuclideanSpace ℝ (Fin J × Fin n) :=
  WithLp.toLp 2 fun ij => v (Fin.castAdd J ij.1, ij.2) - v (Fin.natAdd J ij.1, ij.2)

theorem continuous_pairDifference {J n : ℕ} : Continuous (pairDifference (J := J) (n := n)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun ij => (PiLp.continuous_apply 2 _ _).sub (PiLp.continuous_apply 2 _ _)

theorem pairDifference_norm_sq {J n : ℕ} (v : EuclideanSpace ℝ (Fin (J + J) × Fin n)) :
    ‖pairDifference v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, pairDifference,
    Fintype.sum_prod_type, Fin.sum_univ_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (v (Fin.castAdd J i, j) + v (Fin.natAdd J i, j))]

theorem pairDifference_sub {J n : ℕ} (u v : EuclideanSpace ℝ (Fin (J + J) × Fin n)) :
    pairDifference (u - v) = pairDifference u - pairDifference v := by
  ext ij
  simp only [pairDifference, WithLp.ofLp_toLp, PiLp.sub_apply]
  ring

/-- The pair subtraction pushes a joint coupling forward with a factor at
most two in its RMS cost. -/
theorem coupledWithin_pairDifference {J n : ℕ}
    (μ ν : Measure (Amb n × EuclideanSpace ℝ (Fin (J + J) × Fin n)))
    (c : ℝ) (h : CoupledWithin μ ν c) :
    CoupledWithin (μ.map fun z => (z.1, pairDifference z.2))
      (ν.map fun z => (z.1, pairDifference z.2)) (2 * c) := by
  let F : Amb n × EuclideanSpace ℝ (Fin (J + J) × Fin n) →
      Amb n × EuclideanSpace ℝ (Fin J × Fin n) := fun z => (z.1, pairDifference z.2)
  have hm : Measurable F :=
    measurable_fst.prodMk (continuous_pairDifference.measurable.comp measurable_snd)
  have hLip (x y : Amb n × EuclideanSpace ℝ (Fin (J + J) × Fin n)) :
      edist (F x).1 (F y).1 ^ 2 + edist (F x).2 (F y).2 ^ 2 ≤
      ((2 : ℝ≥0) : ℝ≥0∞) ^ 2 * (edist x.1 y.1 ^ 2 + edist x.2 y.2 ^ 2) := by
    simp only [F, edist_eq_enorm_sub, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← pairDifference_sub, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    change ENNReal.ofReal (‖x.1 - y.1‖ ^ 2 + ‖pairDifference (x.2 - y.2)‖ ^ 2) ≤ _
    rw [show (((2 : ℝ≥0) : ℝ≥0∞) ^ 2) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact ENNReal.ofReal_le_ofReal (by
      nlinarith only [pairDifference_norm_sq (x.2 - y.2), sq_nonneg ‖x.1 - y.1‖,
        sq_nonneg ‖x.2 - y.2‖])
  exact (Bg.CoupledWithinCalculus.proof.{0, 0, 0, 0} _
    (EuclideanSpace ℝ (Fin (J + J) × Fin n))
    (EuclideanSpace ℝ (Fin J × Fin n))).2.2.1 μ ν c 2 F hm hLip h

/-- On the projected white-noise side the pair subtraction performs the
deterministic profile subtraction, almost surely simultaneously on the family. -/
theorem pairDifference_noise {n J : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    (hd : IsLimitData P E W) (a b : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume) :
    (fun o => pairDifference (packedProjectedNoise E W (pairedFamily a b) o)) =ᵐ[P]
      packedProjectedNoise E W (fun i => a i - b i) := by
  filter_upwards [ae_all_iff.mpr fun i => FieldPaths.projectedNoise_sub hd (ha i) (hb i)]
    with o ho
  ext ij
  simp only [pairDifference, packedProjectedNoise, WithLp.ofLp_toLp, pairedFamily,
    Fin.addCases_left, Fin.addCases_right]
  exact (congrArg (fun v : Amb n => v ij.2) (ho ij.1)).symm

end

end SigmaModel.FieldCouplingProof
