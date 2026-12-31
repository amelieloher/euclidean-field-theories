module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Absolute kernel bounds from entrywise exponential decay, P2:L3240, L3288. -/

public section

namespace SigmaModel.PredMatrices

open ObsFold DriftHighPrediction

/-- Exponential entry bounds on the lattice imply uniform absolute row and column bounds. -/
theorem absBound_of_exp {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {K : Lattice → Lattice → ℝ}
    (hK : ∀ x y, |K x y| ≤ B * Real.exp (-a * stepNorm (x - y))) :
    AbsBound K := by
  let M := B * latticeExpSum a
  have hM : 0 ≤ M := mul_nonneg hB (latticeExpSum_pos ha).le
  have hdom (z : Lattice) :
      B * Real.exp (-a * stepNorm z) ≤ B * Real.exp (-a * euclNorm z) := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (ObsLoads.euclNorm_le_stepNorm z) (neg_nonpos.mpr ha.le))) hB
  have hs (e : Lattice ≃ Lattice) :
      Summable (fun z => B * Real.exp (-a * euclNorm (e z))) :=
    e.summable_iff.mpr ((lattice_exp_summable ha).mul_left B)
  have bound (f : Lattice → ℝ) (e : Lattice ≃ Lattice)
      (hf : ∀ z, |f z| ≤ B * Real.exp (-a * stepNorm (e z))) :
      Summable (fun z => ‖f z‖) ∧ (∑' z, ‖f z‖) ≤ M := by
    have hle (z : Lattice) : ‖f z‖ ≤ B * Real.exp (-a * euclNorm (e z)) := by
      rw [Real.norm_eq_abs]
      exact (hf z).trans (hdom (e z))
    have hf' := (hs e).of_nonneg_of_le (fun z => norm_nonneg (f z)) hle
    refine ⟨hf', (hf'.tsum_le_tsum hle (hs e)).trans_eq ?_⟩
    rw [e.tsum_eq (fun z => B * Real.exp (-a * euclNorm z)), tsum_mul_left]
    rfl
  refine ⟨M, M, hM, hM, ?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
  constructor
  · intro x
    exact bound (K x) ((Equiv.subRight x).trans (Equiv.neg Lattice)) (by
      intro y
      simpa [Equiv.subRight_apply, neg_sub] using hK x y)
  · intro y
    exact bound (fun x => K x y) (Equiv.subRight y) (by
      intro x
      simpa using hK x y)

end SigmaModel.PredMatrices
