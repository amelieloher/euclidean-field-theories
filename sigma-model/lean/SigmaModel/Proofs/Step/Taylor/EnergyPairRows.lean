module

public import SigmaModel.Proofs.Step.Taylor.EnergyPair
public import SigmaModel.Proofs.Step.Taylor.EnergyScaled

/-! Identification of the formal row energy with the restored pair energy (L1934, L2068). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ObsFold ChangeBoundsProof

private theorem originRows_eq {n : ℕ} (I : FormalInput Lattice Lattice)
    (R : Restoration ℝ n) (hT : I.coarse = Periods.plane) (Y : Lattice) :
    originRows I Y = Finset.univ ×ˢ R.star Y := by
  ext r
  obtain ⟨i, e, μ⟩ := r
  simp only [originRows, hT, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_product, ChangeBoundsProof.star_mem]
  constructor
  · rintro ⟨⟨j, ν, b⟩, hj⟩
    injection hj with hi he
    injection he with hbase hdir
    cases b
    · right
      simp [Periods.tip, Periods.plane, ← hdir, ← hbase]
    · left
      simpa using hbase.symm
  · intro h
    rcases h with h | h
    · exact ⟨(i, μ, true), by simp [h]⟩
    · refine ⟨(i, μ, false), ?_⟩
      change e + unitStep μ = Y at h
      change (i, (Y - unitStep μ, μ)) = (i, (e, μ))
      rw [← h, add_sub_cancel_right]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The row energy and the restored pair energy agree for a bounded field with finitely
supported differences, at one origin. -/
theorem rowEnergy_eq_pair {n : ℕ} (I : FormalInput Lattice Lattice) (R : Restoration ℝ n)
    (hT : I.coarse = Periods.plane) (hc₀ : I.c₀ = R.geom.c₀) (hc : 0 ≤ I.c₀)
    (hroot : ∀ e f : EdgeOf Lattice, I.ops.root' e f =
      R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2)
    (ha : AbsBound I.ops.root') (v : Lattice → E) {B : ℝ} (hB : ∀ x, ‖v x‖ ≤ B)
    (S : Finset (EdgeOf Lattice)) (hS : ∀ f ∉ S, edgeDifference v f = 0) :
    rowEnergy I v = pairEnergy R 0 v := by
  unfold rowEnergy
  rw [originRows_eq I R hT, pairEnergy_finite R 0 v S hS]
  simp only [FormalInput.rows', hT, FormalInput.bondWeight]
  change (1 / 2 : ℝ) * ∑ r ∈ Finset.univ ×ˢ R.star 0,
      coarseEndWeight Periods.plane r.2 0 * ‖∑' x, rowKer unitStep I.c₀ I.ops.root' r x • v x‖ ^ 2
    = _
  rw [energy_rows_pair I.ops.root' ha I.c₀ hc (R.star 0)
    (fun e => coarseEndWeight Periods.plane e 0) v hB]
  apply Finset.sum_congr rfl
  intro e _
  have hsum :
      (∑' p : EdgeOf Lattice × EdgeOf Lattice, (I.ops.root' e p.1 * I.ops.root' e p.2) *
        inner ℝ (edgeDifference v p.1) (edgeDifference v p.2)) =
        ∑ f ∈ S, ∑ h ∈ S, (I.ops.root' e f * I.ops.root' e h) *
          inner ℝ (edgeDifference v f) (edgeDifference v h) := by
    rw [tsum_eq_sum (s := S ×ˢ S)]
    · simp only [Finset.sum_product]
    · intro p hp
      simp only [Finset.mem_product, not_and_or] at hp
      rcases hp with h | h
      · rw [hS _ h, inner_zero_left, mul_zero]
      · rw [hS _ h, inner_zero_right, mul_zero]
  rw [hsum, hc₀]
  simp only [energyPairCoeff, ← hroot, mul_assoc, ← Finset.mul_sum, add_mul,
    Finset.sum_add_distrib]
  apply congrArg (fun a : ℝ => coarseEndWeight Periods.plane e 0 / 2 * a)
  have he :
      (∑ f ∈ S, ∑ h ∈ S, (if f = e ∧ h = e then R.geom.c₀ else 0) *
        inner ℝ (edgeDifference v f) (edgeDifference v h)) =
        R.geom.c₀ * ‖edgeDifference v e‖ ^ 2 := by
    simp only [ite_mul, zero_mul, ite_and]
    by_cases h : e ∈ S
    · simp [h]
    · simp [h, hS e h]
  rw [he]

end SigmaModel.ModelTaylorAux
