module

public import SigmaModel.Proofs.Step.Taylor.EnergyRowsSum
public import SigmaModel.Proofs.Step.ChangeBounds.Graph

/-! Scalar coefficients of the restored energy and its pair representation (L2068–L2074). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ChangeBoundsProof

/-- The coefficient of the product of two bond differences, including the diagonal gradient term. -/
@[expose] noncomputable def energyPairCoeff {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    (e f h : EdgeOf Lattice) : ℝ :=
  coarseEndWeight Periods.plane e Y / 2 *
    ((if f = e ∧ h = e then R.geom.c₀ else 0) +
      R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
      R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2)

/-- Each raw energy atom is the coefficient times the corresponding bond product. -/
theorem squarePart_eq_pair {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    (e f h : EdgeOf Lattice) (V : Config Lattice n) :
    R.squarePart Y e f h V = energyPairCoeff R Y e f h *
      inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h) := by
  unfold Restoration.squarePart Restoration.rootPart energyPairCoeff
  by_cases hh : f = e ∧ h = e
  · obtain ⟨rfl, rfl⟩ := hh
    simp only [ite_true, and_self, real_inner_self_eq_norm_sq]
    ring
  · simp only [hh, ite_false, zero_add]

/-- Only the four incident bonds can serve as origins of the energy squares. -/
theorem coarseEndWeight_zero {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    {e : EdgeOf Lattice} (he : e ∉ R.star Y) :
    coarseEndWeight Periods.plane e Y = 0 := by
  have h := not_or.mp ((star_mem R Y e).not.mp he)
  simp [coarseEndWeight, h.1, h.2]

/-- Pair energy on a vector field at fixed origin. -/
@[expose] noncomputable def pairEnergy {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Lattice → E) : ℝ :=
  ∑' p : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
    energyPairCoeff R Y p.1 p.2.1 p.2.2 *
      inner ℝ (edgeDifference v p.2.1) (edgeDifference v p.2.2)

/-- For fields whose differences have finite support the pair energy is an explicit finite sum. -/
theorem pairEnergy_finite {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Lattice → E)
    (S : Finset (EdgeOf Lattice)) (hS : ∀ f ∉ S, edgeDifference v f = 0) :
    pairEnergy R Y v =
      ∑ e ∈ R.star Y, ∑ f ∈ S, ∑ h ∈ S, energyPairCoeff R Y e f h *
        inner ℝ (edgeDifference v f) (edgeDifference v h) := by
  unfold pairEnergy
  rw [tsum_eq_sum (s := R.star Y ×ˢ (S ×ˢ S))]
  · simp only [Finset.sum_product]
  · intro p hp
    simp only [Finset.mem_product, not_and_or] at hp
    rcases hp with he | hf | hh
    · simp [energyPairCoeff, coarseEndWeight_zero R Y he]
    · rw [hS _ hf, inner_zero_left, mul_zero]
    · rw [hS _ hh, inner_zero_right, mul_zero]

end SigmaModel.ModelTaylorAux

