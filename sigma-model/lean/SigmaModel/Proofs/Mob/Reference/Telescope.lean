module

public import SigmaModel.Statements.Mob.Radial
public import SigmaModel.Proofs.Spin.Means.Telescope
public import SigmaModel.Proofs.Mob.Reference.Harmonic
public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! The prediction telescope for e.mob.ref (L5173–L5182),
on a history which may extend beyond the endpoint of the telescope. -/

public section

namespace SigmaModel.MobReferenceProof

open MeasureTheory SpinMeanProof CostAngleChord
open scoped NNReal ENNReal

noncomputable section

variable {n k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ} {X : TorusChain}
    {D : SpinPredictionData n 1 g b 0}

/-- Relative depth m, read on the history of length k. -/
def refTest (D : SpinPredictionData n 1 g b 0) (X : TorusChain) (k m : ℕ)
    (x : Lattice) (q : X.LocHistory k n) : Tensor n 1 :=
  if hm : m ≤ k then D.eval (X.per m) m x (q ⟨m, by omega⟩) else 0

theorem refTest_at {m : ℕ} (hm : m ≤ k) (x : Lattice) (q : X.LocHistory k n) :
    refTest D X k m x q = D.eval (X.per m) m x (q ⟨m, by omega⟩) := by
  simp [refTest, hm]

theorem refTest_zero {C : ℕ → Lattice → Lattice → ℝ} {B : ℕ → ℝ} {A : ℝ} {d : ℕ}
    (ht : SpinPredictionTests C B k A d D) (x : Lattice) (q : X.LocHistory k n) :
    refTest D X k 0 x q = harmonic 1 (q ⟨0, by omega⟩ ((X.per 0).proj x)) := by
  have hx : x ∈ spinPredWindow g b 0 0 x := spinWindow_centre x _
  have he := (ht 0 (by omega) x).2.2.1 rfl
    (spinRestrict (X.per 0) (spinPredWindow g b 0 0 x) (q ⟨0, by omega⟩)) ⟨x,hx⟩ rfl
  simpa [refTest, SpinPredictionData.eval, spinRestrict] using he

/-- Weighted unprojected prediction defects on the terminal history. -/
def refDefect (D : SpinPredictionData n 1 g b 0) (X : TorusChain) (k m : ℕ)
    (c : Lattice →₀ ℝ) (q : X.LocHistory k n) : Tensor n 1 :=
  c.sum fun x a => a • (refTest D X k m x q - D.factor m x • refTest D X k (m+1) x q)

theorem refDefect_at {m : ℕ} (hm : m < k) (c : Lattice →₀ ℝ) (q : X.LocHistory k n) :
    refDefect D X k m c q =
      c.sum (fun x a => a • D.defect X m x
        (q ⟨0+m, by omega⟩) (q ⟨0+m+1, by omega⟩)) := by
  simp only [refDefect, refTest_at hm.le, refTest_at (Nat.succ_le_of_lt hm),
    SpinPredictionData.defect]
  have he (u : ℕ) (i j : Fin (k+1)) (hij : i = j) (x : Lattice) :
      D.eval (X.per i) u x (q i) = D.eval (X.per j) u x (q j) := by rw [hij]
  have h₁ : (⟨m, by omega⟩ : Fin (k+1)) = ⟨0+m, by omega⟩ := by
    apply Fin.ext
    simp
  have h₂ : (⟨m+1, by omega⟩ : Fin (k+1)) = ⟨0+m+1, by omega⟩ := by
    apply Fin.ext
    simp
  simp_rw [he m _ _ h₁, he (m+1) _ _ h₂]

/-- The exact identity between the spin average and the sum of tensor defects. -/
theorem reference_telescope {L r : ℕ} (hL : 0 < L) (_hr : r ≤ k)
    {C : ℕ → Lattice → Lattice → ℝ} {B : ℕ → ℝ} {A Z : ℝ} {d : ℕ}
    (ht : SpinPredictionTests C B k A d D) (Y : Lattice) (q : X.LocHistory k n) :
    let S := spinDescendants (L^k) Y none
    let w := fun m x => D.amplitude m x / Z
    spinMeanVector 0 (L^k) Z X Y none (q ⟨0, by omega⟩) -
      Z⁻¹ • spinCellMean (L^k) Y none (fun x =>
        D.amplitude r x • (degreeOneIso n).symm (refTest D X k r x q)) =
      (degreeOneIso n).symm (∑ m ∈ Finset.range r,
        refDefect D X k m (averageCoefficients S (w m)) q) := by
  intro S w
  have hh := average_telescope S (descendants_nonempty (pow_pos hL k) Y none)
    (fun m x => refTest D X k m x q) D.factor r Z (0 : Tensor n 1)
  have hh' := congrArg (degreeOneIso n).symm hh
  simp only [sub_zero, map_add, map_smul, map_sum, refTest_zero ht,
    harmonic_one_eq, LinearIsometryEquiv.symm_apply_apply] at hh'
  have hterm : Z⁻¹ • spinCellMean (L^k) Y none (fun x =>
      D.amplitude r x • (degreeOneIso n).symm (refTest D X k r x q)) =
      (S.card : ℝ)⁻¹ • ∑ x ∈ S, w r x •
        (degreeOneIso n).symm (refTest D X k r x q) := by
    simp only [spinCellMean, S, w, div_eq_mul_inv]
    rw [smul_comm Z⁻¹, Finset.smul_sum (r := Z⁻¹)]
    simp only [smul_smul, mul_comm Z⁻¹]
  rw [hterm, sub_eq_iff_eq_add]
  apply Eq.trans _ (add_comm _ _)
  simpa only [spinMeanVector, spinCellMean, S, w, SpinPredictionData.amplitude,
    refDefect, map_sum] using hh'

end

end SigmaModel.MobReferenceProof
