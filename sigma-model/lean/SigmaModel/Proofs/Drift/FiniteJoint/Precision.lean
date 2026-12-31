module

public import SigmaModel.Statements.Drift.FiniteParts
public import SigmaModel.Proofs.Drift.TorusIntegrals.Kinetic
import all SigmaModel.Proofs.Drift.TorusIntegrals.Kinetic
import all SigmaModel.Proofs.Model.Free.FreeInverse

/-!
# Positive precisions for DriftFiniteJointLaplace, L2217–2224

The pinned Schur form follows from the finite kinetic form having precisely
the constants as its kernel and the observation preserving constants.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftFiniteJoint

open Matrix

theorem positive_precisions {s : ℕ} [NeZero s] {F : FormClass}
    {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {Y : Type} [Fintype Y] [DecidableEq Y] (o : Y)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) :
    let K := DriftTorus.kinetic s κ
    let H := K + Qᵀ * Q
    H.PosDef ∧ (Bg.pinnedMatrix (1 - Q * H⁻¹ * Qᵀ) o).PosDef := by
  intro K H
  have hK : K.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
    · intro i j
      rw [star_trivial]
      exact DriftTorus.kinetic_symm κ (FreeStep.even_of_turn hκ.turn) j i
    · simpa only [star_trivial] using DriftTorus.kinetic_nonneg hκ
  have hker (x : Site s s → ℝ) : K *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ y, x y = c := by
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := DriftTorus.kinetic_constant hκ x hx
      exact ⟨c, congrFun hc⟩
    · rintro ⟨c, hc⟩
      funext y
      simp only [mulVec, dotProduct, hc, ← Finset.sum_mul, K,
        DriftTorus.kinetic_row_zero hκ, zero_mul, Pi.zero_apply]
  have hQ' : Q *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext y
    simpa only [mulVec, dotProduct, mul_one] using hQ y
  let : Nonempty Y := ⟨o⟩
  have hH : H.PosDef := add_gram_posDef hK hker Q hQ'
  obtain ⟨hS, hSker⟩ := schur_posSemidef_kernel hK hker Q hQ' hH
  refine ⟨hH, (Bg.PinnedGaussianKernel.proof _ o hS ?_ ?_).1⟩
  · intro y
    have h := (hSker (fun _ => 1)).mpr ⟨1, fun _ => rfl⟩
    simpa only [mulVec, dotProduct, mul_one, Pi.zero_apply] using congrFun h y
  · intro f hf
    obtain ⟨c, hc⟩ := (hSker f).mp hf
    exact ⟨c, funext hc⟩

end SigmaModel.DriftFiniteJoint
