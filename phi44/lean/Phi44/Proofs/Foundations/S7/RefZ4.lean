module

public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
public import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.Foundations.S7.RefZ4.InfiniteCompose
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.Foundations.S7.RefZ4.Reverse

/-!
# The reference chain on `ℤ⁴`

The lattice conditional means compose and satisfy the reverse covariance
identity of paper lines 608–611. The Fourier integral construction at line
790 includes the mass-zero case.
-/

namespace Phi44.Proofs

/-- Composition and reverse covariance for the reference chain on `ℤ⁴`. -/
public theorem referenceChainOnZ4 : Phi44.ReferenceChain.onZ4.Stmt := by
  intro b _ _ hb m ν hν t ht
  have hb₀ : 0 < (b : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b))
  have ht₀ : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ hb₁)⟩
  have ht₁ : (b : ℝ) ^ 2 * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hb₀.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hb₀.le).trans_eq (mul_inv_cancel₀ hb₀.ne')⟩
  exact ⟨referenceChainSymbolsIntegrable b m hν ht₀,
    referenceChainSymbolsIntegrable b (m + 1) hν ht₁,
    fun i hi => referenceChain_hasSum_compose b hb i m hi hν ht,
    referenceChain_hasSum_reverse b hb m hν ht⟩

end Phi44.Proofs
