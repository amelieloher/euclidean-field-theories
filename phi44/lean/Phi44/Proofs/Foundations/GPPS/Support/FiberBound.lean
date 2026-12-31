module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.EquivFin

/-! # Summing a weight estimate along bounded fibers -/

open scoped ENNReal

namespace Phi44.Proofs.GPPSSupport

public theorem tsum_le_of_fiber_bound {α β : Type} (f : α → β) (w : α → ℝ≥0∞)
    (v : β → ℝ≥0∞) (M : ℕ) (hw : ∀ a, w a ≤ v (f a))
    (hM : ∀ b : β, Nonempty ({a // f a = b} ↪ Fin M)) :
    (∑' a, w a) ≤ (M : ℝ≥0∞) * ∑' b, v b := by
  classical
  rw [← (Equiv.sigmaFiberEquiv f).tsum_eq, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro b
  let e := (hM b).some
  calc
    _ ≤ ∑' a : {a // f a = b}, v b := ENNReal.tsum_le_tsum fun a => by
      change w a.val ≤ v b
      simpa only [a.property] using hw a.val
    _ ≤ ∑' _ : Fin M, v b :=
      ENNReal.tsum_comp_le_tsum_of_injective e.injective (fun _ => v b)
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

public theorem fiber_embedding_of_card {α β : Type} [Fintype β]
    (e : α ↪ β) {M : ℕ} (hM : Fintype.card β ≤ M) :
    Nonempty (α ↪ Fin M) :=
  ⟨e.trans ((Fintype.equivFin β).toEmbedding.trans (Fin.castLEEmb hM))⟩

end Phi44.Proofs.GPPSSupport
