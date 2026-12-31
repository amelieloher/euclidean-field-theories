module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.Foundations.Fnd.Fourier.Block

/-! Block averages of normalized waves, the linear identity used in paper line 3065. -/

namespace Phi44.Proofs

open Complex
open scoped Matrix

/-- The fine momentum with coordinate indices `j + N k` folding to the coarse index `j`. -/
public def covariance_aliasIndex {s N : ℕ} (j : TorusSite N) (k : Fin 4 → Fin s) :
    TorusSite (s * N) := fun c => (((j c).val + N * (k c).val : ℕ) : ZMod (s * N))

public theorem covariance_aliasIndex_val {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (c : Fin 4) :
    (covariance_aliasIndex j k c).val = (j c).val + N * (k c).val := by
  rw [covariance_aliasIndex, ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  calc
    _ < N + N * (k c).val := Nat.add_lt_add_right (j c).val_lt _
    _ = N * ((k c).val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ s * N := by rw [Nat.mul_comm s N]; exact Nat.mul_le_mul_left N (k c).isLt

end Phi44.Proofs
