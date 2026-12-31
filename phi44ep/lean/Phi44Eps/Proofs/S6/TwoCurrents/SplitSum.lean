module

public import Phi44Eps.Proofs.S6.TwoCurrents.Split
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sums over currents, split at a set of sites

The currents on `𝒱` are the pairs of a function on the pairs that meet `U` and a current on `𝒱 ∖ U`; so a sum of products factorises.
-/

public section

open Finset

namespace Phi44Eps.Proofs.TwoCurrents

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A current is given by its values at the pairs that meet `U` and a current on the complement. -/
private noncomputable def splitEquiv (U : Finset V) : Current V ≃ ({e // Meets U e} → ℕ) × Current ↥Uᶜ :=
  (Equiv.piEquivPiSubtypeProd (Meets U) fun _ => ℕ).trans
    ((Equiv.refl _).prodCongr
      ((Equiv.ofBijective (fun e : Bond ↥Uᶜ => (⟨liftBond U e, (not_meets_iff _).2 ⟨e, rfl⟩⟩ : {e // ¬ Meets U e}))
        ⟨fun e e' h => liftBond_injective U (congrArg Subtype.val h), fun e => by
          obtain ⟨e', h⟩ := (not_meets_iff e.1).1 e.2
          exact ⟨e', Subtype.ext h⟩⟩).symm.arrowCongr (Equiv.refl ℕ)))

private theorem splitEquiv_apply (U : Finset V) (k : Current V) : splitEquiv U k = (fun e => k e.1, outer U k) := rfl

open Classical in
/-- A sum over all currents of a function of the part at `U` times a function of the part outside. -/
theorem exists_tsum_split (U : Finset V) (g : Current V → ℝ) : ∃ c : ℝ, ∀ h : Current ↥Uᶜ → ℝ,
    Summable (fun k => g (inner U k) * h (outer U k)) → ∑' k, g (inner U k) * h (outer U k) = c * ∑' b, h b := by
  let ext (a : {e // Meets U e} → ℕ) : Current V := fun e => if he : Meets U e then a ⟨e, he⟩ else 0
  refine ⟨∑' a, g (ext a), fun h hs => ?_⟩
  have hf (k : Current V) : g (inner U k) * h (outer U k) = (fun p : ({e // Meets U e} → ℕ) × Current ↥Uᶜ => g (ext p.1) * h p.2) (splitEquiv U k) := by
    rw [splitEquiv_apply]
    have : inner U k = ext fun e => k e.1 := by
      funext e
      by_cases he : Meets U e <;> simp [inner, ext, he]
    rw [this]
  simp only [hf] at hs ⊢
  have hs' : Summable fun p : ({e // Meets U e} → ℕ) × Current ↥Uᶜ => g (ext p.1) * h p.2 := (splitEquiv U).summable_iff.1 hs
  refine ((splitEquiv U).tsum_eq fun p : ({e // Meets U e} → ℕ) × Current ↥Uᶜ => g (ext p.1) * h p.2).trans ?_
  rw [hs'.tsum_prod, ← tsum_mul_right]
  refine tsum_congr fun a => ?_
  dsimp only
  rw [tsum_mul_left]

end Phi44Eps.Proofs.TwoCurrents
