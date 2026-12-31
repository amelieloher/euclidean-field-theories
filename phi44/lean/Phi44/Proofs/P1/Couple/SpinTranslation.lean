module

public import Phi44.Defs.S7.FirstEnergy

/-! The zero-field spin energy is invariant under the torus translations
of paper line 3348. -/

namespace Phi44.Proofs

/-- Translation invariance of the bare spin energy. -/
public theorem coupling_gibbsEnergy_translate {N : ℕ} [NeZero N] (mass g : ℝ)
    (y : TorusSite N) (φ : TorusField N) :
    gibbsEnergy N mass g (fun x => φ (x + y)) = gibbsEnergy N mass g φ := by
  simp only [gibbsEnergy, torusGrad]
  simpa only [add_right_comm] using
    Fintype.sum_equiv (Equiv.addRight y) _ (fun x =>
      1 / 2 * ∑ k, (φ (x + unitSite k) - φ x) ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4)
      (fun x => by dsimp)

end Phi44.Proofs
