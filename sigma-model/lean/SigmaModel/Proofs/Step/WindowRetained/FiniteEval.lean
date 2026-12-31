module

public import SigmaModel.Proofs.Step.WindowRetained.NoisyEval
public import SigmaModel.Proofs.Step.WindowTail.Restriction

/-! Bounded-degree Gram series on a finite noise carrier have absolute evaluation
for every output and noise; LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical StepEvaluation

/-- Restriction to a leg set cannot increase the letter degree. -/
theorem degree_inWindow {X X' : Type} {F : Gram X X'} {d : ℕ}
    (hF : LetterDegree d F) (J : Finset (Leg X X')) : LetterDegree d (F.inWindow J) := by
  intro m hm
  rw [WindowTail.coeff_inWindow,hF m hm]
  split <;> rfl

/-- Finite support of the active letter evaluations gives absolute evaluation. -/
theorem noisy_hasEval {n d : ℕ} (X : StepData) (Y : Lattice) (Z : Lattice → Amb n)
    (A : Finset Lattice) (hA : ∀ x ∉ A, Z x = 0)
    (F : Gram Lattice Lattice) (hF : LetterDegree d F) (V : Config Lattice n) :
    F.HasEval (X.legs Y V Z) := by
  obtain ⟨S,hS⟩ := WindowTail.finite_eval hF (noisyAlphabet X Y A) (fun v => X.legs Y v Z)
    (fun s hs v => noisy_alphabet_zero X Y Z A hA s hs v)
  exact summable_of_ne_finset_zero (s := S) (fun m hm => by rw [(hS V).1 m hm,abs_zero])

end SigmaModel.WindowRetained
