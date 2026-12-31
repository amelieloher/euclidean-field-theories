module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.PB1

/-!
# YMFlow.Lib.Haar.XU1

Library subject `Haar`: a lemma with the same type in an M2 and an M456 proof, copied here unchanged except for its
namespace. Sources:

- `YMFlow.M2.Proofs.HSForm` (`Hil.lean`: `memLp_emb`, this proof)
- `YMFlow.M456.Proofs.CubeProblem` (`Form.lean`: `memLp_emb`, another proof of the same type)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open MeasureTheory YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The triple `(𝖷, g, G)` of square-integrable components is square integrable. -/
theorem memLp_emb {ν : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)} {g : (ι → SU N) → ℝ}
    {G : (ι → SU N) → HS.TwoForm ι N} (hX : MemLp X 2 ν) (hg : MemLp g 2 ν) (hG : MemLp G 2 ν) :
    MemLp (emb X g G) 2 ν := by
  refine memLp_piLp_iff.2 fun j => ?_
  rcases j with c | k | ⟨a, b⟩
  · exact memLp_xc hX c
  · exact hg
  · exact memLp_twoForm hG a b

end YMFlow.Lib.Haar
