module

public import SigmaModel.Proofs.Stable.Comparison.CoefficientNorm
public import SigmaModel.Statements.Bg.Laws.PolyDense

/-!
# Transport of coordinate polynomials (L6503–L6506, L6612–L6615)

Renaming the finite support of a polynomial through an injection preserves its
coefficient norm and does not increase its degree. Adapted from this repository's
`SigmaModel/Proofs/Reflection/Rayleigh/Polynomial.lean`.
-/

public section

open MvPolynomial

namespace SigmaModel.ReflectionComparison

/-- A site map injective on the support transports the polynomial to its image. -/
theorem spinPolynomial_transport {ι κ 𝕜 : Type*} [DecidableEq κ] [RCLike 𝕜] {n : ℕ}
    (A : Finset ι) (p : MvPolynomial (A × Fin n) 𝕜)
    {f : ι → κ} (hf : Set.InjOn f (A : Set ι)) :
    ∃ p' : MvPolynomial (A.image f × Fin n) 𝕜,
      p'.totalDegree ≤ p.totalDegree ∧ rotorCoeffNorm p' = rotorCoeffNorm p ∧
        ∀ q : Config κ n,
          Bg.spinPolynomial (A.image f) p' q = Bg.spinPolynomial A p (q ∘ f) := by
  classical
  let e (i : A × Fin n) : A.image f × Fin n :=
    (⟨f i.1, Finset.mem_image_of_mem f i.1.2⟩, i.2)
  have he : Function.Injective e := by
    intro i j h
    have h₁ : f i.1 = f j.1 := congrArg (fun x => x.1.val) h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (hf i.1.2 j.1.2 h₁)) h₂
  refine ⟨rename e p, totalDegree_rename_le _ _, ?_, fun q => ?_⟩
  · exact StableComparison.rotorCoeffNorm_rename e he p
  · rw [Bg.spinPolynomial, Bg.spinPolynomial, eval_rename]
    rfl

end SigmaModel.ReflectionComparison
