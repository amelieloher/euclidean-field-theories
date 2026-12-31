module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Insert
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Map

/-!
# The derivative of a cumulant along a family of laws

Proofs of `PartitionCumulantDerivative.Stmt` (the formal identity) and of `JointCumulantFamilyDerivative.Stmt` (its case of moments).
-/

open Finset MeasureTheory

namespace Phi44Eps.Proofs

/-- The formal derivative of the partition sum: the additional index is `none : Option ι`. -/
public theorem partitionCumulantDerivative : PartitionCumulantDerivative.Stmt := by
  intro ι _ _ _ m M T s₀ hM hd
  let e : ι ↪ Option ι := Function.Embedding.some
  let N (s : ℝ) (B : Finset (Option ι)) : ℝ := m s (B.preimage e e.injective.injOn)
  have hN (s : ℝ) (Q : Finset ι) : N s (Q.map e) = m s Q := congrArg (m s) (preimage_map e Q)
  have ha : (none : Option ι) ∉ (univ : Finset ι).map e := by simp [e]
  have hu : insert none ((univ : Finset ι).map e) = univ := by
    ext o
    cases o <;> simp [e]
  have hsub (B : Finset (Option ι)) (hB : B ⊆ (univ : Finset ι).map e) (hne : B.Nonempty) :
      ∃ Q : Finset ι, Q.Nonempty ∧ Q.map e = B := by
    obtain ⟨Q, _, rfl⟩ := subset_map_iff.mp hB
    exact ⟨Q, map_nonempty.mp hne, rfl⟩
  have h := CumulantDerivative.hasDerivWithinAt_partitionSum (m := N) (M := M) (U := T) (t := s₀) ha
    (map_nonempty.mpr univ_nonempty)
    (fun B hB hne => by
      obtain ⟨Q, hQ, rfl⟩ := hsub B hB hne
      rw [hN, hM Q hQ])
    (fun B hB hne => by
      obtain ⟨Q, hQ, rfl⟩ := hsub B hB hne
      simp only [hN]
      rw [hM Q hQ, mul_comm (M {none})]
      exact hd Q hQ)
  rw [hu] at h
  simp only [CumulantDerivative.partitionSum_map e, hN] at h
  exact h

/-- The derivative of a joint cumulant along a family of laws is the joint cumulant with the entry `W` added. -/
public theorem jointCumulantFamilyDerivative : JointCumulantFamilyDerivative.Stmt := by
  intro Ω _ μ ι _ _ _ F W T s₀ hd
  let G : Option ι → Ω → ℝ := fun o => o.elim W F
  have hn (Q : Finset ι) : none ∉ Q.map Function.Embedding.some := by simp
  refine partitionCumulantDerivative ι (fun s Q => ∫ ω, ∏ i ∈ Q, F i ω ∂μ s) (fun B => ∫ ω, ∏ o ∈ B, G o ω ∂μ s₀) T s₀ ?_ ?_
  · intro Q _
    simp only [prod_map]
    rfl
  · intro Q hQ
    simp only [prod_insert (hn Q), prod_map, prod_singleton]
    have h := hd Q hQ
    simp only [mul_comm _ (W _)] at h
    exact h

end Phi44Eps.Proofs
