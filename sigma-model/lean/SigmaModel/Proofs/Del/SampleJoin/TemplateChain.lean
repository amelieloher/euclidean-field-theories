module

public import SigmaModel.Proofs.Del.SampleJoin.Chain
public import SigmaModel.Defs.JoinCont.Path

/-!
# Finite sequence behind a continuum template for DelSampleJoin

Read the composite continuum path as a finite list of pieces with common
exterior, including both sides of each jump, P2:L4500–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set

private theorem insertion_agreesOff {ψ : ℝ → ℝ} {D R : ℝ} {S : Set E2}
    {a b : JoinContField} (h : JoinContInsertion ψ D R S a b) : EqOn b a Sᶜ := by
  obtain ⟨z, t, d, A, O, ht, hD, hD₁, hZ, hS, hprof, he, hgap⟩ := h
  exact he.symm.mono (compl_subset_compl.2 hZ)

/-- A template chain has a finite sequence of pieces, all with one fixed
exterior. The number of continuous pieces can exceed its number of jumps. -/
theorem template_finite_chain {ψ : ℝ → ℝ} {D R H : ℝ} {S : Set E2} {n : ℕ}
    {v w : JoinContField} (h : JoinContChain ψ D R S H n v w) :
    ∃ m : ℕ, ChainWithin
      (fun u => JoinContRegular R u ∧ joinContEnergy u (joinContDisk R) ≤ H ∧ EqOn u v Sᶜ)
      (fun _ a b => (∃ p, JoinContHomotopy R S H a b p) ∨
        JoinContInsertion ψ D R S a b ∨ JoinContInsertion ψ D R S b a)
      m m v w := by
  have go {k : ℕ} {a b : JoinContField} (h : JoinContChain ψ D R S H k a b)
      (ha : EqOn a v Sᶜ) :
      ∃ m : ℕ, ChainWithin
        (fun u => JoinContRegular R u ∧ joinContEnergy u (joinContDisk R) ≤ H ∧ EqOn u v Sᶜ)
        (fun _ a b => (∃ p, JoinContHomotopy R S H a b p) ∨
          JoinContInsertion ψ D R S a b ∨ JoinContInsertion ψ D R S b a)
        m m a b := by
    induction h with
    | refl hr he =>
      refine ⟨0, ?_⟩
      rw [Nat.cast_zero]
      apply ChainWithin.refl
      exact ⟨hr, he, ha⟩
    | hom p hp =>
      have h0 := hp.2.2.1 0 (by simp)
      have h1 := hp.2.2.1 1 (by simp)
      rw [hp.1] at h0
      rw [hp.2.1] at h1
      exact ⟨1, ChainWithin.single (by norm_num) ⟨h0.1, h0.2.2, ha⟩
        ⟨h1.1, h1.2.2, h1.2.1.trans ha⟩ (Or.inl ⟨p, hp⟩)⟩
    | jump ha' hb ea eb hi =>
      have he := hi.elim insertion_agreesOff (fun h => (insertion_agreesOff h).symm)
      exact ⟨1, ChainWithin.single (by norm_num) ⟨ha', ea, ha⟩
        ⟨hb, eb, he.trans ha⟩ (Or.inr hi)⟩
    | @trans v₁ v₂ v₃ m₁ m₂ _ _ ih₁ ih₂ =>
      obtain ⟨m, hm⟩ := ih₁ ha
      have hmid : EqOn v₂ v Sᶜ := by
        obtain ⟨f, l, _, hend, _, _, hf, _⟩ := hm
        exact hend ▸ (hf (Fin.last m)).2.2
      obtain ⟨m', hm'⟩ := ih₂ hmid
      exact ⟨m + m', by exact_mod_cast hm.trans hm'⟩
  exact go h (fun _ _ => rfl)

end SigmaModel.DelSampleJoin


