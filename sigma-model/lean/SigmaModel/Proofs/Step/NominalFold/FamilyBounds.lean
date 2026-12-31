module

public import SigmaModel.Statements.Step.NominalFoldAssembly
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! Tested term-family budget calculus for nominal regularity (L2073, L2090). -/

public section

namespace SigmaModel.TermFamily

open scoped Classical

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
  {T : Periods G} {u s A B : ℝ} {F : TermFamily 𝕜 n G}

/-- Enlarge a tested anchored budget. -/
theorem NormLe.mono_budget (h : F.NormLe T r M u s A) (hab : A ≤ B) :
    F.NormLe T r M u s B := by
  obtain ⟨N, hN, hsum⟩ := h
  exact ⟨N, hN, fun o S => (hsum o S).trans hab⟩

/-- Multiplication by a scalar preserves locality and scales the anchored budget. -/
theorem const_mul_tested (hL : F.IsLocal T r u) (hN : F.NormLe T r M u s A) (c : 𝕜) :
    let H : TermFamily 𝕜 n G := fun o P E q => c * F o P E q
    H.IsLocal T r u ∧ H.NormLe T r M u s (‖c‖ * A) := by
  dsimp only
  obtain ⟨N, hN, hsum⟩ := hN
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun o P E => ‖c‖ * N o P E, ?_, ?_⟩
  · intro o P E h
    apply hL.supp o P E
    intro hz
    apply h
    funext q
    simp [hz]
  · intro o P E q q' hq
    exact congrArg (c * ·) (hL.isLocal o P E hq)
  · intro o P E g q
    exact congrArg (c * ·) (hL.invariant o P E g q)
  · intro o P E q hq m Z
    exact contDiffAt_const.mul (hL.smooth o P E q hq m Z)
  · intro o P E
    exact Tools.jetLe_const_mul c (hN o P E) (hL.smooth o P E)
  · intro o S
    calc
      _ = ‖c‖ * ∑ p ∈ S, Real.exp (s * T.load M p.1) * N o p.1 p.2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum o S) (norm_nonneg _)

/-- A single constant term at each anchor has the weighted norm of its key. -/
theorem constant_key_tested (P : G → Finset G) (E : G → Finset (EdgeOf G))
    (hP : ∀ o, o ∈ T.sites (E o) ∧ T.sites (E o) ⊆ P o ∧ T.Connected (P o))
    (c : 𝕜) (hbudget : ∀ o, Real.exp (s * T.load M (P o)) * ‖c‖ ≤ A) :
    let H : TermFamily 𝕜 n G := fun o Q D _ => if Q = P o ∧ D = E o then c else 0
    H.IsLocal T r u ∧ H.NormLe T r M u s A := by
  classical
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun o Q D => if Q = P o ∧ D = E o then ‖c‖ else 0, ?_, ?_⟩
  · intro o Q D h
    by_cases he : Q = P o ∧ D = E o
    · rw [he.1, he.2]
      exact hP o
    · exact (h (by funext q; simp [he])).elim
  · intro o Q D q q' _
    rfl
  · intro o Q D g q
    rfl
  · intro o Q D q hq m Z
    exact contDiffAt_const
  · intro o Q D
    by_cases he : Q = P o ∧ D = E o
    · simpa only [ite_eq_left he] using (Tools.jetLe_const (T := T) (r := r)
        (n := n) (u := u) (o := o) (E := D) c)
    · simpa only [ite_eq_right he] using (Tools.jetLe_zero (𝕜 := 𝕜) (T := T) (r := r)
        (n := n) (u := u) (o := o) (E := D))
  · intro o S
    calc
      _ = ∑ p ∈ S, if p = (P o, E o) then
          Real.exp (s * T.load M (P o)) * ‖c‖ else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases he : p = (P o, E o)
        · subst p
          simp
        · have hn : ¬ (p.1 = P o ∧ p.2 = E o) := by
            intro h
            exact he (Prod.ext h.1 h.2)
          simp [he, hn]
      _ ≤ _ := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact hbudget o
        · exact (by positivity : 0 ≤ Real.exp (s * T.load M (P o)) * ‖c‖).trans
            (hbudget o)

end SigmaModel.TermFamily
