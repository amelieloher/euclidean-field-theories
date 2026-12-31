module

public import SigmaModel.Proofs.Step.ChangeBounds.Budgets
public import SigmaModel.Proofs.Spin.Rough.Lift
public import SigmaModel.Proofs.Step.FoldTerm.Projection
public import SigmaModel.Proofs.Exp.LogSmooth.Structural

/-! Fold absolute coefficient majorants for the changes of masks (L2079, L2133). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  (T : Periods G)

theorem foldChanges_budget {M : ℕ} (hM : 0 < M) {s N : ℝ} (hs : 0 ≤ s)
    (F : ChangeFamily 𝕜 n Lattice) (a : Lattice → Finset Lattice → ℝ)
    (ha : ∀ o P, 0 ≤ a o P) (hv : ∀ o P V, ‖F o P V‖ ≤ a o P)
    (hb : ∀ o (S : Finset (Finset Lattice)),
      ∑ P ∈ S, Real.exp (s * Periods.plane.load M P) * a o P ≤ N) :
    ∃ b : G → Finset G → ℝ, (∀ o P, 0 ≤ b o P) ∧
      (∀ o P V, ‖T.foldChanges F o P V‖ ≤ b o P) ∧
      ∀ o (S : Finset (Finset G)), ∑ P ∈ S, Real.exp (s * T.load M P) * b o P ≤ N := by
  let k (P : Finset Lattice) := P.image T.proj
  let b (o : G) (P : Finset G) := ∑' Q : {Q // k Q = P}, a (T.lift o) Q.1
  have h (o : G) := group_budget k (a (T.lift o))
    (fun P => Real.exp (s * T.load M P)) N (ha _) (fun _ => Real.one_le_exp (by positivity))
    fun S => (Finset.sum_le_sum fun P _ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast SpinRough.load_proj_le T hM P) hs))
        (ha _ _)).trans (hb _ S)
  refine ⟨b, fun o P => tsum_nonneg fun Q => ha _ _, ?_, fun o => (h o).2⟩
  intro o P V
  have hS : Summable fun Q : {Q // k Q = P} => a (T.lift o) Q.1 := (h o).1.subtype _
  have hterm (Q : {Q // k Q = P}) :
      ‖F (T.lift o) Q.1 (fun x => V (T.proj x))‖ ≤ a (T.lift o) Q.1 := hv _ _ _
  have hsum := hS.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hS)

/-- The bound of an unmasked family on its short test region is inherited by its fold. -/
theorem foldTerms_values {M : ℕ} (hM : 0 < M) {u s N : ℝ} (hs : 0 ≤ s)
    (F : TermFamily 𝕜 n Lattice) (a : Lattice → Finset Lattice → Finset (EdgeOf Lattice) → ℝ)
    (ha : ∀ o P E, 0 ≤ a o P E)
    (hv : ∀ o P E V, Periods.plane.Short u E V → ‖F o P E V‖ ≤ a o P E)
    (hb : ∀ o (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))),
      ∑ p ∈ S, Real.exp (s * Periods.plane.load M p.1) * a o p.1 p.2 ≤ N) :
    ∃ b : G → Finset G → Finset (EdgeOf G) → ℝ, (∀ o P E, 0 ≤ b o P E) ∧
      (∀ o P E V, T.Short u E V → ‖T.foldTerms F o P E V‖ ≤ b o P E) ∧
      ∀ o (S : Finset (Finset G × Finset (EdgeOf G))),
        ∑ p ∈ S, Real.exp (s * T.load M p.1) * b o p.1 p.2 ≤ N := by
  let k (p : Finset Lattice × Finset (EdgeOf Lattice)) :=
    (p.1.image T.proj, p.2.image T.projEdge)
  let b (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :=
    ∑' p : {p // k p = (P, E)}, a (T.lift o) p.1.1 p.1.2
  have h (o : G) := group_budget k (fun p => a (T.lift o) p.1 p.2)
    (fun p => Real.exp (s * T.load M p.1)) N (fun _ => ha _ _ _)
    (fun _ => Real.one_le_exp (by positivity))
    fun S => (Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast SpinRough.load_proj_le T hM p.1) hs))
        (ha _ _ _)).trans (hb _ S)
  refine ⟨b, fun o P E => tsum_nonneg fun p => ha _ _ _, ?_, fun o => (h o).2⟩
  intro o P E V hV
  let e : {p : Finset Lattice × Finset (EdgeOf Lattice) //
      p.1.image T.proj = P ∧ p.2.image T.projEdge = E} ≃ {p // k p = (P,E)} :=
    Equiv.subtypeEquivRight fun p => by simp [k, Prod.ext_iff]
  unfold Periods.foldTerms
  have heq := e.tsum_eq (fun p => F (T.lift o) p.1.1 p.1.2 (fun x => V (T.proj x)))
  change (∑' p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
      p.1.image T.proj = P ∧ p.2.image T.projEdge = E},
      F (T.lift o) p.1.1 p.1.2 (fun x => V (T.proj x))) =
    (∑' p : {p // k p = (P,E)}, F (T.lift o) p.1.1 p.1.2 (fun x => V (T.proj x))) at heq
  rw [heq]
  -- The displayed series uses precisely the short graph on the projected key.
  have hS : Summable fun p : {p // k p = (P,E)} => a (T.lift o) p.1.1 p.1.2 :=
    (h o).1.subtype _
  have hterm (p : {p // k p = (P,E)}) :
      ‖F (T.lift o) p.1.1 p.1.2 (fun x => V (T.proj x))‖ ≤ a (T.lift o) p.1.1 p.1.2 := by
    apply hv
    intro f hf
    rw [T.diff_pullback]
    apply hV
    have he := congrArg Prod.snd p.property
    change p.1.2.image T.projEdge = E at he
    rw [← he]
    exact Finset.mem_image_of_mem _ hf
  have hsum := hS.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hS)

end SigmaModel.ChangeBudget
