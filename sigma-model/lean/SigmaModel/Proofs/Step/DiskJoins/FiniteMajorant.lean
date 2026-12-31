module

public import SigmaModel.Defs.Step.DiskSplit
public import SigmaModel.Proofs.Count.TransferCover.FiniteJoin

/-! Finite-key cover join majorants for RestoredJoinMajorants (L7023–L7033). -/

public section

namespace SigmaModel

open Classical Finset Bg.Polymer

/-- A finite join fiber with uniformly bounded factors has a common summable envelope
on any parameter set. -/
theorem diskMajorized_joinCover {G I : Type} {n : ℕ} (U : Set ℂ)
    (supp : I → Finset G) (hf : ∀ P : Finset G, {l | supp l ⊆ P}.Finite)
    (K : ℂ → WeightFamily ℂ n G) (D : ℂ → I → Config G n → ℂ)
    (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n) (A B : ℝ)
    (hd : ∀ z ∈ U, ∀ l, ‖D z l V‖ ≤ A)
    (hk : ∀ z ∈ U, ∀ Q H, ‖K z Q H V‖ ≤ B) :
    DiskMajorized U (fun E z => joinCoverSummand (K z) supp (D z) P J E V) := by
  classical
  let S := (joinCover_finite_fiber supp hf P J).toFinset
  let C := max (Real.exp A + 1) B
  refine ⟨fun E => if E ∈ S then C ^ E.card else 0, ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := S) (fun E hE => ite_eq_right hE)
  · intro E z hz
    dsimp only
    unfold joinCoverSummand
    split
    · rename_i h
      have hE : E ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
      rw [ite_eq_left hE, norm_prod, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro x _
      cases x with
      | inl l =>
        change ‖NormedSpace.exp (D z l V) - 1‖ ≤ C
        rw [← Complex.exp_eq_exp_ℂ]
        calc
          ‖Complex.exp (D z l V) - 1‖ ≤ ‖Complex.exp (D z l V)‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
          _ ≤ Real.exp A + 1 := by
            rw [norm_one]
            exact add_le_add_left
              ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hd z hz l))) _
          _ ≤ C := le_max_left _ _
      | inr a =>
        exact (hk z hz a.1 a.2).trans (le_max_right _ _)
    · rw [norm_zero]
      split
      · exact pow_nonneg (le_trans (by positivity : 0 ≤ Real.exp A + 1) (le_max_left _ _)) _
      · exact le_rfl

end SigmaModel
