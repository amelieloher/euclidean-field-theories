module

public import SigmaModel.Proofs.Step.DiskHolomorphic.CounterValues
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Cover values in RestoredDiskHolomorphic, L7023–L7030. -/

public section

namespace SigmaModel.DiskHolomorphic

open Classical Bg.Polymer

variable {n : ℕ} {U : Set ℂ} {X₀ : StepData} {D : ℂ → BulkPart ℂ n}
variable {e v : Amb n} (h : IsFrame e v)

variable {G : Type} [AddCommGroup G]

theorem fold_counter_holo (T : Periods G)
    (hc : ∀ Y P E V, DifferentiableOn ℂ
      (fun z => (X₀.restoration (D z) h).counter Y P E V) U)
    (hm : ∀ a ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
      ∀ (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n),
        DiskMajorized (Metric.ball a ε)
          (fun (p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
            p.1.image T.proj = P ∧ p.2.image T.projEdge = E}) z =>
            (X₀.restoration (D z) h).counter (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x)))) :
    ∀ Y P E V, DifferentiableOn ℂ
      (fun z => T.foldTerms (X₀.restoration (D z) h).counter Y P E V) U := by
  intro Y P E V
  unfold Periods.foldTerms
  apply DiskMajorized.differentiableOn_tsum
  · intro p
    exact hc (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x))
  · intro a ha
    obtain ⟨ε, hε, hsub, hm⟩ := hm a ha
    exact ⟨ε, hε, hsub, hm Y P E V⟩

theorem fold_change_holo (T : Periods G)
    (hm : ∀ a ∈ U, ∀ (Y : G) (P : Finset G) (V : Config G n),
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
        DiskMajorized (Metric.ball a ε)
          (fun (Q : {Q : Finset Lattice // Q.image T.proj = P}) z =>
            (X₀.restoration (D z) h).restChange (T.lift Y) Q.1 (fun x => V (T.proj x))) ∧
        (∀ Q : {Q : Finset Lattice // Q.image T.proj = P},
          DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).restChange (T.lift Y) Q.1
            (fun x => V (T.proj x))) U)) :
    ∀ Y P V, DifferentiableOn ℂ
      (fun z => T.foldChanges (X₀.restoration (D z) h).restChange Y P V) U := by
  intro Y P V
  unfold Periods.foldChanges
  by_cases hU : U.Nonempty
  · obtain ⟨a, ha⟩ := hU
    obtain ⟨_, _, _, _, hd⟩ := hm a ha Y P V
    apply DiskMajorized.differentiableOn_tsum hd
    intro a ha
    obtain ⟨ε, hε, hsub, hmajor, _⟩ := hm a ha Y P V
    exact ⟨ε, hε, hsub, hmajor⟩
  · intro z hz
    exact False.elim (hU ⟨z, hz⟩)

theorem change_holo (T : Periods G) (F : ℂ → TermFamily ℂ n G)
    (hf : ∀ Y P E V, DifferentiableOn ℂ (fun z => F z Y P E V) U)
    (hc : ∀ Y P E V, DifferentiableOn ℂ
      (fun z => T.foldTerms (X₀.restoration (D z) h).counter Y P E V) U)
    (hm : ∀ Y P V, DifferentiableOn ℂ
      (fun z => T.foldChanges (X₀.restoration (D z) h).restChange Y P V) U)
    (P : Finset G) (V : Config G n) :
    DifferentiableOn ℂ (fun z => (X₀.restoration (D z) h).changeOn T (F z) P V) U := by
  let R := fun z => X₀.restoration (D z) h
  change DifferentiableOn ℂ (fun z => ∑ Y ∈ P,
    ((F z - T.foldTerms (R z).counter).gatherChange T X₀.M' X₀.u' Y P V +
      T.foldChanges (R z).restChange Y P V)) U
  apply DifferentiableOn.fun_sum
  intro Y _
  apply DifferentiableOn.add _ (hm Y P V)
  by_cases hP : P = T.ball X₀.M' Y
  · simp only [TermFamily.gatherChange, ite_eq_left hP]
    apply DifferentiableOn.fun_sum
    intro Q _
    apply DifferentiableOn.fun_sum
    intro E _
    exact DifferentiableOn.mul (differentiableOn_const _) ((hf Y Q E V).sub (hc Y Q E V))
  · simpa only [TermFamily.gatherChange, ite_eq_right hP] using
      (differentiableOn_const (𝕜 := ℂ) (s := U) (0 : ℂ))

omit [AddCommGroup G] in
/-- Holomorphy of joined cover entries follows from holomorphy of their two inputs
and local majorants for the join series. -/
theorem joinCover_holo {I : Type} (supp : I → Finset G)
    (D : ℂ → I → Config G n → ℂ) (K : ℂ → WeightFamily ℂ n G)
    (hd : ∀ i V, DifferentiableOn ℂ (fun z => D z i V) U)
    (hk : ∀ P J V, DifferentiableOn ℂ (fun z => K z P J V) U)
    (hm : ∀ a ∈ U, ∀ P J V, ∃ ε : ℝ, 0 < ε ∧ Metric.ball a ε ⊆ U ∧
      DiskMajorized (Metric.ball a ε) (fun E z => joinCoverSummand (K z) supp (D z) P J E V)) :
    ∀ P J V, DifferentiableOn ℂ (fun z => joinCover (K z) supp (D z) P J V) U := by
  intro P J V
  unfold joinCover
  apply DiskMajorized.differentiableOn_tsum
  · intro E
    by_cases he : connected (Sum.elim supp Prod.fst) E ∧
      pairwiseDisjoint Prod.fst E.toRight ∧
      (∀ l ∈ E.toLeft, ∃ α ∈ E.toRight, ¬ Disjoint (supp l) α.1) ∧
      (∀ α ∈ E.toRight, α.2.Nonempty) ∧ supportUnion (Sum.elim supp Prod.fst) E = P ∧
      E.toRight.biUnion Prod.snd = J
    · simp only [joinCoverSummand, ite_eq_left he]
      apply DifferentiableOn.fun_finsetProd
      intro x _
      cases x with
      | inl i =>
        change DifferentiableOn ℂ (fun z => NormedSpace.exp (D z i V) - 1) U
        refine (((hd i V).cexp).sub (differentiableOn_const (1 : ℂ))).congr ?_
        intro z hz
        simp only [← Complex.exp_eq_exp_ℂ, Pi.sub_apply]
      | inr a => exact hk a.1 a.2 V
    · simp only [joinCoverSummand, ite_eq_right he]
      exact differentiableOn_const _
  · intro a ha
    exact hm a ha P J V

end SigmaModel.DiskHolomorphic



