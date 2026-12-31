module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupTelescope
public import SigmaModel.Proofs.Mob.RadialReduction.WindowBudget
public import SigmaModel.Proofs.Mob.RadialReduction.PeriodGeometry

/-!
# Support budgets for a merged tuple
L5227–L5235. A tuple of bounded rank has a uniformly bounded number of
groups and the projection of its union of supports is injective.
-/

public section

namespace SigmaModel.MobRadialReduction

open scoped Matrix

variable {I : Type} [DecidableEq I]

/-- A group partition has at most as many groups as slots. -/
theorem group_card_le {s : Finset I} {o : I → Lattice} {r : ℕ}
    {A : Finset (FactorGroup I)} (hA : GroupsCover s o (fun _ => 1) r A) :
    A.card ≤ s.card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro C hC
    exact hA.subset C hC (hA.anchor C hC)
  · intro C hC D hD he
    by_contra hne
    exact Finset.disjoint_left.mp (hA.disjoint C hC D hD hne) (hA.anchor C hC)
      (he ▸ hA.anchor D hD)

/-- The sum of sizes of the groups equals the number of original slots. -/
theorem group_card_sum {s : Finset I} {o : I → Lattice} {r : ℕ}
    {A : Finset (FactorGroup I)} (hA : GroupsCover s o (fun _ => 1) r A) :
    ∑ C ∈ A, C.1.card = s.card := by
  classical
  have hUnion : A.biUnion Prod.fst = s := by
    ext i
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨C,hC,hi⟩ => hA.subset C hC hi,fun hi => hA.covers i hi⟩
  rw [← hUnion,Finset.card_biUnion]
  intro C hC D hD hne
  exact hA.disjoint C hC D hD hne

omit [DecidableEq I] in
/-- The original centres lie in a coarse cell and all enlarged windows fit
in one lifted envelope. -/
theorem group_support_envelope {o : I → Lattice} {A : Finset (FactorGroup I)}
    {r D R : ℕ} (hcentre : ∀ C ∈ A, o C.2 ∈ spinWindow 0 D)
    (hrad : ∀ C ∈ A, 6*groupRadius (fun _ => 1) r C ≤ R) :
    groupSupport A o r ⊆ spinWindow 0 (D+R) := by
  intro x hx
  unfold groupSupport at hx
  obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
  have hc := hcentre C hC
  have hr : ((6*groupRadius (fun _ => 1) r C:ℕ):ℤ) ≤ R := by exact_mod_cast hrad C hC
  simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc] at hx hc ⊢
  intro j
  obtain ⟨h₁,h₂⟩ := hx j
  obtain ⟨h₃,h₄⟩ := hc j
  push_cast at *
  omega

end SigmaModel.MobRadialReduction
