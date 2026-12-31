module

public import SigmaModel.Proofs.Exp.Components.Partition
public import SigmaModel.Proofs.Exp.Tests.SelectionTests
public import SigmaModel.Proofs.Exp.Invariant.Proof
public import SigmaModel.Statements.Exp.ProductAssembly

/-! The component product of primitive weights (L1485, L1503–L1505). -/

public section

namespace SigmaModel
open Bg.Polymer Classical

namespace ExpComponents

/-- A test on a selection is equivalent to tests on each overlap component when
each marked bond has its endpoints in its assigning label. -/
theorem test_iff_components {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type}
    [AddCommGroup G] (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ)
    (houts : ∀ l, S.outs l ⊆ T.bondsIn (S.supp l))
    (V : Config G n) (D : Finset Λ) :
    S.test T u V D ↔ ∀ C ∈ components S.supp D, S.test T u V C := by
  constructor
  · intro h C hC
    obtain ⟨x,_,rfl⟩ := Gas.mem_components.mp hC
    constructor
    · intro f hf
      obtain ⟨a,ha,hfa⟩ := Finset.mem_biUnion.mp hf
      exact h.1 f (Finset.mem_biUnion.mpr ⟨a,Gas.component_subset x ha,hfa⟩)
    · intro f hf hlong
      obtain ⟨a,ha,hfa⟩ := Finset.mem_biUnion.mp hf
      have hfD : f ∈ S.graph T D :=
        Finset.mem_biUnion.mpr ⟨a,Gas.component_subset x ha,hfa⟩
      obtain ⟨b,hb,hfb⟩ := Finset.mem_biUnion.mp (h.2 f hfD hlong)
      have base_mem {l : Λ} (hf' : f ∈ T.bondsIn (S.supp l)) : f.1 ∈ S.supp l :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hf').1).1
      have hab : ¬ Disjoint (S.supp a) (S.supp b) :=
        Finset.not_disjoint_iff.mpr ⟨f.1,base_mem hfa,base_mem (houts b hfb)⟩
      exact Finset.mem_biUnion.mpr ⟨b,Gas.component_closed ha hb hab,hfb⟩
  · intro h
    have hD := Gas.component_union (supp := S.supp) (D := D)
    have hcover {a : Λ} (ha : a ∈ D) : ∃ C ∈ components S.supp D, a ∈ C := by
      rw [← hD, Finset.mem_biUnion] at ha
      exact ha
    constructor
    · intro f hf
      obtain ⟨a,ha,hfa⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨C,hC,haC⟩ := hcover ha
      exact (h C hC).1 f (Finset.mem_biUnion.mpr ⟨a,haC,hfa⟩)
    · intro f hf hlong
      obtain ⟨a,ha,hfa⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨C,hC,haC⟩ := hcover ha
      obtain ⟨b,hb,hfb⟩ := Finset.mem_biUnion.mp
        ((h C hC).2 f (Finset.mem_biUnion.mpr ⟨a,haC,hfa⟩) hlong)
      have hbD : b ∈ D := by
        rw [← hD]
        exact Finset.mem_biUnion.mpr ⟨C,hC,hb⟩
      exact Finset.mem_biUnion.mpr ⟨b,hbD,hfb⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem split_components (V : Config G' n) (D : Finset (StepLabel G G'))
    (hD : X.ValidSel D) (hV : X.selections.test X.T' X.u' V D)
    (hzero : X.selections.weight ∅ V = 1)
    (hsplit : ∀ C C', X.ValidSel C → X.ValidSel C' →
      Disjoint (supportUnion X.supp C) (supportUnion X.supp C') →
      X.selections.test X.T' X.u' V C → X.selections.test X.T' X.u' V C' →
      X.selections.weight (C ∪ C') V = X.selections.weight C V *
        X.selections.weight C' V) :
    X.selections.weight D V = ∏ C ∈ components X.supp D, X.selections.weight C V := by
  obtain ⟨_,_,hout,_,_,_,hvalid⟩ := SelectionTests.proof 𝕜 n G G' X
  have ht := test_iff_components X.selections X.T' X.u' hout V
  have hv (F : Finset (Finset (StepLabel G G'))) (hF : F ⊆ components X.supp D) :
      X.ValidSel (F.biUnion id) ∧ X.selections.test X.T' X.u' V (F.biUnion id) := by
    constructor
    · apply (hvalid _).mpr
      rw [Gas.components_subfamily hF]
      exact fun C hC => (hvalid D).mp hD C (hF hC)
    · apply (ht _).mpr
      change ∀ C ∈ components X.supp (F.biUnion id), X.selections.test X.T' X.u' V C
      rw [Gas.components_subfamily hF]
      exact fun C hC => (ht D).mp hV C (hF hC)
  have hp (F : Finset (Finset (StepLabel G G'))) (hF : F ⊆ components X.supp D) :
      X.selections.weight (F.biUnion id) V = ∏ C ∈ F, X.selections.weight C V := by
    induction F using Finset.induction_on with
    | empty => simpa using hzero
    | @insert C F hCF ih =>
      have hF' := (Finset.subset_insert C F).trans hF
      have hC := hF (Finset.mem_insert_self _ _)
      have hd : Disjoint (supportUnion X.supp C) (supportUnion X.supp (F.biUnion id)) := by
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        obtain ⟨l,hl,hxl⟩ := Finset.mem_biUnion.mp hx'
        obtain ⟨C',hC',hl'⟩ := Finset.mem_biUnion.mp hl
        exact Finset.disjoint_left.mp
          (Gas.component_supports_disjoint C hC C' (hF' hC') (fun he => hCF (he ▸ hC')))
          hx (Finset.mem_biUnion.mpr ⟨l,hl',hxl⟩)
      rw [Finset.biUnion_insert,id_eq,Finset.prod_insert hCF,
        hsplit C (F.biUnion id) ((hvalid D).mp hD C hC) (hv F hF').1 hd
          ((ht D).mp hV C hC) (hv F hF').2,ih hF']
  simpa only [Gas.component_union] using hp (components X.supp D) Finset.Subset.rfl

private theorem trivial_mono {n : ℕ}
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

end ExpComponents

theorem WeightComponents.proof_of (hSplit : WeightSplit.Stmt) : WeightComponents.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hs := hSplit n Cl hn hCl
  have hi := WeightInvariant.proof n Cl hn hCl
  refine (hs.and hn₂ hi (ExpComponents.trivial_mono _) (ExpComponents.trivial_mono _)).mono
    hn₂ ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ he hR V D hd hv
  obtain ⟨hs,hi⟩ := h 𝕜 G G' X r δ κ he hR
  exact ExpComponents.split_components X V D hd hv ((hi ∅).2.2 V)
    (fun C C' hC hC' hdisj ht ht' => hs C C' V hC hC' hdisj ht ht')

end SigmaModel
