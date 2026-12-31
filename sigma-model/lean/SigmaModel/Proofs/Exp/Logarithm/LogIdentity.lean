module

public import SigmaModel.Proofs.Exp.Gas.ComponentGas
public import SigmaModel.Proofs.Exp.Gas.BackgroundGasIdentity
public import SigmaModel.Proofs.Bg.Polymer.Gas.GasResummation
public import SigmaModel.Proofs.Bg.Polymer.Count.Regroup

/-!
# LogIdentity (L1687–L1693, L1701–L1719)

Split the component gas into marked and background families. The restricted
background exponential differs from the full one by the activated corrections.
Join those corrections to the marked family and regroup by signed-cover keys.
-/

public section

open Classical
namespace SigmaModel

open Bg.Polymer
namespace LogIdentity

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  [Fintype G] [Fintype Λ] (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ)

omit [Fintype G] [Fintype Λ] in
private theorem smooth_zero_outside (hS : S.IsLocal T u)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) (ho : o ∉ P) :
    S.smoothOut T u o P E V = 0 := by
  unfold Selections.smoothOut Selections.smoothPart
  split
  · have hz (c : Tuple (Finset Λ)) :
        S.smoothSummand T (fun _ => True) o P E c V = 0 := by
      unfold Selections.smoothSummand
      split
      · rename_i hc
        have ha (i : Fin (c.1 + 1)) (l : Λ) (hl : l ∈ c.2 i) : S.anchor l o = 0 := by
          by_contra hn
          apply ho
          rw [← hc.2.2.1]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
            ⟨l, hl, hS.anchor_mem l o hn⟩⟩
        have hsum : (∑ i, ∑ l ∈ c.2 i, S.anchor l o) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero (ha i)
        simp [Selections.tupleAnchor, hsum]
      · rfl
    simp [hz]
  · rfl

private noncomputable def exponent (V : Config G n) (B : Finset G) : 𝕜 :=
  -∑ o, ∑ P, ∑ E, if Disjoint P B ∧ T.Short u E V then S.smoothOut T u o P E V else 0

private noncomputable def correctionExponent (V : Config G n) (l : Selections.CorrKey G) : 𝕜 :=
  if T.Short u l.2 V then ∑ o ∈ l.1, S.smoothOut T u o l.1 l.2 V else 0

omit [Fintype Λ] in
private theorem exponent_eq (hS : S.IsLocal T u) (V : Config G n) (B : Finset G) :
    exponent S T u V B =
      -∑ l : Selections.CorrKey G, if Disjoint l.1 B then correctionExponent S T u V l else 0 := by
  unfold exponent correctionExponent
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset G))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro E _
  by_cases hd : Disjoint P B
  · by_cases ht : T.Short u E V
    · simp only [hd, ht, and_self, ite_true]
      symm
      exact Finset.sum_subset (Finset.subset_univ P) fun o _ ho =>
        smooth_zero_outside S T u hS o P E V ho
    · simp [hd, ht]
  · simp [hd]

omit [Fintype Λ] in
private theorem exp_restricted (hS : S.IsLocal T u) (V : Config G n)
    (D : Finset (Finset Λ)) :
    NormedSpace.exp (exponent S T u V (D.biUnion S.support)) =
      NormedSpace.exp (exponent S T u V ∅) *
        ∏ l ∈ Finset.univ.filter (fun l : Selections.CorrKey G =>
          ∃ C ∈ D, ¬Disjoint l.1 (S.support C)), (1 + S.corr T u l V) := by
  rw [exponent_eq S T u hS V, exponent_eq S T u hS V]
  simp only [Finset.disjoint_empty_right, ite_true]
  have hd (l : Selections.CorrKey G) :
      (¬Disjoint l.1 (D.biUnion S.support)) ↔ ∃ C ∈ D, ¬Disjoint l.1 (S.support C) := by
    rw [Finset.disjoint_biUnion_right]
    push Not
    rfl
  have hsum := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Selections.CorrKey G))
    (fun l => Disjoint l.1 (D.biUnion S.support)) (correctionExponent S T u V)
  rw [← Finset.sum_filter, ← hsum]
  have heq : (∑ l ∈ Finset.univ.filter (fun l : Selections.CorrKey G =>
      ∃ C ∈ D, ¬Disjoint l.1 (S.support C)), correctionExponent S T u V l) =
      ∑ l ∈ Finset.univ.filter (fun l => ¬Disjoint l.1 (D.biUnion S.support)),
        correctionExponent S T u V l := by
    congr 1
    ext l
    simp [hd]
  have hc (l : Selections.CorrKey G) :
      1 + S.corr T u l V = NormedSpace.exp (correctionExponent S T u V l) := by
    unfold Selections.corr correctionExponent
    ring
  simp_rw [hc]
  rw [← NormedSpace.exp_sum, heq, ← NormedSpace.exp_add]
  congr 1
  ring

private def componentGood (A : Finset (EdgeOf G)) (F : Finset (Finset Λ)) : Prop :=
  pairwiseDisjoint S.support F ∧ (∀ C ∈ F, connected S.supp C ∧ S.valid C) ∧
    F.biUnion S.outsOf = A

private def markedGood (A : Finset (EdgeOf G)) (D : Finset (Finset Λ)) : Prop :=
  pairwiseDisjoint S.support D ∧ (∀ C ∈ D, S.IsMember C) ∧ D.biUnion S.outsOf = A

private def backgroundGood (D B : Finset (Finset Λ)) : Prop :=
  pairwiseDisjoint S.support B ∧
    ∀ C ∈ B, S.IsBase C ∧ Disjoint (S.support C) (D.biUnion S.support)

omit [Fintype G] [Fintype Λ] in
private theorem support_ne (hS : S.IsLocal T u) {C : Finset Λ}
    (hc : connected S.supp C) : (S.support C).Nonempty := by
  obtain ⟨l, hl⟩ := hc.nonempty
  obtain ⟨x, hx⟩ := hS.supp_nonempty l
  exact ⟨x, Finset.mem_biUnion.mpr ⟨l, hl, hx⟩⟩

omit [Fintype G] [Fintype Λ] [AddCommGroup G] in
private theorem union_good (A : Finset (EdgeOf G)) {D B : Finset (Finset Λ)}
    (hd : markedGood S A D) (hb : backgroundGood S D B) :
    componentGood S A (D ∪ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC K hK hne
    rcases Finset.mem_union.mp hC with hC | hC <;>
      rcases Finset.mem_union.mp hK with hK | hK
    · exact hd.1 C hC K hK hne
    · exact ((Finset.disjoint_biUnion_right _ _ _).mp (hb.2 K hK).2 C hC).symm
    · exact (Finset.disjoint_biUnion_right _ _ _).mp (hb.2 C hC).2 K hK
    · exact hb.1 C hC K hK hne
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact ⟨(hd.2.1 C hC).1, (hd.2.1 C hC).2.1⟩
    · exact ⟨(hb.2 C hC).1.1, (hb.2 C hC).1.2.1⟩
  · ext f
    rw [← hd.2.2]
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨C, hC | hC, hf⟩
      · exact ⟨C, hC, hf⟩
      · simp [(hb.2 C hC).1.2.2] at hf
    · rintro ⟨C, hC, hf⟩
      exact ⟨C, Or.inl hC, hf⟩

omit [Fintype G] [Fintype Λ] [AddCommGroup G] in
private theorem filter_good (A : Finset (EdgeOf G)) {F : Finset (Finset Λ)}
    (hF : componentGood S A F) :
    markedGood S A (F.filter fun C => (S.outsOf C).Nonempty) ∧
      backgroundGood S (F.filter fun C => (S.outsOf C).Nonempty)
        (F.filter fun C => ¬(S.outsOf C).Nonempty) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro C hC K hK hne
    exact hF.1 C (Finset.mem_filter.mp hC).1 K (Finset.mem_filter.mp hK).1 hne
  · intro C hC
    exact ⟨(hF.2.1 C (Finset.mem_filter.mp hC).1).1,
      (hF.2.1 C (Finset.mem_filter.mp hC).1).2, (Finset.mem_filter.mp hC).2⟩
  · rw [← hF.2.2]
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨C, ⟨hCF, _⟩, hf⟩
      exact ⟨C, hCF, hf⟩
    · rintro ⟨C, hCF, hf⟩
      exact ⟨C, ⟨hCF, ⟨f, hf⟩⟩, hf⟩
  · intro C hC K hK hne
    exact hF.1 C (Finset.mem_filter.mp hC).1 K (Finset.mem_filter.mp hK).1 hne
  · intro C hC
    obtain ⟨hCF, hn⟩ := Finset.mem_filter.mp hC
    refine ⟨⟨(hF.2.1 C hCF).1, (hF.2.1 C hCF).2,
      Finset.not_nonempty_iff_eq_empty.mp hn⟩, ?_⟩
    rw [Finset.disjoint_biUnion_right]
    intro K hK
    obtain ⟨hKF, hk⟩ := Finset.mem_filter.mp hK
    exact hF.1 C hCF K hKF (fun h => hn (h ▸ hk))

private theorem sum_pairs {H R : Type} [Fintype H] [CommSemiring R]
    (a : H → Prop) (b : H → H → Prop) (w : H → R) :
    (∑ p ∈ Finset.univ.filter (fun p : H × H => a p.1 ∧ b p.1 p.2),
      w p.1 * w p.2) =
      ∑ D ∈ Finset.univ.filter a, w D * ∑ B ∈ Finset.univ.filter (b D), w B := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D _
  by_cases hd : a D
  · rw [ite_eq_left hd, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hb : b D B <;> simp [hd, hb]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun B _ => ite_eq_right (fun h => hd h.1)

private theorem split_gas (hS : S.IsLocal T u) (V : Config G n) :
    S.gas T u V =
      ∑ D ∈ Finset.univ.filter (markedGood S (Finset.univ.filter
        fun f => u < ‖T.diff V f‖)),
        (∏ C ∈ D, S.member T u C V) *
          ∑ B ∈ Finset.univ.filter (backgroundGood S D), ∏ C ∈ B, S.member T u C V := by
  rw [ComponentGas.proof _ _ _ _ S T u hS V]
  let A := Finset.univ.filter fun f => u < ‖T.diff V f‖
  let mark : Finset Λ → Prop := fun C => (S.outsOf C).Nonempty
  let w := fun C => S.member T u C V
  let good := fun p : Finset (Finset Λ) × Finset (Finset Λ) =>
    markedGood S A p.1 ∧ backgroundGood S p.1 p.2
  have hsplit :
      (∑ F ∈ Finset.univ.filter (componentGood S A), ∏ C ∈ F, w C) =
        ∑ p ∈ Finset.univ.filter good, (∏ C ∈ p.1, w C) * ∏ C ∈ p.2, w C := by
    have hrecover (F : Finset (Finset Λ)) :
        F.filter mark ∪ F.filter (fun C => ¬mark C) = F := by
      ext C
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj (F : Finset (Finset Λ)) :
        Disjoint (F.filter mark) (F.filter fun C => ¬mark C) := by
      rw [Finset.disjoint_left]
      intro C hC hK
      exact (Finset.mem_filter.mp hK).2 (Finset.mem_filter.mp hC).2
    apply Finset.sum_bij (fun F _ => (F.filter mark, F.filter fun C => ¬mark C))
    · intro F hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, filter_good S A
        (Finset.mem_filter.mp hF).2⟩
    · intro F _ K _ h
      exact (hrecover F).symm.trans ((congrArg (fun p => p.1 ∪ p.2) h).trans (hrecover K))
    · rintro ⟨D, B⟩ hp
      obtain ⟨hd, hb⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨D ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, union_good S A hd hb⟩, ?_⟩
      have hD : ∀ C ∈ D, mark C := fun C hC => (hd.2.1 C hC).2.2
      have hB : ∀ C ∈ B, ¬mark C := by
        intro C hC
        simp [mark, (hb.2 C hC).1.2.2]
      apply Prod.ext
      · ext C
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hC | hC, hm⟩
          · exact hC
          · exact (hB C hC hm).elim
        · intro hC
          exact ⟨Or.inl hC, hD C hC⟩
      · ext C
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hC | hC, hm⟩
          · exact (hm (hD C hC)).elim
          · exact hC
        · intro hC
          exact ⟨Or.inr hC, hB C hC⟩
    · intro F _
      rw [← Finset.prod_union (hdisj F), hrecover F]
  refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (hsplit.trans ?_)
  · ext F
    simp [componentGood, A]
  exact sum_pairs (markedGood S A) (backgroundGood S) (fun D => ∏ C ∈ D, w C)

private noncomputable def markedSupport (C : Finset Λ) : Finset G :=
  if S.IsMember C then S.support C else {0}

omit [Fintype G] [Fintype Λ] [AddCommGroup G] in
private theorem connected_congr_on {P : Type} {s t : P → Finset G} {D : Finset P}
    (h : ∀ x ∈ D, s x = t x) : connected s D ↔ connected t D := by
  unfold connected
  have he : (overlapGraph s).induce (D : Set P) = (overlapGraph t).induce (D : Set P) := by
    ext x y
    simp [overlapGraph, SimpleGraph.fromRel, h x.1 x.2, h y.1 y.2]
  rw [he]

private theorem resummation (hS : S.IsLocal T u) (V : Config G n)
    (A : Finset (EdgeOf G)) :
    (∑ D ∈ Finset.univ.filter (markedGood S A),
      (∏ C ∈ D, S.member T u C V) *
        ∏ l ∈ Finset.univ.filter (fun l : Selections.CorrKey G =>
          ∃ C ∈ D, ¬Disjoint l.1 (S.support C)), (1 + S.corr T u l V)) =
      ∑ F ∈ Finset.univ.filter (fun F =>
        pairwiseDisjoint (supportUnion S.joinSupp) F ∧
          (∀ D ∈ F, S.IsJoined D) ∧
          (F.biUnion Finset.toRight).biUnion S.outsOf = A),
        ∏ D ∈ F, ∏ x ∈ D, Sum.elim (fun l => S.corr T u l V)
          (fun C => S.member T u C V) x := by
  let hs := markedSupport S
  let link := fun (l : Selections.CorrKey G) C => ¬Disjoint l.1 (hs C)
  let good := fun D : Finset (Finset Λ) =>
    (∀ C ∈ D, S.IsMember C) ∧ D.biUnion S.outsOf = A
  have hne (C : Finset Λ) : (hs C).Nonempty := by
    by_cases hm : S.IsMember C
    · simpa [hs, markedSupport, hm] using support_ne S T u hS hm.1
    · simp [hs, markedSupport, hm]
  have hhs {C : Finset Λ} (hm : S.IsMember C) : hs C = S.support C := by
    simp [hs, markedSupport, hm]
  have hpd (D : Finset (Finset Λ)) (hm : ∀ C ∈ D, S.IsMember C) :
      pairwiseDisjoint hs D ↔ pairwiseDisjoint S.support D := by
    unfold pairwiseDisjoint
    constructor <;> intro h C hC K hK hCK
    · simpa [hhs (hm C hC), hhs (hm K hK)] using h C hC K hK hCK
    · simpa [hhs (hm C hC), hhs (hm K hK)] using h C hC K hK hCK
  have hjoin (D : Finset (Selections.CorrKey G ⊕ Finset Λ))
      (hm : ∀ C ∈ D.toRight, S.IsMember C) :
      ∀ x ∈ D, Sum.elim Prod.fst hs x = S.joinSupp x := by
    rintro (l | C) hx
    · rfl
    · exact hhs (hm C (Finset.mem_toRight.mpr hx))
  have hsupport (D : Finset (Selections.CorrKey G ⊕ Finset Λ))
      (hm : ∀ C ∈ D.toRight, S.IsMember C) :
      supportUnion (Sum.elim Prod.fst hs) D = supportUnion S.joinSupp D := by
    unfold supportUnion
    exact Finset.biUnion_congr rfl (hjoin D hm)
  have hcover := Bg.GasResummation.proof Prod.fst hs link good
    (fun l => S.corr T u l V) (fun C => S.member T u C V) hne (fun _ _ h => h)
  dsimp only at hcover
  refine (Eq.trans ?_ (hcover.trans ?_))
  · apply Finset.sum_congr
    · ext D
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, markedGood, good]
      constructor
      · rintro ⟨hd, hm, ha⟩
        exact ⟨(hpd D hm).mpr hd, hm, ha⟩
      · rintro ⟨hd, hm, ha⟩
        exact ⟨(hpd D hm).mp hd, hm, ha⟩
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
      obtain ⟨_, hm, _⟩ := hD
      congr 1
      apply Finset.prod_congr
      · ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, link]
        constructor <;> rintro ⟨C, hC, hl⟩ <;>
          exact ⟨C, hC, by simpa [hhs (hm C hC)] using hl⟩
      · intros
        rfl
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good]
    simp only [Finset.ext_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hd, hv, hm, ha⟩
      have local_members (D : Finset (Selections.CorrKey G ⊕ Finset Λ))
          (hD : D ∈ F) : ∀ C ∈ D.toRight, S.IsMember C :=
        fun C hC => hm C ⟨D, hD, hC⟩
      refine ⟨?_, ?_, ha⟩
      · intro D hD K hK hne
        simpa [hsupport D (local_members D hD), hsupport K (local_members K hK)]
          using hd D hD K hK hne
      · intro D hD
        obtain ⟨hc, hp, hl⟩ := hv D hD
        have hmD := local_members D hD
        refine ⟨(connected_congr_on (hjoin D hmD)).mp hc, (hpd _ hmD).mp hp, hmD, ?_⟩
        intro l hL
        obtain ⟨C, hC, hLC⟩ := hl l hL
        exact ⟨C, hC, by simpa [link, hhs (hmD C hC)] using hLC⟩
    · rintro ⟨hd, hv, ha⟩
      have hmD (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) (hD : D ∈ F) :=
        (hv D hD).2.2.1
      refine ⟨?_, ?_, ?_, ha⟩
      · intro D hD K hK hne
        simpa [hsupport D (hmD D hD), hsupport K (hmD K hK)] using hd D hD K hK hne
      · intro D hD
        obtain ⟨hc, hp, hm, hl⟩ := hv D hD
        refine ⟨(connected_congr_on (hjoin D hm)).mpr hc, (hpd _ hm).mpr hp, ?_⟩
        intro l hL
        obtain ⟨C, hC, hLC⟩ := hl l hL
        exact ⟨C, hC, by simpa [link, hhs (hm C hC)] using hLC⟩
      · intro C hC
        obtain ⟨D, hD, hC⟩ := hC
        exact hmD D hD C hC

private noncomputable def joinedKey (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :
    Selections.CorrKey G :=
  (supportUnion S.joinSupp D, D.toRight.biUnion S.outsOf)

omit [Fintype G] [Fintype Λ] in
private theorem joined_key_nonempty (hS : S.IsLocal T u)
    {D : Finset (Selections.CorrKey G ⊕ Finset Λ)} (hD : S.IsJoined D) :
    (joinedKey S D).1.Nonempty ∧ (joinedKey S D).2.Nonempty := by
  obtain ⟨x, hx⟩ := hD.1.nonempty
  have hright : ∃ C, C ∈ D.toRight := by
    rcases (x : Selections.CorrKey G ⊕ Finset Λ) with l | C
    · obtain ⟨C, hC, _⟩ := hD.2.2.2 l (Finset.mem_toLeft.mpr hx)
      exact ⟨C, hC⟩
    · exact ⟨C, Finset.mem_toRight.mpr hx⟩
  obtain ⟨C, hC⟩ := hright
  have hm := hD.2.2.1 C hC
  obtain ⟨y, hy⟩ := support_ne S T u hS hm.1
  obtain ⟨f, hf⟩ := hm.2.2
  exact ⟨⟨y, Finset.mem_biUnion.mpr ⟨Sum.inr C, Finset.mem_toRight.mp hC, hy⟩⟩,
    ⟨f, Finset.mem_biUnion.mpr ⟨C, hC, hf⟩⟩⟩

omit [Fintype G] [Fintype Λ] [AddCommGroup G] in
private theorem valid_key_family {P : Type} (key : P → Selections.CorrKey G)
    (valid : P → Prop) (hkey : ∀ p, valid p → (key p).1.Nonempty ∧ (key p).2.Nonempty)
    (A : Finset (EdgeOf G)) (F : Finset P) (hv : ∀ p ∈ F, valid p) :
    (pairwiseDisjoint (fun p => (key p).1) F ∧ F.biUnion (fun p => (key p).2) = A) ↔
      Set.InjOn key (F : Set P) ∧ IsSignedCover A (F.image key) := by
  constructor
  · rintro ⟨hd, ha⟩
    have hi : Set.InjOn key (F : Set P) := by
      intro p hp q hq he
      by_contra hn
      have h := hd p hp q hq hn
      change Disjoint (key p).1 (key q).1 at h
      rw [he] at h
      obtain ⟨x, hx⟩ := (hkey q (hv q hq)).1
      exact Finset.disjoint_left.mp h hx hx
    refine ⟨hi, ?_, ?_, ?_⟩
    · intro k hk l hl hkl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
      exact hd p hp q hq (fun he => hkl (congrArg key he))
    · intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact (hkey p (hv p hp)).2
    · intro e
      rw [← ha, Finset.mem_biUnion]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hp, he⟩
        exact ⟨key p, ⟨p, hp, rfl⟩, he⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
        exact ⟨p, hp, he⟩
  · rintro ⟨hi, hd, _, ha⟩
    refine ⟨?_, ?_⟩
    · intro p hp q hq hn
      exact hd (Finset.mem_image.mpr ⟨p, hp, rfl⟩) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
        (fun he => hn (hi hp hq he))
    · ext e
      rw [Finset.mem_biUnion, ha]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hp, he⟩
        exact ⟨key p, ⟨p, hp, rfl⟩, he⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
        exact ⟨p, hp, he⟩

omit [Fintype Λ] [AddCommGroup G] in
private theorem regroup_valid {P R : Type} [Fintype P] [CommSemiring R]
    (key : P → Selections.CorrKey G) (valid : P → Prop)
    (hkey : ∀ p, valid p → (key p).1.Nonempty ∧ (key p).2.Nonempty)
    (A : Finset (EdgeOf G)) (w : P → R) :
    (∑ F ∈ Finset.univ.filter (fun F =>
      pairwiseDisjoint (fun p => (key p).1) F ∧ (∀ p ∈ F, valid p) ∧
        F.biUnion (fun p => (key p).2) = A), ∏ p ∈ F, w p) =
      ∑ K ∈ Finset.univ.filter (IsSignedCover A),
        ∏ k ∈ K, ∑ p, if valid p ∧ key p = k then w p else 0 := by
  let z := fun p => if valid p then w p else 0
  have hr := Bg.CoverRegroup.proof key z (IsSignedCover A)
  refine Eq.trans ?_ (hr.trans ?_)
  · rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro F _
    by_cases hv : ∀ p ∈ F, valid p
    · have he := valid_key_family key valid hkey A F hv
      have hprod : (∏ p ∈ F, z p) = ∏ p ∈ F, w p :=
        Finset.prod_congr rfl fun p hp => ite_eq_left (hv p hp)
      rw [hprod]
      by_cases hc : pairwiseDisjoint (fun p => (key p).1) F ∧
          F.biUnion (fun p => (key p).2) = A
      · rw [ite_eq_left ⟨hc.1, hv, hc.2⟩, ite_eq_left (he.mp hc)]
      · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.2⟩), ite_eq_right (fun h => hc (he.mpr h))]
    · have hz : (∏ p ∈ F, z p) = 0 := by
        dsimp only [z]
        rw [Finset.prod_ite_zero, ite_eq_right hv]
      rw [hz]
      simp [hv]
  · apply Finset.sum_congr rfl
    intro K _
    apply Finset.prod_congr rfl
    intro k _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hv : valid p <;> by_cases hk : key p = k <;> simp [z, hv, hk]

private theorem regroup_cover (hS : S.IsLocal T u) (V : Config G n) :
    (∑ F ∈ Finset.univ.filter (fun F =>
        pairwiseDisjoint (supportUnion S.joinSupp) F ∧
          (∀ D ∈ F, S.IsJoined D) ∧
          (F.biUnion Finset.toRight).biUnion S.outsOf =
            Finset.univ.filter fun f => u < ‖T.diff V f‖),
        ∏ D ∈ F, ∏ x ∈ D, Sum.elim (fun l => S.corr T u l V)
          (fun C => S.member T u C V) x) = T.coverSum (S.coverOut T u) u V := by
  let A := Finset.univ.filter fun f => u < ‖T.diff V f‖
  let w := fun D : Finset (Selections.CorrKey G ⊕ Finset Λ) =>
    ∏ x ∈ D, Sum.elim (fun l => S.corr T u l V) (fun C => S.member T u C V) x
  have h := regroup_valid (joinedKey S) S.IsJoined
    (fun D hD => joined_key_nonempty S T u hS hD) A w
  refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (h.trans ?_)
  · ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have he : (F.biUnion Finset.toRight).biUnion S.outsOf =
        F.biUnion (fun D => (joinedKey S D).2) := by
      ext f
      simp only [Finset.mem_biUnion, joinedKey]
      constructor
      · rintro ⟨C, ⟨D, hD, hC⟩, hf⟩
        exact ⟨D, hD, C, hC, hf⟩
      · rintro ⟨D, hD, C, hC, hf⟩
        exact ⟨C, ⟨D, hD, hC⟩, hf⟩
    rw [he]
    rfl
  · unfold Periods.coverSum
    apply Finset.sum_congr
    · ext K
      simp [A]
    · intro K _
      apply Finset.prod_congr rfl
      intro k _
      unfold Selections.coverOut
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro D _
      have he : (S.IsJoined D ∧ joinedKey S D = k) ↔
          S.IsJoined D ∧ supportUnion S.joinSupp D = k.1 ∧
            D.toRight.biUnion S.outsOf = k.2 := by
        simp [joinedKey, Prod.ext_iff]
      unfold Selections.coverSummand
      by_cases hv : S.IsJoined D ∧ joinedKey S D = k
      · rw [ite_eq_left hv, ite_eq_left (he.mp hv)]
      · rw [ite_eq_right hv, ite_eq_right (fun h => hv (he.mpr h))]

private theorem identity_at (hS : S.IsLocal T u) (V : Config G n)
    (hbg : ∀ B : Finset G,
      (∑ Γ ∈ (Finset.univ : Finset (Finset (Finset Λ))).filter (fun Γ =>
        pairwiseDisjoint S.support Γ ∧ ∀ C ∈ Γ, S.IsBase C ∧ Disjoint (S.support C) B),
        ∏ C ∈ Γ, S.member T u C V) = NormedSpace.exp (exponent S T u V B)) :
    S.gas T u V = NormedSpace.exp (exponent S T u V ∅) * T.coverSum (S.coverOut T u) u V := by
  rw [split_gas S T u hS V, ← regroup_cover S T u hS V,
    ← resummation S T u hS V, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  have hB :
      (∑ B ∈ Finset.univ.filter (backgroundGood S D), ∏ C ∈ B, S.member T u C V) =
        NormedSpace.exp (exponent S T u V (D.biUnion S.support)) := by
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (hbg (D.biUnion S.support))
    ext B
    simp [backgroundGood]
  rw [hB, exp_restricted S T u hS V D]
  ring

end LogIdentity

theorem LogIdentity.proof : LogIdentity.Stmt := by
  obtain ⟨s₁, hs₁, h⟩ := BackgroundGasIdentity.proof
  refine ⟨s₁, hs₁, fun r m => ?_⟩
  obtain ⟨C, N, hC, hbg⟩ := h r m
  refine ⟨C, N, hC, ?_⟩
  intro 𝕜 _ n G Λ _ _ _ S T u M Q X ε a hS hu hM hMX hQ hb hsite hsmall V
  have he := LogIdentity.identity_at S T u hS V
    (fun B => hbg 𝕜 n G Λ S T u M Q X ε a hS hu hM hMX hQ hb hsite hsmall B V)
  simpa [LogIdentity.exponent] using he

end SigmaModel
