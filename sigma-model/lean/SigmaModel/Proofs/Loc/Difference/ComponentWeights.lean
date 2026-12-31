module

public import SigmaModel.Statements.Loc.CoverAssembly
public import SigmaModel.Proofs.Loc.Difference.Exploration

/-!
# LocRegionDifference, weights of switching components (L2958)

The next part must cover the root or a region currently occurring in just
one copy. All eligible parts at such a region share a single weight budget.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators Classical

abbrev SwitchPart (A : Type) := Bool × Finset A

/-- The two copies of the parts of a switching component. -/
@[expose] noncomputable def switchParts {A : Type}
    (π : Finset (Finset A) × Finset (Finset A)) : Finset (SwitchPart A) :=
  π.1.image (fun u => (true, u)) ∪ π.2.image (fun u => (false, u))

theorem mem_switchParts {A : Type} (π : Finset (Finset A) × Finset (Finset A))
    (b : Bool) (U : Finset A) : (b, U) ∈ switchParts π ↔ U ∈ (if b then π.1 else π.2) := by
  classical
  cases b <;> simp [switchParts, Finset.mem_image, Prod.mk.injEq]

private def covered {A : Type} (P : Finset (SwitchPart A)) (b : Bool) (x : A) : Prop :=
  ∃ U, (b, U) ∈ P ∧ x ∈ U

private def pending {A : Type} (a : A) (P : Finset (SwitchPart A)) (p : Bool × A) : Prop :=
  p.2 ≠ a ∧ covered P (!p.1) p.2 ∧ ¬ covered P p.1 p.2

@[expose] def switchPartEdge {A : Type} (W : Finset (SwitchPart A)) (p q : SwitchPart A) : Prop :=
  p ∈ W ∧ q ∈ W ∧ p.1 ≠ q.1 ∧ (p.2 ∩ q.2).Nonempty

private theorem not_other {p q : Bool} (h : p ≠ q) : (!q) = p := by
  cases p <;> cases q <;> simp_all

private theorem exists_pending {A : Type} {a : A} {P W : Finset (SwitchPart A)}
    (hPW : P ⊆ W) (hne : P ≠ W) (hp : P.Nonempty)
    (hfalse : ¬ covered W false a)
    (hunique : ∀ {b x U V}, (b, U) ∈ W → (b, V) ∈ W → x ∈ U → x ∈ V → U = V)
    (hconn : ∀ p ∈ W, ∀ q ∈ W, Relation.ReflTransGen (switchPartEdge W) p q) :
    ∃ p, pending a P p := by
  by_contra! h
  obtain ⟨p, hp⟩ := hp
  apply hne
  apply Finset.Subset.antisymm hPW
  intro q hq
  have hwalk := hconn p (hPW hp) q hq
  induction hwalk with
  | refl => exact hp
  | @tail v w _ hvw ih =>
      have hv := ih hvw.1
      obtain ⟨x, hx⟩ := hvw.2.2.2
      obtain ⟨hxv, hxw⟩ := Finset.mem_inter.mp hx
      have hxa : x ≠ a := by
        rintro rfl
        cases hvb : v.1
        · exact hfalse ⟨v.2, by rw [← hvb]; exact hvw.1, hxv⟩
        · have hwb := (not_other hvw.2.2.1.symm).symm
          rw [hvb] at hwb
          exact hfalse ⟨w.2, by
            rw [← (show w.1 = false from hwb)]
            exact hvw.2.1, hxw⟩
      have hvread : covered P (!w.1) x := by
        rw [not_other hvw.2.2.1]
        exact ⟨v.2, by simpa using hv, hxv⟩
      have hwread : covered P w.1 x := by
        by_contra hw
        exact h (w.1, x) ⟨hxa, hvread, hw⟩
      obtain ⟨U, hU, hxU⟩ := hwread
      have eq := hunique (hPW hU) (show (w.1, w.2) ∈ W from hvw.2.1) hxU hxw
      simpa [eq] using hU

private noncomputable def choices {A : Type} [Fintype A]
    (a : A) (P : Finset (SwitchPart A)) : Finset (SwitchPart A) :=
  if P = ∅ then Finset.univ.filter (fun p => p.1 = true ∧ a ∈ p.2)
  else if h : ∃ p, pending a P p then
    Finset.univ.filter (fun q => q.1 = h.choose.1 ∧ h.choose.2 ∈ q.2)
  else ∅

private theorem choices_disjoint {A : Type} [Fintype A] (a : A) (P : Finset (SwitchPart A)) :
    Disjoint (choices a P) P := by
  unfold choices
  split
  · simp_all
  split
  · rename_i h
    refine Finset.disjoint_left.mpr fun p hp hP => ?_
    obtain ⟨hc, hx⟩ := (Finset.mem_filter.mp hp).2
    exact h.choose_spec.2.2 ⟨p.2, by simpa [← hc] using hP, hx⟩
  · simp

private theorem choices_budget {A : Type} [Fintype A] (a : A) (B : Finset A → ℝ)
    (hbudget : ∀ x : A, ∑ U : Finset A, (if x ∈ U then B U else 0) ≤ 1)
    (P : Finset (SwitchPart A)) :
    ∑ p ∈ choices a P, B p.2 ≤ 1 := by
  have hrow (b : Bool) (x : A) :
      ∑ p : SwitchPart A with p.1 = b ∧ x ∈ p.2, B p.2 ≤ 1 := by
    have he : (Finset.univ.filter fun p : SwitchPart A => p.1 = b ∧ x ∈ p.2) =
        (Finset.univ.filter fun U : Finset A => x ∈ U).image (fun U => (b, U)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases p with ⟨c, U⟩
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hx⟩
        exact ⟨U, hx, rfl, rfl⟩
      · rintro ⟨V, hx, rfl, rfl⟩
        exact ⟨rfl, hx⟩
    rw [he, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h), Finset.sum_filter]
    exact hbudget x
  unfold choices
  split
  · exact hrow true a
  split
  · exact hrow _ _
  · simp

private theorem choices_step {A : Type} [Fintype A] {a : A} {P W : Finset (SwitchPart A)}
    (hPW : P ⊆ W) (hne : P ≠ W) (htrue : covered W true a) (hfalse : ¬ covered W false a)
    (hunique : ∀ {b x U V}, (b, U) ∈ W → (b, V) ∈ W → x ∈ U → x ∈ V → U = V)
    (hbalanced : ∀ b x, x ≠ a → covered W (!b) x → covered W b x)
    (hconn : ∀ p ∈ W, ∀ q ∈ W, Relation.ReflTransGen (switchPartEdge W) p q) :
    ∃! v, v ∈ choices a P ∧ v ∈ W := by
  have row (b : Bool) (x : A) (hr : covered W b x) :
      ∃! v : SwitchPart A, (v ∈ Finset.univ.filter (fun p => p.1 = b ∧ x ∈ p.2)) ∧ v ∈ W := by
    obtain ⟨U, hU, hx⟩ := hr
    refine ⟨(b, U), ⟨by simp [hx], hU⟩, ?_⟩
    rintro ⟨c, V⟩ ⟨hv, hw⟩
    obtain ⟨hc, hV⟩ := (Finset.mem_filter.mp hv).2
    change c = b at hc
    subst c
    exact congrArg (b, ·) (hunique hw hU hV hx)
  unfold choices
  split
  · exact row true a htrue
  · rename_i hp
    rw [dite_eq_left (exists_pending hPW hne (Finset.nonempty_iff_ne_empty.mpr hp)
      hfalse hunique hconn)]
    apply row
    have hpend := (exists_pending hPW hne (Finset.nonempty_iff_ne_empty.mpr hp)
      hfalse hunique hconn).choose_spec
    obtain ⟨U, hU, hxU⟩ := hpend.2.1
    exact hbalanced _ _ hpend.1 ⟨U, hPW hU, hxU⟩

private theorem choices_done {A : Type} [Fintype A] (a : A) (W : Finset (SwitchPart A))
    (htrue : covered W true a)
    (hbalanced : ∀ b x, x ≠ a → covered W (!b) x → covered W b x) :
    choices a W = ∅ := by
  have hne : W ≠ ∅ := by
    obtain ⟨U, hU, _⟩ := htrue
    exact Finset.nonempty_iff_ne_empty.mp ⟨(true, U), hU⟩
  have h : ¬ ∃ p, pending a W p := by
    rintro ⟨⟨b, x⟩, hx, hcov, hn⟩
    exact hn (hbalanced b x hx hcov)
  simp [choices, hne, h]

private theorem sum_component_part_weights {A : Type} [Fintype A] (a : A)
    (F : Finset (Finset (SwitchPart A))) (B : Finset A → ℝ) (hB : ∀ U, 0 ≤ B U)
    (hbudget : ∀ x : A, ∑ U : Finset A, (if x ∈ U then B U else 0) ≤ 1)
    (htrue : ∀ W ∈ F, covered W true a)
    (hfalse : ∀ W ∈ F, ¬ covered W false a)
    (hunique : ∀ W ∈ F, ∀ {b x U V}, (b, U) ∈ W → (b, V) ∈ W →
      x ∈ U → x ∈ V → U = V)
    (hbalanced : ∀ W ∈ F, ∀ b x, x ≠ a → covered W (!b) x → covered W b x)
    (hconn : ∀ W ∈ F, ∀ p ∈ W, ∀ q ∈ W, Relation.ReflTransGen (switchPartEdge W) p q) :
    ∑ W ∈ F, ∏ p ∈ W, B p.2 ≤ 1 :=
  exploration_sum_le_one F (fun p => B p.2) (choices a) (fun _ => hB _)
    (choices_budget a B hbudget) (choices_disjoint a)
    (fun W hW => choices_done a W (htrue W hW) (hbalanced W hW))
    (fun W hW _ hPW hne => choices_step hPW hne (htrue W hW) (hfalse W hW)
      (hunique W hW) (hbalanced W hW) (hconn W hW))

/-- The two coloured partitions have total weight at most one. -/
theorem switching_partition_weight_bound {A : Type} [Fintype A] (S : Finset A) (a : A)
    (B : Finset A → ℝ) (hB : ∀ U, 0 ≤ B U)
    (hbudget : ∀ x : A, ∑ U : Finset A, (if x ∈ U then B U else 0) ≤ 1) :
    ∑ π ∈ locSwitchComponents S a, (∏ U ∈ π.1, B U) * (∏ U ∈ π.2, B U) ≤ 1 := by
  let V (π : Finset (Finset A) × Finset (Finset A)) : Finset (SwitchPart A) :=
    switchParts π
  have hmem (π : Finset (Finset A) × Finset (Finset A)) (b : Bool) (U : Finset A) :
      (b, U) ∈ V π ↔ U ∈ (if b then π.1 else π.2) := by
    exact mem_switchParts π b U
  have hcov (π : Finset (Finset A) × Finset (Finset A)) (b : Bool) (x : A) :
      covered (V π) b x ↔ x ∈ (if b then π.1 else π.2).biUnion id := by
    simp only [covered, hmem, Finset.mem_biUnion, id_eq]
  have hinj : Function.Injective V := by
    intro π ρ he
    apply Prod.ext
    · ext U
      simpa using (hmem π true U).symm.trans (he ▸ hmem ρ true U)
    · ext U
      simpa using (hmem π false U).symm.trans (he ▸ hmem ρ false U)
  have hprod (π : Finset (Finset A) × Finset (Finset A)) :
      ∏ p ∈ V π, B p.2 = (∏ U ∈ π.1, B U) * (∏ U ∈ π.2, B U) := by
    have hd : Disjoint (π.1.image (fun u => (true, u))) (π.2.image (fun u => (false, u))) := by
      apply Finset.disjoint_left.mpr
      rintro p hp hq
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨W, _, he⟩ := Finset.mem_image.mp hq
      simp at he
    dsimp only [V, switchParts]
    rw [Finset.prod_union hd,
      Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h),
      Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  have hπ {π : Finset (Finset A) × Finset (Finset A)} (h : π ∈ locSwitchComponents S a) :
      a ∈ π.1.biUnion id ∧ π.1 ∈ locPartitions (π.1.biUnion id) ∧
      π.2 ∈ locPartitions ((π.1.biUnion id).erase a) ∧
      ∀ p ∈ V π, ∀ q ∈ V π, Relation.ReflTransGen (switchPartEdge (V π)) p q := by
    obtain ⟨ha, _, h₁, h₂, hc⟩ := (Finset.mem_filter.mp h).2
    exact ⟨ha, h₁, h₂, hc⟩
  have hpart {P : Finset (Finset A)} {U : Finset A} (h : P ∈ locPartitions U) :
      (P : Set (Finset A)).PairwiseDisjoint id ∧ P.biUnion id = U :=
    (Finset.mem_filter.mp h).2.2
  let F := (locSwitchComponents S a).image V
  calc
    _ = ∑ W ∈ F, ∏ p ∈ W, B p.2 := by
      dsimp only [F]
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_congr rfl (fun π _ => (hprod π).symm)
    _ ≤ 1 := by
      apply sum_component_part_weights a F B hB hbudget
      · intro W hW
        obtain ⟨π, hπm, rfl⟩ := Finset.mem_image.mp hW
        exact (hcov π true a).mpr (hπ hπm).1
      · intro W hW
        obtain ⟨π, hπm, rfl⟩ := Finset.mem_image.mp hW
        rw [hcov]
        change a ∉ π.2.biUnion id
        rw [(hpart (hπ hπm).2.2.1).2]
        exact Finset.notMem_erase _ _
      · intro W hW b x U U' hU hU' hx hx'
        obtain ⟨π, hπm, rfl⟩ := Finset.mem_image.mp hW
        rw [hmem] at hU hU'
        have hd : ((if b then π.1 else π.2 : Finset (Finset A)) :
            Set (Finset A)).PairwiseDisjoint id := by
          cases b
          · exact (hpart (hπ hπm).2.2.1).1
          · exact (hpart (hπ hπm).2.1).1
        by_contra hne
        exact Finset.disjoint_left.mp (hd hU hU' hne) hx hx'
      · intro W hW b x hxa
        obtain ⟨π, hπm, rfl⟩ := Finset.mem_image.mp hW
        have h₂ := (hpart (hπ hπm).2.2.1).2
        rw [hcov, hcov]
        cases b <;> simp_all [Finset.mem_erase]
      · intro W hW
        obtain ⟨π, hπm, rfl⟩ := Finset.mem_image.mp hW
        exact (hπ hπm).2.2.2

theorem switch_parts_prod {A : Type} (π : Finset (Finset A) × Finset (Finset A))
    (f : SwitchPart A → ℝ) :
    (∏ p : ↥(switchParts π), f p) =
      (∏ U ∈ π.1, f (true, U)) * (∏ U ∈ π.2, f (false, U)) := by
  classical
  rw [Finset.prod_coe_sort]
  unfold switchParts
  rw [Finset.prod_union, Finset.prod_image, Finset.prod_image]
  · intro u _ v _ h
    exact congrArg Prod.snd h
  · intro u _ v _ h
    exact congrArg Prod.snd h
  · apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨W, _, h⟩ := Finset.mem_image.mp hq
    simp at h

theorem switching_expanded_bound {A V : Type} [Fintype A] (S : Finset A) (a : A)
    (D : Finset A → Finset V) (J : Bool → V → ℝ) (w : V → ℝ) (g : Finset A → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ v, 0 ≤ w v)
    (hrow : ∀ x : A, ∑ U : Finset A, (if x ∈ U then ∑ v ∈ D U, w v else 0) ≤ 1)
    (hpoint : ∀ π ∈ locSwitchComponents S a,
      ∀ F ∈ Fintype.piFinset (fun p : ↥(switchParts π) => D p.val.2),
      g (π.1.biUnion id) *
        |(∏ p : ↥(switchParts π), J p.val.1 (F p)) -
          (∏ p : ↥(switchParts π), J (!p.val.1) (F p))| ≤
        B * ∏ p : ↥(switchParts π), w (F p)) (hg : ∀ U, 0 ≤ g U) :
    ∑ π ∈ locSwitchComponents S a, g (π.1.biUnion id) *
        |(∏ U ∈ π.1, ∑ v ∈ D U, J true v) * (∏ U ∈ π.2, ∑ v ∈ D U, J false v) -
          (∏ U ∈ π.1, ∑ v ∈ D U, J false v) * (∏ U ∈ π.2, ∑ v ∈ D U, J true v)| ≤ B := by
  let W := fun U => ∑ v ∈ D U, w v
  have hlocal (π) (hπ : π ∈ locSwitchComponents S a) :
      g (π.1.biUnion id) *
        |(∏ U ∈ π.1, ∑ v ∈ D U, J true v) * (∏ U ∈ π.2, ∑ v ∈ D U, J false v) -
          (∏ U ∈ π.1, ∑ v ∈ D U, J false v) * (∏ U ∈ π.2, ∑ v ∈ D U, J true v)| ≤
      B * ((∏ U ∈ π.1, W U) * (∏ U ∈ π.2, W U)) := by
    rw [← switch_parts_prod π (fun p => ∑ v ∈ D p.2, J p.1 v)]
    have hflip := switch_parts_prod π (fun p => ∑ v ∈ D p.2, J (!p.1) v)
    simp only [Bool.not_true, Bool.not_false] at hflip
    rw [← hflip]
    rw [← switch_parts_prod π (fun p => W p.2)]
    unfold W
    simp only [Finset.prod_univ_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hg _)).trans
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum (hpoint π hπ))
  refine (Finset.sum_le_sum hlocal).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (switching_partition_weight_bound S a W
    (fun U => Finset.sum_nonneg fun v _ => hw v) hrow) hB).trans_eq (mul_one _)

theorem switch_parts_sum {A : Type} (π : Finset (Finset A) × Finset (Finset A))
    (f : SwitchPart A → ℝ) :
    (∑ p : ↥(switchParts π), f p) =
      (∑ U ∈ π.1, f (true, U)) + (∑ U ∈ π.2, f (false, U)) := by
  classical
  rw [Finset.sum_coe_sort]
  unfold switchParts
  rw [Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · intro u _ v _ h
    exact congrArg Prod.snd h
  · intro u _ v _ h
    exact congrArg Prod.snd h
  · apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨W, _, h⟩ := Finset.mem_image.mp hq
    simp at h

theorem switch_parts_region_sum_le {A : Type} [Fintype A] {S : Finset A} {a : A}
    {π : Finset (Finset A) × Finset (Finset A)} (hπ : π ∈ locSwitchComponents S a)
    (U : Finset A) (hU : π.1.biUnion id ⊆ U) (f : A → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (∑ p : ↥(switchParts π), ∑ r ∈ p.val.2, f r) ≤ 2 * ∑ r ∈ U, f r := by
  obtain ⟨_, _, h₁, h₂, _⟩ := (Finset.mem_filter.mp hπ).2
  have hp {P : Finset (Finset A)} {V : Finset A} (h : P ∈ locPartitions V) :
      (∑ p ∈ P, ∑ r ∈ p, f r) = ∑ r ∈ V, f r := by
    obtain ⟨_, hdisj, hV⟩ := (Finset.mem_filter.mp h).2
    rw [← hV, Finset.sum_biUnion hdisj]
    rfl
  rw [switch_parts_sum π (fun p => ∑ r ∈ p.2, f r), hp h₁, hp h₂, two_mul]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg hU (fun r _ _ => hf r))
    (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans hU)
      (fun r _ _ => hf r))

theorem switching_max_weight {A V : Type} [Fintype A] (S : Finset A) (a : A)
    (D : Finset A → Finset V) (J : Bool → V → ℝ) (w : V → ℝ) (g : Finset A → ℝ)
    (E : ∀ π : Finset (Finset A) × Finset (Finset A), (↥(switchParts π) → V) → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hg : ∀ U, 0 ≤ g U)
    (hrow : ∀ x : A, ∑ U : Finset A, (if x ∈ U then ∑ v ∈ D U, w v else 0) ≤ 1)
    (hactive : ∀ π ∈ locSwitchComponents S a,
      ∀ F ∈ Fintype.piFinset (fun p : ↥(switchParts π) => D p.val.2),
      (∏ p : ↥(switchParts π), J p.val.1 (F p)) ≠
        (∏ p : ↥(switchParts π), J (!p.val.1) (F p)) →
      g (π.1.biUnion id) *
        |(∏ p : ↥(switchParts π), J p.val.1 (F p)) -
          (∏ p : ↥(switchParts π), J (!p.val.1) (F p))| ≤
        (2 * E π F) * ∏ p : ↥(switchParts π), w (F p)) :
    ∃ d : ℝ, 0 ≤ d ∧
      (∑ π ∈ locSwitchComponents S a, g (π.1.biUnion id) *
          |(∏ U ∈ π.1, ∑ v ∈ D U, J true v) * (∏ U ∈ π.2, ∑ v ∈ D U, J false v) -
            (∏ U ∈ π.1, ∑ v ∈ D U, J false v) * (∏ U ∈ π.2, ∑ v ∈ D U, J true v)|) ≤ 2 * d ∧
      (d ≠ 0 → ∃ π ∈ locSwitchComponents S a,
         ∃ F ∈ Fintype.piFinset (fun p : ↥(switchParts π) => D p.val.2),
           (∏ p : ↥(switchParts π), J p.val.1 (F p)) ≠
             (∏ p : ↥(switchParts π), J (!p.val.1) (F p)) ∧ d = E π F) := by
  let K := (locSwitchComponents S a).sigma
    (fun π => Fintype.piFinset (fun p : ↥(switchParts π) => D p.val.2))
  let active (P : ↥K) : Prop :=
    (∏ p : ↥(switchParts P.val.1), J p.val.1 (P.val.2 p)) ≠
      (∏ p : ↥(switchParts P.val.1), J (!p.val.1) (P.val.2 p))
  let X := insert 0 ((K.attach.filter active).image (fun P => E P.val.1 P.val.2))
  let d := X.max' ⟨0, Finset.mem_insert_self _ _⟩
  have hd : 0 ≤ d := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  refine ⟨d, hd, ?_, ?_⟩
  · apply switching_expanded_bound S a D J w g (2 * d) (by positivity) hw hrow _ hg
    intro π hπ F hF
    by_cases h : (∏ p : ↥(switchParts π), J p.val.1 (F p)) =
        (∏ p : ↥(switchParts π), J (!p.val.1) (F p))
    · rw [h, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ => hw (F p))
    have hP : Sigma.mk π F ∈ K := Finset.mem_sigma.mpr ⟨hπ, hF⟩
    have hmem : E π F ∈ X := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨⟨π, F⟩, hP⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩)
    exact (hactive π hπ F hF h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.le_max' _ _ hmem) (by norm_num))
      (Finset.prod_nonneg fun p _ => hw (F p)))
  · intro h
    have hdX : d ∈ X := Finset.max'_mem _ _
    obtain ⟨P, hP, he⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hdX).resolve_left h)
    obtain ⟨hπ, hF⟩ := Finset.mem_sigma.mp P.property
    exact ⟨P.val.1, hπ, P.val.2, hF, (Finset.mem_filter.mp hP).2, he.symm⟩

theorem switch_component_paths {A : Type} [Fintype A] {S : Finset A} {a : A}
    {π : Finset (Finset A) × Finset (Finset A)} (hπ : π ∈ locSwitchComponents S a) :
    ∀ p ∈ switchParts π, ∀ q ∈ switchParts π,
      Relation.ReflTransGen (switchPartEdge (switchParts π)) p q :=
  (Finset.mem_filter.mp hπ).2.2.2.2.2

theorem switch_component_root {A : Type} [Fintype A] {S : Finset A} {a : A}
    {π : Finset (Finset A) × Finset (Finset A)} (hπ : π ∈ locSwitchComponents S a) :
    ∃ p ∈ switchParts π, a ∈ p.2 := by
  obtain ⟨U, hU, haU⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hπ).2.1
  exact ⟨(true, U), (mem_switchParts π true U).mpr hU, haU⟩

theorem switch_component_union {A : Type} [Fintype A] {S : Finset A} {a : A}
    {π : Finset (Finset A) × Finset (Finset A)} (hπ : π ∈ locSwitchComponents S a) :
    a ∈ π.1.biUnion id ∧ π.1.biUnion id ⊆ S := by
  obtain ⟨ha, hU, _⟩ := (Finset.mem_filter.mp hπ).2
  exact ⟨ha, hU⟩

end SigmaModel.LocRegionDifference


