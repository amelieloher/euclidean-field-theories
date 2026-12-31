module

public import SigmaModel.Proofs.Mob.RadialReduction.Clusters
public import SigmaModel.Proofs.Mob.RadialReduction.Slots
public import SigmaModel.Proofs.Mob.RadialReduction.TestAlgebra
public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Proofs.Mob.RadialReduction.AverageProduct
public import SigmaModel.Proofs.Spin.Prediction.Coordinates

/-!
# Merging the actual tests
L5192–L5194. A partition of the original tensor slots represents a product
of local tests. Merging two groups gives exactly the same tensor coordinates.
-/

public section

namespace SigmaModel.MobRadialReduction

open Finset
open scoped ENNReal NNReal
open MeasureTheory Bg

noncomputable section

variable {I : Type} [DecidableEq I]

/-- A finite family indexed by the possible groups of original slots. Unused
groups are irrelevant, which allows ordinary finite products over the partition. -/
abbrev GroupTests (o : I → Lattice) (r n : ℕ) (B : ℝ) :=
  ∀ C : FactorGroup I,
    LocalTest (spinWindow (o C.2) (groupRadius (fun _ => 1) r C))
      n C.1.card 1 ((C.1.card : ℝ)*B)

/-- Read a tensor coordinate using the original tensor slot labels. -/
@[expose] def groupValue {o : I → Lattice} {r n : ℕ} {B : ℝ}
    (F : GroupTests o r n B) (C : FactorGroup I) (q : Lattice → Amb n) (J : I → Fin n) : ℝ :=
  (F C).test (fun y => q y.1) (fun j => J (slotEnum C.1 j).1)

private def includeWindow {S T : Finset Lattice} (h : S ⊆ T) : S → T :=
  fun x => ⟨x.1,h x.2⟩

private theorem includeWindow_injective {S T : Finset Lattice} (h : S ⊆ T) :
    Function.Injective (includeWindow h) :=
  fun _ _ hc => Subtype.ext (congrArg (fun y : T => y.1) hc)

private theorem radius_budget {r : ℕ} (C D : FactorGroup I) (hC : C.2 ∈ C.1)
    (hD : D.2 ∈ D.1) (hcd : Disjoint C.1 D.1) :
    12*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D) ≤
      groupRadius (fun _ => 1) r (C.1 ∪ D.1,C.2) := by
  have hC' := Finset.card_pos.mpr ⟨C.2,hC⟩
  have hD' := Finset.card_pos.mpr ⟨D.2,hD⟩
  simp only [groupRadius_one, card_union_of_disjoint hcd]
  rw [← Nat.add_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right r (merge_radius_budget hC' hD')

private theorem enlarge_window (o : Lattice) {r s : ℕ} (h : r ≤ s) :
    spinWindow o r ⊆ spinWindow o s := by
  intro x hx
  simp only [spinWindow, Fintype.mem_piFinset, mem_Icc] at hx ⊢
  intro i
  have h' : (r : ℤ) ≤ s := by exact_mod_cast h
  obtain ⟨h₁,h₂⟩ := hx i
  omega

/-- Merge two nearby groups, preserving the whole product in every coordinate. -/
theorem merge_group_tests {s : Finset I} {o : I → Lattice} {r n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) {A : Finset (FactorGroup I)}
    (hA : GroupsCover s o (fun _ => 1) r A) (F : GroupTests o r n B)
    {C D : FactorGroup I} (hC : C ∈ A) (hD : D ∈ A) (hne : C ≠ D)
    (hclose : o D.2 ∈ spinWindow (o C.2)
      (10*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D))) :
    ∃ F' : GroupTests o r n B, ∀ (q : Lattice → Amb n) (J : I → Fin n),
      (∏ E ∈ insert (C.1 ∪ D.1,C.2) ((A.erase C).erase D), groupValue F' E q J) =
      ∏ E ∈ A, groupValue F E q J := by
  classical
  let E : FactorGroup I := (C.1 ∪ D.1,C.2)
  let S := (spinWindow (o E.2) (groupRadius (fun _ => 1) r E))
  have hcd := hA.disjoint C hC D hD hne
  have hbig := (merge_window hclose).trans (enlarge_window _
    (radius_budget C D (hA.anchor C hC) (hA.anchor D hD) hcd))
  have hsubC : spinWindow (o C.2) (groupRadius (fun _ => 1) r C) ⊆ S :=
    subset_union_left.trans hbig
  have hsubD : spinWindow (o D.2) (groupRadius (fun _ => 1) r D) ⊆ S :=
    subset_union_right.trans hbig
  let Fc := (F C).restrict (by positivity) (includeWindow hsubC)
    (includeWindow_injective hsubC)
  let Fd := (F D).restrict (by positivity) (includeWindow hsubD)
    (includeWindow_injective hsubD)
  let H := Fc.join zero_le_one (by positivity) (by positivity) (slotSplit C.1 D.1 hcd) Fd
  have hcard : ((E.1.card : ℕ) : ℝ)*B =
      (C.1.card : ℝ)*B*1+1*((D.1.card : ℝ)*B) := by
    simp only [E,card_union_of_disjoint hcd,Nat.cast_add]
    ring
  let H' : LocalTest S n E.1.card 1 ((E.1.card : ℝ)*B) :=
    { test := H.test
      smooth := H.smooth
      equivariant := H.equivariant
      bound q := by simpa using H.bound q
      derivative q y := by simpa only [hcard] using H.derivative q y }
  let F' : GroupTests o r n B := fun K => if h : K = E then h.symm ▸ H' else F K
  refine ⟨F',?_⟩
  intro q J
  have hEq : F' E = H' := by simp [F']
  have hE : groupValue F' E q J = groupValue F C q J*groupValue F D q J := by
    unfold groupValue
    rw [hEq]
    dsimp only [H', H, Fc, Fd]
    rw [LocalTest.join_test, LocalTest.restrict_test, LocalTest.restrict_test]
    exact tensorJoin_slots C.1 D.1 hcd _ _ J
  have hEne : E ∉ (A.erase C).erase D := by
    intro h
    obtain ⟨hED,hEC,hEA⟩ := by
      simpa only [mem_erase, and_assoc] using h
    have hd := hA.disjoint C hC E hEA hEC.symm
    exact Finset.disjoint_left.mp hd (hA.anchor C hC)
      (mem_union_left _ (hA.anchor C hC))
  change (∏ x ∈ insert E ((A.erase C).erase D), groupValue F' x q J) = _
  rw [Finset.prod_insert hEne, hE]
  have hprod :
      (∏ x ∈ (A.erase C).erase D, groupValue F' x q J) =
        ∏ x ∈ (A.erase C).erase D, groupValue F x q J := by
    apply Finset.prod_congr rfl
    intro x hx
    have hxe : x ≠ E := fun he => hEne (he ▸ hx)
    unfold groupValue
    simp [F',hxe]
  rw [hprod, mul_assoc, mul_comm (groupValue F D q J),
    Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hne.symm,hD⟩),
    mul_comm, Finset.prod_erase_mul _ _ hC]

/-- Merge until all remaining groups are mutually separated. The tensor product
is unchanged in every original coordinate. -/
theorem separate_group_tests {s : Finset I} {o : I → Lattice} {r n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) {A : Finset (FactorGroup I)}
    (hA : GroupsCover s o (fun _ => 1) r A) (F : GroupTests o r n B) :
    ∃ A' : Finset (FactorGroup I), ∃ F' : GroupTests o r n B,
      GroupsCover s o (fun _ => 1) r A' ∧
      (∀ C ∈ A', ∀ D ∈ A', C ≠ D → o D.2 ∉ spinWindow (o C.2)
        (10*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D))) ∧
      ∀ (q : Lattice → Amb n) (J : I → Fin n),
        (∏ E ∈ A', groupValue F' E q J) = ∏ E ∈ A, groupValue F E q J := by
  classical
  let P := fun A' : Finset (FactorGroup I) =>
    ∃ F' : GroupTests o r n B, ∀ (q : Lattice → Amb n) (J : I → Fin n),
      (∏ E ∈ A', groupValue F' E q J) = ∏ E ∈ A, groupValue F E q J
  have hmerge : ∀ A', GroupsCover s o (fun _ => 1) r A' → P A' →
      ∀ C ∈ A', ∀ D ∈ A', C ≠ D → o D.2 ∈ spinWindow (o C.2)
        (10*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D)) →
        P (insert (C.1 ∪ D.1,C.2) ((A'.erase C).erase D)) := by
    intro A' hA' hP C hC D hD hCD hclose
    obtain ⟨F',he⟩ := hP
    obtain ⟨F'',he'⟩ := merge_group_tests hB hA' F' hC hD hCD hclose
    exact ⟨F'',fun q J => (he' q J).trans (he q J)⟩
  obtain ⟨A',hA',⟨F',he⟩,hsep⟩ := hA.exists_separated
    (fun _ => Nat.le_refl _) P ⟨F,fun _ _ => rfl⟩ hmerge
  exact ⟨A',F',hA',hsep,he⟩

/-- Once all original centres agree, separation leaves one group containing all slots. -/
theorem separated_single_group {s : Finset I} (hs : s.Nonempty)
    {o : I → Lattice} {r : ℕ} {A : Finset (FactorGroup I)}
    (hA : GroupsCover s o (fun _ => 1) r A)
    (hcentre : ∀ i ∈ s, ∀ j ∈ s, o i = o j)
    (hsep : ∀ C ∈ A, ∀ D ∈ A, C ≠ D → o D.2 ∉ spinWindow (o C.2)
      (10*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D))) :
    ∃ C : FactorGroup I, C.1 = s ∧ A = {C} := by
  classical
  obtain ⟨x,hx⟩ := hs
  obtain ⟨C,hC,hxC⟩ := hA.covers x hx
  have heq (D : FactorGroup I) (hD : D ∈ A) : D = C := by
    by_contra hne
    apply hsep D hD C hC hne
    rw [hcentre C.2 (hA.subset C hC (hA.anchor C hC))
      D.2 (hA.subset D hD (hA.anchor D hD))]
    exact spinWindow_centre _ _
  have hset : A = {C} := by
    ext D
    simp only [mem_singleton]
    exact ⟨heq D,fun h => h.symm ▸ hC⟩
  refine ⟨C,Finset.Subset.antisymm (hA.subset C hC) ?_,hset⟩
  intro y hy
  obtain ⟨D,hD,hyD⟩ := hA.covers y hy
  exact heq D hD ▸ hyD

/-- A parent window contracts the separation of centres by the grid side.
The bound is formulated directly for the lifted windows. -/
theorem parent_window {φ : ℝ → ℝ} {L R Q : ℕ} (hL : 0 < L)
    {x o : Lattice} (hx : x ∈ spinWindow o R) (hR : R ≤ L*Q) :
    (ordinaryGrid φ L).index x ∈ spinWindow ((ordinaryGrid φ L).index o) Q := by
  simp only [spinWindow, Fintype.mem_piFinset, mem_Icc] at hx ⊢
  intro μ
  have hindex (z : Lattice) : (ordinaryGrid φ L).index z μ = z μ / (L:ℤ) := by
    simpa [ancestor] using SpinMeanProof.ancestor_coord φ hL 0 1 z μ
  rw [hindex, hindex]
  obtain ⟨h₁,h₂⟩ := hx μ
  have hL' : 0 < (L:ℤ) := by exact_mod_cast hL
  have hR' : (R:ℤ) ≤ (L:ℤ)*Q := by exact_mod_cast hR
  have hlo : o μ + (L:ℤ)*(-(Q:ℤ)) ≤ x μ := by rw [mul_neg]; omega
  have hhi : x μ ≤ o μ+(L:ℤ)*Q := by omega
  have hlo' := Int.ediv_le_ediv hL' hlo
  have hhi' := Int.ediv_le_ediv hL' hhi
  rw [Int.add_mul_ediv_left _ _ hL'.ne'] at hlo' hhi'
  omega

/-- The cluster partition keeps its original-window containment after a parent
step. The large fixed side absorbs the possible change of the logarithmic radius. -/
theorem advance_cover {s : Finset I} {o : I → Lattice} {r r' : ℕ}
    {A : Finset (FactorGroup I)} (hA : GroupsCover s o (fun _ => 1) r A)
    (φ : ℝ → ℝ) {L : ℕ} (hL : 24576 ≤ L) (hr : r ≤ 1024*r') :
    GroupsCover s (fun i => (ordinaryGrid φ L).index (o i)) (fun _ => 1) r' A := by
  refine ⟨hA.anchor,hA.subset,hA.covers,hA.disjoint,?_⟩
  intro C hC x hx
  have hc := hA.anchor C hC
  have hcard : 1 ≤ C.1.card := card_pos.mpr ⟨C.2,hc⟩
  by_cases hc₁ : C.1.card ≤ 1
  · have hxe := card_le_one.mp hc₁ x hx C.2 hc
    subst x
    simp only [groupRadius_one, show C.1.card = 1 by omega, pow_one]
    exact subset_rfl
  have hcard₂ : 2 ≤ C.1.card := by omega
  let Q := 24^(C.1.card-1)*r'
  have hbudget : 24^C.1.card*r ≤ L*Q := by
    have he : 24^C.1.card = 24*24^(C.1.card-1) := by
      nth_rw 1 [show C.1.card = 1+(C.1.card-1) by omega]
      rw [pow_add, pow_one]
    rw [he]
    calc
      _ ≤ (24*24^(C.1.card-1))*(1024*r') := Nat.mul_le_mul_left _ hr
      _ = 24576*Q := by dsimp [Q]; ring
      _ ≤ L*Q := Nat.mul_le_mul_right _ hL
  have hxold : o x ∈ spinWindow (o C.2) (24^C.1.card*r) := by
    rw [← groupRadius_one]
    exact hA.contains C hC x hx (spinWindow_centre _ _)
  have hp := parent_window (φ := φ) (by omega : 0 < L) hxold hbudget
  intro y hy
  simp only [spinWindow, Fintype.mem_piFinset, mem_Icc] at hp hy ⊢
  have hsum : Q+24*r' ≤ 24^C.1.card*r' := by
    have hpow : 24 ≤ (24:ℕ)^(C.1.card-1) := by
      simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) (show 1 ≤ C.1.card-1 by omega))
    have hq : 24*r' ≤ Q := Nat.mul_le_mul_right _ hpow
    have he : 24^C.1.card*r' = 24*Q := by
      dsimp [Q]
      nth_rw 1 [show C.1.card = 1+(C.1.card-1) by omega]
      rw [pow_add,pow_one,Nat.mul_assoc]
    rw [he]
    omega
  intro i
  obtain ⟨h₁,h₂⟩ := hp i
  obtain ⟨h₃,h₄⟩ := hy i
  rw [groupRadius_one]
  have hsum' : (Q:ℤ)+24*r' ≤ (24^C.1.card:ℕ)*r' := by exact_mod_cast hsum
  push_cast at *
  omega

omit [DecidableEq I] in
/-- A prediction with the halved radius can be embedded into the full group
radius used at the next merging operation. -/
theorem group_output_radius_le (C : FactorGroup I) (b : ℝ) :
    spinOutputRadius ((24^C.1.card : ℕ):ℝ) b ≤ groupRadius (fun _ => 1) (spinRadius 1 b) C := by
  rw [groupRadius_one]
  unfold spinOutputRadius
  apply Nat.mul_le_mul_right
  apply Nat.ceil_le.mpr
  linarith [show 0 ≤ ((24^C.1.card : ℕ):ℝ) by positivity]

private def zero_local_test (S : Type) [Fintype S] [DecidableEq S] (n l : ℕ)
    (B : ℝ) : LocalTest S n l 1 B where
  test := fun _ => 0
  smooth := ⟨Set.univ,isOpen_univ,contDiff_const.contDiffOn,fun _ => Set.mem_univ _⟩
  equivariant := by intro g q; ext J; simp [Bg.tensorRot]
  bound := by simp
  derivative := by simp [spinSiteDeriv]

/-- Advance the tests once they have been predicted. Embedding into the full
radius preserves the values on all lifted inputs. -/
theorem embed_predicted_groups {o : I → Lattice} {n : ℕ} {B b b' : ℝ}
    {A : Finset (FactorGroup I)} (hB : 0 ≤ B) (hb : 0 ≤ b) (hbb : b ≤ B)
    (hcard : ∀ C ∈ A, 1 ≤ C.1.card)
    (Q : ∀ C ∈ A, LocalTest (spinWindow (o C.2)
      (spinOutputRadius ((24^C.1.card : ℕ):ℝ) b')) n C.1.card 1 b) :
    ∃ F : GroupTests o (spinRadius 1 b') n B,
      ∀ C (hC : C ∈ A) (q : Lattice → Amb n) (J : I → Fin n),
      groupValue F C q J =
        (Q C hC).test (fun y => q y.1) (fun j => J (slotEnum C.1 j).1) := by
  classical
  let P : ∀ C ∈ A, LocalTest (spinWindow (o C.2)
      (groupRadius (fun _ => 1) (spinRadius 1 b') C))
      n C.1.card 1 b := fun C hC =>
    (Q C hC).restrict hb (includeWindow (enlarge_window _ (group_output_radius_le C b')))
      (includeWindow_injective (enlarge_window _ (group_output_radius_le C b')))
  let F : GroupTests o (spinRadius 1 b') n B := fun C =>
    if hC : C ∈ A then
      { test := (P C hC).test
        smooth := (P C hC).smooth
        equivariant := (P C hC).equivariant
        bound := (P C hC).bound
        derivative := fun q y => (P C hC).derivative q y |>.trans
          (ENNReal.ofReal_le_ofReal (hbb.trans (by
            have hcard' : (1:ℝ) ≤ C.1.card := by exact_mod_cast hcard C hC
            nlinarith))) }
    else zero_local_test _ _ _ _
  refine ⟨F,?_⟩
  intro C hC q J
  unfold groupValue
  simp only [F,dite_eq_left hC,P,LocalTest.restrict_test,includeWindow]

private theorem cast_local_value {S : Type} [Fintype S] [DecidableEq S]
    {n l l' : ℕ} {B B' : ℝ} (hl : l = l') (hB : B = B')
    (F : LocalTest S n l 1 B) (q : S → Amb n) (J : Fin l' → Fin n) :
    (cast (by rw [hl,hB] : LocalTest S n l 1 B = LocalTest S n l' 1 B') F).test q J =
      F.test q (fun i => J (Fin.cast hl i)) := by
  subst l'
  subst B'
  rfl

/-- Start with one degree-one test per tensor slot. -/
theorem initial_group_tests {o : I → Lattice} {r n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (f : ∀ i : I, LocalTest (spinWindow (o i) r) n 1 1 B) :
    ∃ F : GroupTests o r n B,
      ∀ (s : Finset I) (q : Lattice → Amb n) (J : I → Fin n),
      (∏ C ∈ s.image (fun i => ({i},i)), groupValue F C q J) =
        ∏ i ∈ s, (f i).test (fun y => q y.1) (fun _ => J i) := by
  classical
  have hsub (i : I) : spinWindow (o i) r ⊆
      spinWindow (o i) (groupRadius (fun _ => 1) r ({i},i)) := by
    apply enlarge_window
    rw [groupRadius_one]
    simp
    omega
  let P (i : I) := (f i).restrict hB (includeWindow (hsub i))
    (includeWindow_injective (hsub i))
  let F : GroupTests o r n B := fun C =>
    if hC : C.1 = {C.2} then
      cast (by
        have he : C = ({C.2},C.2) := Prod.ext hC rfl
        rw [he]
        simp) (P C.2)
    else zero_local_test _ _ _ _
  refine ⟨F,?_⟩
  intro s q J
  rw [Finset.prod_image (fun x _ y _ h => congrArg Prod.snd h)]
  apply Finset.prod_congr rfl
  intro i _
  unfold groupValue
  simp only [F,dite_eq_left rfl, P]
  rw [cast_local_value (Finset.card_singleton i).symm
    (by rw [Finset.card_singleton,Nat.cast_one,one_mul])]
  rw [LocalTest.restrict_test]
  have he (j : Fin ({i} : Finset I).card) : (slotEnum {i} j).1 = i :=
    mem_singleton.mp (slotEnum {i} j).2
  simp only [he,includeWindow]

/-- Union of the lifted field supports of a group partition. -/
@[expose] def groupSupport (A : Finset (FactorGroup I)) (o : I → Lattice) (r : ℕ) :
    Finset Lattice :=
  A.biUnion fun C => spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C)

omit [DecidableEq I] in
private theorem support_inclusion {A : Finset (FactorGroup I)} {o : I → Lattice} {r : ℕ}
    {C : FactorGroup I} (hC : C ∈ A) :
    spinWindow (o C.2) (groupRadius (fun _ => 1) r C) ⊆ groupSupport A o r := by
  have h : spinWindow (o C.2) (groupRadius (fun _ => 1) r C) ⊆
      spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C) := enlarge_window _ (by omega)
  unfold groupSupport
  exact h.trans (Finset.subset_biUnion_of_mem
    (fun D => spinWindow (o D.2) (6*groupRadius (fun _ => 1) r D)) hC)

/-- The test of one group lifted from the plane to a period and read in the
specified tensor coordinate. -/
@[expose] def coordinate_read {G : Type} [AddCommGroup G] {o : I → Lattice} {r n : ℕ} {B : ℝ}
    (T : Periods G) (F : GroupTests o r n B) (C : FactorGroup I)
    (z : Lattice) (J : I → Fin n) (q : G → Amb n) : ℝ :=
  (F C).test (fun y => q (T.proj (z+y.1))) (fun i => J (slotEnum C.1 i).1)

omit [DecidableEq I] in
theorem coordinate_read_smooth {G : Type} [Fintype G] [AddCommGroup G]
    {o : I → Lattice} {r n : ℕ} {B : ℝ} (T : Periods G) (F : GroupTests o r n B)
    (C : FactorGroup I) (z : Lattice) (J : I → Fin n) :
    SpinCOne (coordinate_read T F C z J) := by
  exact SpinErrorFieldsBounds.restrict_cOne
    (fun y : spinWindow (o C.2) (groupRadius (fun _ => 1) r C) => T.proj (z+y.1))
    _ (SpinPredictionBounds.coordinate_test
      (F C).test (F C).smooth (fun i => J (slotEnum C.1 i).1)).1

omit [DecidableEq I] in
private theorem coordinate_read_deriv {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {o : I → Lattice} {r n : ℕ} {B : ℝ} (hB : 0 ≤ B) (T : Periods G)
    (F : GroupTests o r n B) (C : FactorGroup I) (z : Lattice) (J : I → Fin n)
    (hI : Function.Injective (fun y : spinWindow (o C.2) (groupRadius (fun _ => 1) r C) =>
      T.proj (z+y.1))) (q : Config G n) (x : G) :
    (spinSiteDeriv (coordinate_read T F C z J) q x).toReal ≤
      if x ∈ (spinWindow (o C.2) (groupRadius (fun _ => 1) r C)).image
        (fun y => T.proj (z+y)) then (C.1.card : ℝ)*B else 0 := by
  classical
  let ι := fun y : spinWindow (o C.2) (groupRadius (fun _ => 1) r C) => T.proj (z+y.1)
  let f := fun q => (F C).test q (fun i => J (slotEnum C.1 i).1)
  have hc := SpinPredictionBounds.coordinate_test (F C).test (F C).smooth
    (fun i => J (slotEnum C.1 i).1)
  have hd := SpinErrorFieldsBounds.siteDeriv_restrict_le ι f hc.1 q x
    (fun _ => (C.1.card:ℝ)*B) (fun _ => by positivity)
    (fun y => (hc.2 (fun z => q (ι z)) y).trans ((F C).derivative _ _))
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)] at ht
  refine ht.trans ?_
  by_cases hx : x ∈ (spinWindow (o C.2) (groupRadius (fun _ => 1) r C)).image
      (fun y => T.proj (z+y))
  · rw [ite_eq_left hx,Finset.sum_const,nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun y => ι y = x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hI ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)
  · have hempty : Finset.univ.filter (fun y => ι y = x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx (Finset.mem_image.mpr ⟨y.1,y.2,(Finset.mem_filter.mp hy).2⟩)
    rw [ite_eq_right hx,hempty,Finset.sum_empty]

open Classical in
/-- Averaging one prediction for all the separated groups, in one original
tensor coordinate. The premise on the fields is the scalar divergence conclusion
after correcting the output cutoff. -/
theorem average_group_step (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {G G' K : Type} [Fintype G] [Fintype G'] [AddCommGroup G] [AddCommGroup G']
      {n r r' : ℕ} {o o' : I → Lattice} {B B' : ℝ}
      (_hB : 0 ≤ B) (T : Periods G) (T' : Periods G')
      (A : Finset (FactorGroup I)) (F : GroupTests o r n B) (F' : GroupTests o' r' n B')
      (μ : Measure (Config G n × Config G' n)) [IsProbabilityMeasure μ]
      (π : Config G' n → Measure (Config G n)),
      (∀ h : Config G n × Config G' n → ℝ, Integrable h μ →
        (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q,v) ∂π v) ∂μ.map Prod.snd) →
      ∀ (s : Finset K), 0 < s.card →
      ∀ (z z' : K → Lattice) (J : I → Fin n) (U E M : ℝ),
      0 ≤ U → 0 ≤ E → 0 ≤ M →
      (∀ C ∈ A, ∀ D ∈ A, C ≠ D → o D.2 ∉ spinWindow (o C.2)
        (10*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D))) →
      (∀ x ∈ s, Set.InjOn (fun y => T.proj (z x+y)) (groupSupport A o r)) →
      (∀ x ∈ s, ∀ C ∈ A,
        ∃ (u : Config G n × Config G' n → G → Amb n) (err : Config G n × Config G' n → ℝ),
          StronglyMeasurable u ∧ SpinLpLe μ p err E ∧
          (∀ v, SpinWeakDivergence (π v) (fun q => u (q,v))
            (fun q => coordinate_read T F C (z x) J (ambientConfig q) -
              coordinate_read T' F' C (z' x) J (ambientConfig v) - err (q,v))) ∧
          ∀ q y, ‖u q y‖ ≤ if y ∈
            (spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C)).image
              (fun y => T.proj (z x+y)) then U else 0) →
      (∑ y : G, ((s.filter fun x => y ∈ (groupSupport A o r).image
          (fun y => T.proj (z x+y))).card : ℝ)^2 ≤ (s.card:ℝ)*M^2) →
      eLpNorm (fun q : Config G n × Config G' n => (s.card:ℝ)⁻¹ *
        ∑ x ∈ s, ((∏ C ∈ A, coordinate_read T F C (z x) J (ambientConfig q.1)) -
          ∏ C ∈ A, coordinate_read T' F' C (z' x) J (ambientConfig q.2)))
        (p:ℝ≥0∞) μ ≤ ENNReal.ofReal
          (C₀*(Real.sqrt ((A.card:ℝ)*U*(∑ C ∈ A, (C.1.card:ℝ)*B))*M /
            Real.sqrt s.card + (A.card:ℝ)*E)) := by
  classical
  obtain ⟨C₀,hC₀,havg⟩ := averaged_product_defect p hp
  refine ⟨C₀,hC₀,?_⟩
  intro G G' K _ _ _ _ n r r' o o' B B' hB T T' A F F' μ _ π hFub
    s hs z z' J U E M hU hE hM hsep hI hfields hcount
  let S := fun x => (groupSupport A o r).image (fun y => T.proj (z x+y))
  let f := fun x C => coordinate_read T F C (z x) J
  let q := fun x C (v : Config G' n) => coordinate_read T' F' C (z' x) J (ambientConfig v)
  let a := fun x C y => if y ∈ (spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C)).image
    (fun y => T.proj (z x+y)) then U else 0
  choose u err hm he hw ha using hfields
  let u' := fun x C => if hx : x ∈ s then if hC : C ∈ A then u x hx C hC else 0 else 0
  let err' := fun x C => if hx : x ∈ s then if hC : C ∈ A then err x hx C hC else 0 else 0
  have hwin (C : FactorGroup I) (hC : C ∈ A) :
      spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C) ⊆ groupSupport A o r :=
    by
      unfold groupSupport
      exact Finset.subset_biUnion_of_mem
        (fun D => spinWindow (o D.2) (6*groupRadius (fun _ => 1) r D)) hC
  have hI' (x : K) (hx : x ∈ s) (C : FactorGroup I) (hC : C ∈ A) :
      Function.Injective (fun y : spinWindow (o C.2) (groupRadius (fun _ => 1) r C) =>
        T.proj (z x+y.1)) := fun v w hvw => Subtype.ext
      (hI x hx (support_inclusion hC v.2) (support_inclusion hC w.2) hvw)
  apply havg μ π hFub s hs S (fun _ => A) f q u' err' a (fun _ _ => E)
    ((A.card:ℝ)*U) (∑ C ∈ A, (C.1.card:ℝ)*B) ((A.card:ℝ)*E) M
    (by positivity) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity) hM
  · intro x _ C _
    exact coordinate_read_smooth T F C (z x) J
  · intro x _ C _
    exact (SpinPredictionBounds.continuous_config
      (coordinate_read_smooth T' F' C (z' x) J)).stronglyMeasurable
  · intro x hx C hC
    simpa [u',hx,hC] using hm x hx C hC
  · intro x _ C _ v
    exact (PiLp.norm_apply_le _ _).trans ((F C).bound (fun y => v (T.proj (z x+y.1))))
  · intro x _ C _ v
    exact (PiLp.norm_apply_le _ _).trans ((F' C).bound (fun y => v (T'.proj (z' x+y.1))))
  · intro x hx C hC v
    simpa [u',err',hx,hC,f,q] using hw x hx C hC v
  · intro x hx C hC v y
    simpa [u',hx,hC,a] using ha x hx C hC v y
  · intro x hx C hC
    exact ⟨hE,by simpa [err',hx,hC] using he x hx C hC⟩
  · intro x hx C hC D hD hne v w
    let ι := fun y : spinWindow (o D.2) (groupRadius (fun _ => 1) r D) =>
      T.proj (z x+y.1)
    have hc := SpinPredictionBounds.coordinate_test (F D).test (F D).smooth
      (fun j => J (slotEnum D.1 j).1)
    apply derivative_restrict_eq_zero ι hc.1
    intro y
    have hy : ι y ∉ (spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C)).image
        (fun y => T.proj (z x+y)) := by
      intro hy
      obtain ⟨t,ht,hte⟩ := Finset.mem_image.mp hy
      have hEq : t = y.1 := hI x hx (hwin C hC ht) (support_inclusion hD y.2) hte
      exact Finset.disjoint_left.mp (separated_windows (hsep C hC D hD hne)).1
        ht (hEq ▸ y.2)
    have hz := ha x hx C hC (v,w) (ι y)
    rw [ite_eq_right hy] at hz
    exact norm_le_zero_iff.mp (by simpa only [u',dite_eq_left hx,dite_eq_left hC] using hz)
  · intro x _
    simp
  · intro x _ y
    by_cases hy : y ∈ S x
    · rw [ite_eq_left hy]
      calc
        _ ≤ ∑ _ ∈ A, U := Finset.sum_le_sum fun C _ => by dsimp [a]; split <;> linarith
        _ = _ := by simp
    · rw [ite_eq_right hy]
      apply Finset.sum_nonpos
      intro C hC
      have hh : y ∉ (spinWindow (o C.2) (6*groupRadius (fun _ => 1) r C)).image
        (fun y => T.proj (z x+y)) := fun hm => hy (Finset.image_subset_image (hwin C hC) hm)
      simpa only [a,ite_eq_right hh] using (le_rfl : (0:ℝ) ≤ 0)
  · intro x hx v y
    by_cases hy : y ∈ S x
    · rw [ite_eq_left hy]
      apply Finset.sum_le_sum
      intro C hC
      refine (coordinate_read_deriv hB T F C (z x) J (hI' x hx C hC) v y).trans ?_
      split
      · exact le_rfl
      · positivity
    · rw [ite_eq_right hy]
      apply Finset.sum_nonpos
      intro C hC
      have hh : y ∉ (spinWindow (o C.2) (groupRadius (fun _ => 1) r C)).image
        (fun y => T.proj (z x+y)) := fun hm =>
          hy (Finset.image_subset_image (support_inclusion hC) hm)
      simpa only [f,ite_eq_right hh] using
        coordinate_read_deriv hB T F C (z x) J (hI' x hx C hC) v y
  · simpa only [S] using hcount

end

end SigmaModel.MobRadialReduction
