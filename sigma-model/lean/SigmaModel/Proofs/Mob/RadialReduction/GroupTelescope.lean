module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupTests
public import SigmaModel.Proofs.Mob.RadialReduction.Telescope

/-!
# Telescoping the merged groups
L5192–L5220 and L5237–L5240. Perform the deterministic merging before each
observation, and retain the uniform estimate on every later period.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {I : Type} [DecidableEq I]

/-- A collection of separated tests covering the original slots. -/
abbrev GroupState (s : Finset I) (o : I → Lattice) (r n : ℕ) (B : ℝ) :=
  { AF : Finset (FactorGroup I) × GroupTests o r n B //
    GroupsCover s o (fun _ => 1) r AF.1 ∧
    ∀ C ∈ AF.1.1, ∀ D ∈ AF.1.1, C ≠ D → o D.2 ∉ spinWindow (o C.2)
      (10*(groupRadius (fun _ => 1) r C+groupRadius (fun _ => 1) r D)) }

/-- Read a product after merging, on a lifted configuration. -/
@[expose] def groupProduct {o : I → Lattice} {s : Finset I} {r n : ℕ} {B : ℝ}
    (F : GroupState s o r n B) (q : Lattice → Amb n) (J : I → Fin n) : ℝ :=
  ∏ C ∈ F.1.1, groupValue F.1.2 C q J

/-- Choose the initial separated state, retaining every original coordinate. -/
theorem start_state {s : Finset I} {o : I → Lattice} {r n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (f : ∀ i : I, LocalTest (spinWindow (o i) r) n 1 1 B) :
    ∃ F : GroupState s o r n B,
      ∀ q J, groupProduct F q J =
        ∏ i ∈ s, (f i).test (fun y => q y.1) (fun _ => J i) := by
  obtain ⟨F,hF⟩ := initial_group_tests hB f
  obtain ⟨A',F',hA',hsep,he⟩ := separate_group_tests hB
    (singleton_cover s o (fun _ => 1) r) F
  exact ⟨⟨⟨A',F'⟩,hA',hsep⟩,fun q J => (he q J).trans (hF s q J)⟩

/-- After taking the parent of every centre, embed the output predictions and
merge the new overlapping groups. -/
theorem next_state {s : Finset I} {o : I → Lattice} {r n L : ℕ} {B b b' : ℝ}
    (hB : 0 ≤ B) (hb : 0 ≤ b) (hbb : b ≤ B) (φ : ℝ → ℝ)
    (hL : 24576 ≤ L) (hr : r ≤ 1024*spinRadius 1 b')
    (F : GroupState s o r n B)
    (Q : ∀ C ∈ F.1.1, LocalTest (spinWindow ((ordinaryGrid φ L).index (o C.2))
      (spinOutputRadius ((24^C.1.card : ℕ):ℝ) b')) n C.1.card 1 b) :
    ∃ (G : GroupTests (fun i => (ordinaryGrid φ L).index (o i)) (spinRadius 1 b') n B)
      (F' : GroupState s (fun i => (ordinaryGrid φ L).index (o i)) (spinRadius 1 b') n B),
      (∀ C (hC : C ∈ F.1.1) (q : Lattice → Amb n) (J : I → Fin n),
        groupValue G C q J = (Q C hC).test (fun y => q y.1)
          (fun j => J (slotEnum C.1 j).1)) ∧
      ∀ q J, groupProduct F' q J = ∏ C ∈ F.1.1, groupValue G C q J := by
  have hC (C : FactorGroup I) (hC : C ∈ F.1.1) : 1 ≤ C.1.card :=
    Finset.card_pos.mpr ⟨C.2,F.2.1.anchor C hC⟩
  obtain ⟨G,hG⟩ := embed_predicted_groups (o := fun i => (ordinaryGrid φ L).index (o i))
    (n := n) (A := F.1.1) (b' := b') hB hb hbb hC Q
  have hcover := advance_cover (s := s) (o := o) (r := r) (A := F.1.1) F.2.1 φ hL hr
  obtain ⟨A',G',hA',hsep,he⟩ := separate_group_tests (s := s)
    (o := fun i => (ordinaryGrid φ L).index (o i)) (n := n) (r := spinRadius 1 b')
    (A := F.1.1) hB hcover G
  exact ⟨G,⟨⟨A',G'⟩,hA',hsep⟩,hG,he⟩

/-- With all centres equal the product is a single test in the original
tensor coordinates, up to enumerating the slots of the group. -/
theorem end_state {s : Finset I} {o : I → Lattice} {r n : ℕ} {B : ℝ}
    (hs : s.Nonempty) (F : GroupState s o r n B) (y : Lattice)
    (ho : ∀ i ∈ s, o i = y) :
    ∃ C : FactorGroup I, C.1 = s ∧ o C.2 = y ∧ F.1.1 = {C} ∧
      ∀ q J, groupProduct F q J =
        (F.1.2 C).test (fun v => q v.1) (fun j => J (slotEnum C.1 j).1) := by
  obtain ⟨C,hC,hA⟩ := separated_single_group hs F.2.1
    (fun i hi j hj => (ho i hi).trans (ho j hj).symm) F.2.2
  have hmem : C ∈ F.1.1 := by rw [hA]; simp
  have hcent := ho C.2 (F.2.1.subset C hmem (F.2.1.anchor C hmem))
  refine ⟨C,hC,hcent,hA,fun q J => ?_⟩
  unfold groupProduct groupValue
  rw [show F.1.1 = {C} from hA,Finset.prod_singleton]

/-- The merged state can be iterated using an estimate for each local prediction.
The same states and output serve a dependent family of periods and all coordinates. -/
theorem group_telescope {P : Type*} {Ω : P → Type} [∀ t, MeasurableSpace (Ω t)]
    {n : ℕ} {B : ℝ} (μ : ∀ t, Measure (Ω t))
    (p : ℝ≥0) (hp : 1 ≤ p) (s : Finset I) (o : ℕ → I → Lattice) (r : ℕ → ℕ)
    (f : ∀ t, ℕ → Ω t → Lattice → Amb n) (V : P → Finset Lattice)
    (z : ℕ → Lattice → Lattice) (m : ℕ)
    (e : ℕ → ℝ) (he : ∀ i < m, 0 ≤ e i)
    (hstep : ∀ i < m, ∀ F : GroupState s (o i) (r i) n B,
      ∃ F' : GroupState s (o (i+1)) (r (i+1)) n B,
        ∀ t J, SpinLpLe (μ t) p
          (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
            (groupProduct F (fun y => f t i q (z i x+y)) J -
              groupProduct F' (fun y => f t (i+1) q (z (i+1) x+y)) J)) (e i))
    (F : GroupState s (o 0) (r 0) n B) :
    ∃ F' : GroupState s (o m) (r m) n B,
      ∀ t J, SpinLpLe (μ t) p
        (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
          (groupProduct F (fun y => f t 0 q (z 0 x+y)) J -
            groupProduct F' (fun y => f t m q (z m x+y)) J)) (∑ i ∈ Finset.range m, e i) := by
  let A := fun i => GroupState s (o i) (r i) n B
  let E (i : ℕ) (F : A i) (t : P × (I → Fin n)) (q : Ω t.1) :=
    ((V t.1).card:ℝ)⁻¹ * ∑ x ∈ V t.1,
      groupProduct F (fun y => f t.1 i q (z i x+y)) t.2
  have hstep' (i : ℕ) (hi : i < m) (F : A i) : ∃ F' : A (i+1),
      ∀ t, SpinLpLe (μ t.1) p (E i F t - E (i+1) F' t) (e i) := by
    obtain ⟨F',hF'⟩ := hstep i hi F
    refine ⟨F',fun t => ?_⟩
    convert hF' t.1 t.2 using 1
    funext q
    simp only [E,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]
  obtain ⟨F',hF'⟩ := uniform_telescope (fun t : P × (I → Fin n) => μ t.1)
    p hp A E m e he hstep' F
  refine ⟨F',fun t J => ?_⟩
  convert hF' (t,J) using 1
  funext q
  simp only [E,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]

end

end SigmaModel.MobRadialReduction

