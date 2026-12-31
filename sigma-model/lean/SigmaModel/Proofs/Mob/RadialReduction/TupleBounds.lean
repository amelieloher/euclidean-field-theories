module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupStep
public import SigmaModel.Proofs.Mob.RadialReduction.SingleStage
public import SigmaModel.Proofs.Mob.RadialReduction.TupleGeometry

/-! L5192–L5240. Tuple transport on actual ordinary-grid averaging squares. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

open Classical in
/-- The hypotheses of the tuple transport, uniform over the observation levels
and over the terminal periods. -/
structure TupleTransportBounds (n L d j : ℕ) [NeZero L] (φ : ℝ → ℝ) (b : ℕ → ℝ)
    (β : ℝ) (Ag : ℕ → ℝ) (p : ℝ≥0) (B U E Q₁ Cd acc T : ℝ) (R : ℕ)
    (levels : Finset ℕ) (periods : Set TuplePeriod) : Prop where
  B_nonneg : 0 ≤ B
  U_nonneg : 0 ≤ U
  E_nonneg : 0 ≤ E
  Q_nonneg : 0 ≤ Q₁
  Cd_nonneg : 0 ≤ Cd
  T_nonneg : 0 ≤ T
  strength : ∀ u ∈ levels, u < j ∧ 0 < b u ∧ 1 < b (u+1) ∧ b u ≤ B ∧
    spinRadius 1 (b u) ≤ 1024*spinRadius 1 (b (u+1))
  predictor : UniformPrediction n L φ b β p Cd acc d (24^d) levels periods
  field : ∀ u ∈ levels, ∀ a : ℕ, 1 ≤ a → a ≤ 24^d → ∀ o : Lattice,
    Cd*spinNoise (b u)^2*((spinWindow o (spinRadius a (b u))).card:ℝ)*((d:ℝ)*B) ≤ U
  error : ∀ u ∈ levels, Cd*(b u)^(-acc)*(1+(d:ℝ)*B)+2*T ≤ E
  card : ∀ u ∈ levels, ∀ a : ℕ, 1 ≤ a → a ≤ 24^d → ∀ o : Lattice,
    ((spinWindow o (6*spinRadius a (b u))).card:ℝ) ≤ Q₁
  radius : ∀ u ∈ levels, ∀ a : ℕ, 1 ≤ a → a ≤ 24^d → 6*spinRadius a (b u) ≤ R
  compatible : ∀ t ∈ periods, j ≤ t.k ∧
    t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
    (∀ u < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b u) ∧
    ∃ y : Lattice, t.cells = spinDescendants (L^(t.k-j)) y none
  gap : ∀ t ∈ periods, ∀ u ∈ levels, 2*(L^(j-u)+R) < L^(t.k-u)
  tail : ∀ t ∈ periods, ∀ u ∈ levels, ∀ o : Lattice, ∀ a : ℕ, 1 ≤ a → a ≤ 24^d →
    ((t.X.spinJoint (n := n) (fun _ => ordinaryGrid φ L) b β u).map Prod.snd)
      {V | ¬spinGood (b (u+1)) 1 (spinRestrict (t.X.per (u+1))
        (spinWindow o (spinOutputRadius a (b (u+1)))) V)}^(p:ℝ)⁻¹ ≤ ENNReal.ofReal T

private theorem group_card_budget {n L d j : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {β : ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {B U E Q₁ Cd acc T : ℝ} {R : ℕ}
    {levels : Finset ℕ} {periods : Set TuplePeriod}
    (h : TupleTransportBounds n L d j φ b β Ag p B U E Q₁ Cd acc T R levels periods)
    {u : ℕ} (hu : u ∈ levels) {o : Fin d → Lattice}
    (F : GroupState (Finset.univ : Finset (Fin d)) o (spinRadius 1 (b u)) n B) :
    ((groupSupport F.1.1 o (spinRadius 1 (b u))).card:ℝ) ≤ d*Q₁ := by
  have hc (C : FactorGroup (Fin d)) (hC : C ∈ F.1.1) : C.1.card ≤ d := by
    simpa using Finset.card_le_card (F.2.1.subset C hC)
  have hb (C : FactorGroup (Fin d)) (hC : C ∈ F.1.1) :
      ((spinWindow (o C.2) (6*groupRadius (fun _ => 1) (spinRadius 1 (b u)) C)).card:ℝ) ≤ Q₁ := by
    rw [groupRadius_one,← radius_nat_mul]
    exact h.card u hu _ (by have := pow_pos (by decide : 0 < (24:ℕ)) C.1.card; omega)
      (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) (hc C hC)) _
  unfold groupSupport
  calc
    _ ≤ ∑ C ∈ F.1.1, ((spinWindow (o C.2) (6*groupRadius (fun _ => 1)
        (spinRadius 1 (b u)) C)).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ F.1.1, Q₁ := Finset.sum_le_sum hb
    _ = F.1.1.card*Q₁ := by simp
    _ ≤ d*Q₁ := mul_le_mul_of_nonneg_right (by
      have hh : F.1.1.card ≤ d := by simpa using group_card_le F.2.1
      exact_mod_cast hh) h.Q_nonneg

open Classical in
/-- Counting period labels and the size of a group support in the fixed final cells. -/
theorem period_group_geometry {n L d j : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {β : ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {B U E Q₁ Cd acc T : ℝ} {R : ℕ}
    {levels : Finset ℕ} {periods : Set TuplePeriod}
    (h : TupleTransportBounds n L d j φ b β Ag p B U E Q₁ Cd acc T R levels periods)
    {u : ℕ} (hu : u ∈ levels) {o : Fin d → Lattice}
    (F : GroupState (Finset.univ : Finset (Fin d)) o (spinRadius 1 (b u)) n B)
    (ho : ∀ a, o a ∈ spinWindow 0 (L^(j-u))) (t : TuplePeriod) (ht : t ∈ periods) :
    (∀ x ∈ t.cells, Set.InjOn (fun y => (t.X.per u).proj
        ((ordinaryGrid φ L).mat *ᵥ tupleShift φ L j (u+1) x+y))
          (groupSupport F.1.1 o (spinRadius 1 (b u)))) ∧
    (∑ y : t.X.Grp u, ((t.cells.filter fun x => y ∈
      (groupSupport F.1.1 o (spinRadius 1 (b u))).image
        (fun y => (t.X.per u).proj ((ordinaryGrid φ L).mat *ᵥ
          tupleShift φ L j (u+1) x+y))).card:ℝ)^2 ≤ (t.cells.card:ℝ)*(d*Q₁)^2) := by
  classical
  obtain ⟨hjk,hX,hreg,a,ha⟩ := h.compatible t ht
  have huj := (h.strength u hu).1
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let S := groupSupport F.1.1 o (spinRadius 1 (b u))
  have hS : S ⊆ spinWindow 0 (L^(j-u)+R) := by
    apply group_support_envelope (fun C _ => ho C.2)
    intro C hC
    rw [groupRadius_one,← radius_nat_mul]
    exact h.radius u hu _ (by have := pow_pos (by decide : 0 < (24:ℕ)) C.1.card; omega)
      (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ))
        (by simpa using Finset.card_le_card (F.2.1.subset C hC)))
  refine ⟨fun x _ => tuple_envelope_injective (j := j) (u := u) (R := R) hL hX huj.le hjk
    (h.gap t ht u hu) S hS _,?_⟩
  have hcount := cell_support_count (u := u) (j := j) hL hX huj.le hjk a S
  dsimp only at hcount
  simp_rw [tupleShift_succ huj]
  simp only [tupleShift,ha]
  refine hcount.trans ?_
  gcongr
  exact group_card_budget h hu F

open Classical in
theorem period_single_geometry {n L d j : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {β : ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {B U E Q₁ Cd acc T : ℝ} {R : ℕ}
    {levels : Finset ℕ} {periods : Set TuplePeriod}
    (h : TupleTransportBounds n L d j φ b β Ag p B U E Q₁ Cd acc T R levels periods)
    {u a : ℕ} (hu : u ∈ levels) (ha : 1 ≤ a) (haa : a ≤ 24^d)
    (o : Lattice) (ho : o ∈ spinWindow 0 (L^(j-u))) (t : TuplePeriod) (ht : t ∈ periods) :
    (∀ x ∈ t.cells, Set.InjOn (fun y => (t.X.per u).proj
        ((ordinaryGrid φ L).mat *ᵥ tupleShift φ L j (u+1) x+y))
          (spinWindow o (spinRadius a (b u)))) ∧
    (∑ y : t.X.Grp u, ((t.cells.filter fun x => y ∈
      (spinWindow o (6*spinRadius a (b u))).image
        (fun y => (t.X.per u).proj ((ordinaryGrid φ L).mat *ᵥ
          tupleShift φ L j (u+1) x+y))).card:ℝ)^2 ≤ (t.cells.card:ℝ)*Q₁^2) := by
  classical
  obtain ⟨hjk,hX,hreg,Y,hY⟩ := h.compatible t ht
  have huj := (h.strength u hu).1
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hS : spinWindow o (spinRadius a (b u)) ⊆ spinWindow 0 (L^(j-u)+R) := by
    intro y hy
    have hr : (spinRadius a (b u):ℤ) ≤ R := by
      exact_mod_cast (show spinRadius a (b u) ≤ R from by
        have := h.radius u hu a ha haa
        omega)
    simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc] at hy ho ⊢
    intro v
    obtain ⟨h₁,h₂⟩ := hy v
    obtain ⟨h₃,h₄⟩ := ho v
    push_cast at *
    omega
  refine ⟨fun x _ => tuple_envelope_injective hL hX huj.le hjk (h.gap t ht u hu) _ hS _,?_⟩
  have hcount := cell_support_count hL hX huj.le hjk Y (spinWindow o (6*spinRadius a (b u)))
  dsimp only at hcount
  simp_rw [tupleShift_succ huj]
  simp only [tupleShift,hY]
  refine hcount.trans ?_
  gcongr
  exact h.card u hu a ha haa o


end SigmaModel.MobRadialReduction

