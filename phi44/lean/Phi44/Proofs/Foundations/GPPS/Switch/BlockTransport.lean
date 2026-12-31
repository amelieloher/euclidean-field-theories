module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import all Phi44.Proofs.Foundations.GPPS.Switch.BlockMass
import all Phi44.Proofs.Foundations.GPPS.Switch.BlockLimit
import Phi44.Proofs.Foundations.GPPS.Lifts.MassSum

/-! # Transporting the two-colour block law to disjoint labels

The local probability atoms of GPPS Definition 3.33 are independent of the
locations of the two marked lists. At fixed disjoint exterior placements,
the distinct source and exterior labels can be moved to the canonical
block marks by the same permutation for both colours.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

private noncomputable def imageEquiv {I X : Type} [Fintype I] [DecidableEq X] (f : I ↪ X) :
    I ≃ ((Finset.univ : Finset I).map f) :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),
      fun ⟨_, h⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
        exact ⟨i, rfl⟩⟩

private theorem exists_perm {I X : Type} [Fintype I] [Fintype X] (f g : I ↪ X) :
    ∃ e : Equiv.Perm X, ∀ i, e (f i) = g i := by
  classical
  let S := (Finset.univ : Finset I).map f
  let T := (Finset.univ : Finset I).map g
  let eS : S ≃ T := (imageEquiv f).symm.trans (imageEquiv g)
  let eC := Finset.equivOfCardEq (show (Sᶜ : Finset X).card = Tᶜ.card by
    rw [Finset.card_compl, Finset.card_compl]
    simp [S, T])
  let e : Equiv.Perm X := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr eS (asEquivCompl S T eC)).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, fun i => ?_⟩
  have hi : f i ∈ S := (imageEquiv f i).property
  have he : eS ⟨f i, hi⟩ = imageEquiv g i := by
    change imageEquiv g ((imageEquiv f).symm (imageEquiv f i)) = _
    rw [Equiv.symm_apply_apply]
  dsimp only [e, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos hi]
  change ((eS ⟨f i, hi⟩).val) = g i
  rw [he]
  rfl

/-- At a safe placement the local partition is the cluster relation on the
given list of microscopic points. -/
@[expose] public noncomputable def placedAtom {N s t : ℕ} (f : Fin s ⊕ Fin t ↪ Fin N)
    (q : Current (Fin N)) : LocalTangling s t := by
  classical
  exact fun a b => decide (IsingConnected Finset.univ q (f a) (f b))

/-- The first colour's microscopic marks in a disjoint placement. -/
@[expose] public noncomputable def placedFirst {N s t : ℕ} (f : Fin s ⊕ Fin t ↪ Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.image (fun i : Fin s => f (.inl i))

/-- The second colour's microscopic marks in a disjoint placement. -/
@[expose] public noncomputable def placedSecond {N s t : ℕ} (f : Fin s ⊕ Fin t ↪ Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.image (fun i : Fin t => f (.inr i))

private theorem placed_atom_unnormalized {N s t : ℕ} (h : s + t ≤ N)
    (g lam : ℝ) (f : Fin s ⊕ Fin t ↪ Fin N) (p : LocalTangling s t) :
    by
      classical
      exact
        (∑' (n : Current (Fin N)) (m : Current (Fin N)),
          isingWeight Finset.univ (placedFirst f) (blockCoupling g lam N) n *
          isingWeight Finset.univ (placedSecond f) (blockCoupling g lam N) m *
          (if placedAtom f (n + m) = p then 1 else 0)) =
        ∑' (n : Current (Fin N)) (m : Current (Fin N)),
          if (∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
            (p i j = true ↔ IsingConnected Finset.univ (n + m) u v)) then
          isingWeight Finset.univ (blockMarks N 0 s) (blockCoupling g lam N) n *
          isingWeight Finset.univ (blockMarks N s t) (blockCoupling g lam N) m else 0 := by
  classical
  obtain ⟨e, he⟩ := exists_perm ⟨mark h, mark_injective h⟩ f
  have he' (i : Fin s ⊕ Fin t) : e (mark h i) = f i := he i
  have hS : (blockMarks N 0 s).map e.toEmbedding = placedFirst f := by
    ext x
    simp only [Finset.mem_map, placedFirst, Finset.mem_image, Finset.mem_univ, true_and,
      first_marks h, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a, ⟨i, ha⟩, hx⟩ => ⟨i, (he' _).symm.trans ((congrArg e ha).trans hx)⟩,
      fun ⟨i, hx⟩ => ⟨mark h (.inl i), ⟨i, rfl⟩, (he' _).trans hx⟩⟩
  have hT : (blockMarks N s t).map e.toEmbedding = placedSecond f := by
    ext x
    simp only [Finset.mem_map, placedSecond, Finset.mem_image, Finset.mem_univ, true_and,
      last_marks h, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a, ⟨i, ha⟩, hx⟩ => ⟨i, (he' _).symm.trans ((congrArg e ha).trans hx)⟩,
      fun ⟨i, hx⟩ => ⟨mark h (.inr i), ⟨i, rfl⟩, (he' _).trans hx⟩⟩
  let F (R : Fin N → Fin N → Prop) : ℝ≥0∞ :=
    if (fun i j => decide (R (mark h i) (mark h j))) = p then 1 else 0
  have hsum := block_atom_sum_permuted g lam e (blockMarks N 0 s) (blockMarks N s t) F
  rw [hS, hT] at hsum
  simp only [F, he'] at hsum
  unfold placedAtom
  rw [hsum]
  apply tsum_congr
  intro n
  apply tsum_congr
  intro m
  change _ * (if atom h (n + m) = p then 1 else 0) = _
  by_cases hp : atom h (n + m) = p
  · rw [ite_eq_left hp, ite_eq_left ((atom_test h _ _).mpr hp.symm), mul_one]
  · have hn := fun h' => hp ((atom_test h (n + m) p).mp h').symm
    rw [ite_eq_right hp, ite_eq_right hn, mul_zero]

/-- The unnormalized local mass is the product of the two complete-block
normalizations times the probability atom. -/
public theorem placed_atom_mass {N s t : ℕ} (h : s + t ≤ N) (g lam : ℝ)
    (f : Fin s ⊕ Fin t ↪ Fin N) (p : LocalTangling s t)
    (h₁ : 0 < blockMass g lam N (blockMarks N 0 s))
    (h₁' : blockMass g lam N (blockMarks N 0 s) < ⊤)
    (h₂ : 0 < blockMass g lam N (blockMarks N s t))
    (h₂' : blockMass g lam N (blockMarks N s t) < ⊤) :
    by
      classical
      exact
        (∑' (n : Current (Fin N)) (m : Current (Fin N)),
          isingWeight Finset.univ (placedFirst f) (blockCoupling g lam N) n *
          isingWeight Finset.univ (placedSecond f) (blockCoupling g lam N) m *
          (if placedAtom f (n + m) = p then 1 else 0)) =
        (blockMass g lam N (blockMarks N 0 s) * blockMass g lam N (blockMarks N s t)) *
          blockTanglingMass g lam N s t p := by
  classical
  rw [placed_atom_unnormalized h, blockTanglingMass, mul_comm, ENNReal.div_mul_cancel]
  · exact mul_ne_zero h₁.ne' h₂.ne'
  · exact (ENNReal.mul_lt_top h₁' h₂').ne

/-- Atom masses multiply across independent blocks. This identity allows a
joint test of the partitions at all sites. -/
public theorem tsum_independent_atoms {X Y : Type} [Fintype X] {P : X → Type}
    [∀ x, Fintype (P x)] (w : X → Y → ℝ≥0∞) (atomAt : (x : X) → Y → P x)
    (F : ((x : X) → P x) → ℝ≥0∞) :
    by
      classical
      exact (∑' y : X → Y, (∏ x, w x (y x)) * F (fun x => atomAt x (y x))) =
        ∑ p : (x : X) → P x,
          (∏ x, ∑' y : Y, if atomAt x y = p x then w x y else 0) * F p := by
  classical
  let atomAll (y : X → Y) : (x : X) → P x := fun x => atomAt x (y x)
  let W (y : X → Y) := ∏ x, w x (y x)
  have he (y : X → Y) : W y * F (atomAll y) =
      ∑ p : (x : X) → P x, (if atomAll y = p then W y else 0) * F p := by
    simp [eq_comm (a := atomAll y)]
  change (∑' y, W y * F (atomAll y)) = _
  simp_rw [he]
  have hs : (∑' y : X → Y, ∑ p : (x : X) → P x,
      (if atomAll y = p then W y else 0) * F p) =
      ∑' y : X → Y, ∑' p : (x : X) → P x, (if atomAll y = p then W y else 0) * F p := by
    simp only [tsum_fintype]
  rw [hs, ENNReal.tsum_comm, tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  rw [ENNReal.tsum_mul_right, ← Lifts.tsum_prod_fintype]
  congr 1
  apply tsum_congr
  intro y
  by_cases h : atomAll y = p
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro x _
    rw [ite_eq_left (congrFun h x)]
  · rw [ite_eq_right h]
    obtain ⟨x, hx⟩ : ∃ x, atomAt x (y x) ≠ p x := by
      by_contra! h'
      exact h (funext h')
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm

end Phi44.Proofs.GPPS.Switch
