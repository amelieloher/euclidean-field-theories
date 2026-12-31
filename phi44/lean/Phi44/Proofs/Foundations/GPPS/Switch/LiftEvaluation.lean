module

public import Phi44.Proofs.Foundations.GPPS.Switch.WordCount
public import Phi44.Proofs.Foundations.GPPS.Switch.LiftOffset
public import Phi44.Proofs.Foundations.GPPS.Lifts.Normalize
import all Phi44.Proofs.Foundations.GPPS.Switch.PortPlacement
import all Phi44.Proofs.Foundations.GPPS.Switch.WordCount
import all Phi44.Proofs.Foundations.GPPS.Switch.BlockMass
import all Phi44.Proofs.Foundations.GPPS.Switch.PlacedGraph
import Phi44.Proofs.Foundations.GPPS.Lifts.MassSum

/-! # Evaluation of the tested lift sums at disjoint placements -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} [Encodable V] {U : Finset V} {ghost : Bool}
    {N : ℕ} {n m : Current (Option V)} {A B : Moment V}

/-- The size of one local label list is the current degree plus the moment
multiplicity. -/
public theorem card_portList (hn : Supported U ghost n) (x : U) (A : Moment V) :
    (portList U n A x).length = degree n (some x.val) + A x := by
  classical
  simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr
    ((portEquiv U n A x).trans (siteEquiv hn A x))

private theorem blockMass_port {D : Moment V} (hn : Supported U ghost n) (x : U)
    (S : Finset (Fin N)) (h : S.card = (portList U n D x).length) (g lam : ℝ) :
    blockMass g lam N S = blockMass g lam N (blockMarks N 0 (degree n (some x.val) + D x)) := by
  rw [blockMass_eq_marks_card, h, card_portList hn]

/-- At fixed exterior words and an injective placement, all source
constraints turn into independent internal Ising weights. -/
public theorem packWord_blockWeight (hn : Supported U ghost n)
    (O D : Moment V) (hN : ∀ x ∈ U, O x + D x ≤ N) (w : Words N n)
    (hi : ∀ x : U, Function.Injective (placedPort hn O D hN w x))
    (r : U → Current (Fin N)) (g lam : ℝ) :
    by
      classical
      exact
        (if HasOffsetSources U O D (packWord hn r w) then
          ∏ x : U, bondWeight (blockCoupling g lam N) (r x) else 0) =
        ∏ x : U, isingWeight Finset.univ
          (Finset.univ.image fun a : {a // a ∈ portList U n D x} => placedPort hn O D hN w x a)
          (blockCoupling g lam N) (r x) := by
  classical
  let S (x : U) := Finset.univ.image fun a : {a // a ∈ portList U n D x} => placedPort hn O D hN w x a
  have hs : HasOffsetSources U O D (packWord hn r w) ↔
      ∀ x : U, IsingSources (S x) (r x) := by
    rw [packWord_offset_sources hn O D hN w hi r]
    simp only [IsingSources, S, Finset.mem_image, Finset.mem_univ, true_and]
  change _ = ∏ x : U, isingWeight Finset.univ (S x) (blockCoupling g lam N) (r x)
  by_cases h : HasOffsetSources U O D (packWord hn r w)
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro x _
    simp only [isingWeight, hs.mp h x, ite_true, Finset.mem_univ, implies_true]
  · rw [ite_eq_right h]
    obtain ⟨x, hx⟩ := not_forall.mp (mt hs.mpr h)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp only [isingWeight, hx, ite_false]

private theorem placedFirst_eq_image (p : DisjointWords U ghost N n m A B) (x : U) :
    by
      classical
      exact placedFirst (p.marking x) =
        Finset.univ.image (fun a : {a // a ∈ portList U n A x} =>
          placedPort p.hn 0 A p.fitsFirst p.first x a) := by
  classical
  ext i
  simp only [placedFirst, Finset.mem_image, Finset.mem_univ, true_and]
  have h (j : Fin (portList U n A x).length) :
      p.marking x (.inl j) = placedPort p.hn 0 A p.fitsFirst p.first x (portEquiv U n A x j) := rfl
  simp only [h, (portEquiv U n A x).surjective.exists]

private theorem placedSecond_eq_image (p : DisjointWords U ghost N n m A B) (x : U) :
    by
      classical
      exact placedSecond (p.marking x) =
        Finset.univ.image (fun b : {b // b ∈ portList U m B x} =>
          placedPort p.hm A B p.fits p.second x b) := by
  classical
  ext i
  simp only [placedSecond, Finset.mem_image, Finset.mem_univ, true_and]
  have h (j : Fin (portList U m B x).length) :
      p.marking x (.inr j) = placedPort p.hm A B p.fits p.second x (portEquiv U m B x j) := rfl
  simp only [h, (portEquiv U m B x).surjective.exists]

/-- The good internal block normalizer at a fixed exterior assignment is
independent of that assignment. -/
public theorem good_word_block_sum {D : Moment V} (hn : Supported U ghost n)
    (O : Moment V) (hN : ∀ x ∈ U, O x + D x ≤ N) (w : Words N n)
    (hg : ∀ x : U, GoodAssignment (blockMarks N (O x) (D x)) (wordEquiv hn w x)) (g lam : ℝ) :
    by
      classical
      exact (∑' r : U → Current (Fin N), if HasOffsetSources U O D (packWord hn r w) then
          ∏ x : U, bondWeight (blockCoupling g lam N) (r x) else 0) =
        ∏ x : U, blockMass g lam N (blockMarks N 0 (degree n (some x.val) + D x)) := by
  classical
  have hi (x : U) := (good_assignment_iff_placed hn O D hN w x).mp (hg x)
  simp_rw [packWord_blockWeight hn O D hN w hi]
  rw [tsum_prod_fintype]
  apply Finset.prod_congr rfl
  intro x _
  apply blockMass_port hn x _ _ g lam
  rw [Finset.card_image_of_injective _ (hi x), Finset.card_univ,
    Fintype.card_congr (portEquiv U n D x).symm, Fintype.card_fin]

private theorem factor_product_test {X T : Type} [Fintype X] [Fintype T]
    (a : X → T → ℝ≥0∞) (b : X → ℝ≥0∞) (c : X → T → ℝ≥0∞) (F : T → ℝ≥0∞)
    (h : ∀ x t, a x t = b x * c x t) :
    (∑' t, (∏ x, a x t) * F t) = (∏ x, b x) * ∑' t, (∏ x, c x t) * F t := by
  simp only [h, Finset.prod_mul_distrib, mul_assoc, ENNReal.tsum_mul_left]

private theorem factor_port_test (g lam : ℝ) (N : ℕ)
    (a : U → LocalTanglings U n m A B → ℝ≥0∞) (G : LocalTanglings U n m A B → ℝ≥0∞)
    (h : ∀ x τ, a x τ =
      (blockMass g lam N (blockMarks N 0 (degree n (some x.val) + A x)) *
        blockMass g lam N (blockMarks N 0 (degree m (some x.val) + B x))) *
        blockTanglingMass g lam N (portList U n A x).length (portList U m B x).length (τ x)) :
    by classical exact
      (∑' τ, (∏ x, a x τ) * G τ) =
        (∏ x : U, blockMass g lam N (blockMarks N 0 (degree n (some x.val) + A x)) *
          blockMass g lam N (blockMarks N 0 (degree m (some x.val) + B x))) *
          ∑' τ : LocalTanglings U n m A B,
            tanglingWeight (fun s t => blockTanglingMass g lam N s t) U n m A B τ * G τ := by
  classical
  unfold tanglingWeight
  exact factor_product_test (X := U) (T := LocalTanglings U n m A B) a
    (fun x => blockMass g lam N (blockMarks N 0 (degree n (some x.val) + A x)) *
      blockMass g lam N (blockMarks N 0 (degree m (some x.val) + B x)))
    (fun x τ => blockTanglingMass g lam N (portList U n A x).length (portList U m B x).length (τ x)) G h

private theorem placed_atom_port_mass (p : DisjointWords U ghost N n m A B)
    (g lam : ℝ) (x : U) (τ : LocalTanglings U n m A B)
    (hN : (portList U n A x).length + (portList U m B x).length ≤ N)
    (h₁ : 0 < blockMass g lam N (blockMarks N 0 (portList U n A x).length))
    (h₁' : blockMass g lam N (blockMarks N 0 (portList U n A x).length) < ⊤)
    (h₂ : 0 < blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length))
    (h₂' : blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length) < ⊤) :
    by classical exact
      (∑' (y : Current (Fin N) × Current (Fin N)),
        if placedAtom (p.marking x) (y.1 + y.2) = τ x then
          isingWeight Finset.univ (placedFirst (p.marking x)) (blockCoupling g lam N) y.1 *
          isingWeight Finset.univ (placedSecond (p.marking x)) (blockCoupling g lam N) y.2 else 0) =
      (blockMass g lam N (blockMarks N 0 (degree n (some x.val) + A x)) *
        blockMass g lam N (blockMarks N 0 (degree m (some x.val) + B x))) *
          blockTanglingMass g lam N _ _ (τ x) := by
  classical
  rw [ENNReal.tsum_prod']
  have hmass := placed_atom_mass hN g lam (p.marking x) (τ x) h₁ h₁' h₂ h₂'
  simp only [mul_ite, mul_one, mul_zero] at hmass
  rw [blockMass_eq_marks_card (blockMarks N (portList U n A x).length (portList U m B x).length),
    card_blockMarks hN] at hmass
  rw [hmass]
  congr 2
  · exact congrArg (fun k => blockMass g lam N (blockMarks N 0 k)) (card_portList p.hn x A)
  · exact congrArg (fun k => blockMass g lam N (blockMarks N 0 k)) (card_portList p.hm x B)

private theorem tsum_pair_block_atoms {X Y : Type} [Fintype X] {P : X → Type}
    [∀ x, Fintype (P x)] (w : X → Y × Y → ℝ≥0∞) (atomAt : (x : X) → Y × Y → P x)
    (F : ((x : X) → P x) → ℝ≥0∞) :
    by classical exact
      (∑' (r : X → Y) (s : X → Y), (∏ x, w x (r x, s x)) *
        F (fun x => atomAt x (r x, s x))) =
      ∑' τ, (∏ x, ∑' y, if atomAt x y = τ x then w x y else 0) * F τ := by
  classical
  let e : (X → Y × Y) ≃ (X → Y) × (X → Y) :=
    ⟨fun a => (fun x => (a x).1, fun x => (a x).2), fun a x => (a.1 x, a.2 x),
      fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑' a : (X → Y) × (X → Y), (∏ x, w x (a.1 x, a.2 x)) *
        F (fun x => atomAt x (a.1 x, a.2 x)) :=
      (ENNReal.tsum_prod (f := fun (r s : X → Y) => (∏ x, w x (r x, s x)) * F (fun x => atomAt x (r x, s x)))).symm
    _ = ∑' y : X → Y × Y, (∏ x, w x (y x)) * F (fun x => atomAt x (y x)) :=
      (e.tsum_eq (fun a => (∏ x, w x (a.1 x, a.2 x)) * F (fun x => atomAt x (a.1 x, a.2 x)))).symm
    _ = _ := by rw [tsum_independent_atoms w atomAt F, tsum_fintype]

private noncomputable def siteAtomNumerator (p : DisjointWords U ghost N n m A B)
    (g lam : ℝ) (x : U) (τ : LocalTanglings U n m A B) : ℝ≥0∞ := by
  classical
  exact ∑' (y : Current (Fin N) × Current (Fin N)),
    if placedAtom (p.marking x) (y.1 + y.2) = τ x then
      isingWeight Finset.univ (placedFirst (p.marking x)) (blockCoupling g lam N) y.1 *
        isingWeight Finset.univ (placedSecond (p.marking x)) (blockCoupling g lam N) y.2 else 0

private theorem tested_block_sum_reindex (p : DisjointWords U ghost N n m A B)
    (g lam : ℝ) (F : LocalTanglings U n m A B → ℝ≥0∞) :
    (∑' (r : U → Current (Fin N)) (s : U → Current (Fin N)),
      (∏ x : U, isingWeight Finset.univ (placedFirst (p.marking x)) (blockCoupling g lam N) (r x) *
        isingWeight Finset.univ (placedSecond (p.marking x)) (blockCoupling g lam N) (s x)) *
          F (p.partitions r s)) = ∑' τ, (∏ x, siteAtomNumerator p g lam x τ) * F τ := by
  classical
  unfold siteAtomNumerator DisjointWords.partitions
  convert tsum_pair_block_atoms (X := U) (Y := Current (Fin N))
    (P := fun x => LocalTangling (portList U n A x).length (portList U m B x).length)
    (fun x y => isingWeight Finset.univ (placedFirst (p.marking x)) (blockCoupling g lam N) y.1 *
      isingWeight Finset.univ (placedSecond (p.marking x)) (blockCoupling g lam N) y.2)
    (fun x y => placedAtom (p.marking x) (y.1 + y.2)) F using 1
  all_goals congr!

private theorem tested_block_sum_aux (p : DisjointWords U ghost N n m A B)
    (g lam : ℝ) (F : LocalTanglings U n m A B → ℝ≥0∞)
    (hN : ∀ x : U, (portList U n A x).length + (portList U m B x).length ≤ N)
    (h₁ : ∀ x : U, 0 < blockMass g lam N (blockMarks N 0 (portList U n A x).length))
    (h₁' : ∀ x : U, blockMass g lam N (blockMarks N 0 (portList U n A x).length) < ⊤)
    (h₂ : ∀ x : U, 0 < blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length))
    (h₂' : ∀ x : U, blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length) < ⊤) :
    by
      classical
      exact
        (∑' (r : U → Current (Fin N)) (s : U → Current (Fin N)),
          (∏ x : U, isingWeight Finset.univ (placedFirst (p.marking x)) (blockCoupling g lam N) (r x) *
            isingWeight Finset.univ (placedSecond (p.marking x)) (blockCoupling g lam N) (s x)) *
          F (p.partitions r s)) =
      (∏ x : U, blockMass g lam N (blockMarks N 0 (degree n (some x.val) + A x)) *
        blockMass g lam N (blockMarks N 0 (degree m (some x.val) + B x))) *
        ∑' τ : LocalTanglings U n m A B,
          tanglingWeight (fun s t => blockTanglingMass g lam N s t) U n m A B τ *
            F τ := by
  rw [tested_block_sum_reindex]
  exact factor_port_test (U := U) (n := n) (m := m) (A := A) (B := B) g lam N
    (siteAtomNumerator p g lam) F
    (fun x τ => placed_atom_port_mass p g lam x τ (hN x) (h₁ x) (h₁' x) (h₂ x) (h₂' x))

/-- The product block law gives the exact tested mass for a collision-free
assignment. The numerical coefficient is independent of all exterior labels. -/
public theorem DisjointWords.tested_block_sum (p : DisjointWords U ghost N n m A B)
    (g lam : ℝ) (F : TangledGraph V (Port V) → ℝ≥0∞) (hf : IsGraphTest F)
    (hN : ∀ x : U, (portList U n A x).length + (portList U m B x).length ≤ N)
    (h₁ : ∀ x : U, 0 < blockMass g lam N (blockMarks N 0 (portList U n A x).length))
    (h₁' : ∀ x : U, blockMass g lam N (blockMarks N 0 (portList U n A x).length) < ⊤)
    (h₂ : ∀ x : U, 0 < blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length))
    (h₂' : ∀ x : U, blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length) < ⊤) :
    by
      classical
      exact (∑' (r : U → Current (Fin N)) (s : U → Current (Fin N)),
        ((if HasOffsetSources U 0 A (packWord p.hn r p.first) then
          ∏ x : U, bondWeight (blockCoupling g lam N) (r x) else 0) *
        (if HasOffsetSources U A B (packWord p.hm s p.second) then
          ∏ x : U, bondWeight (blockCoupling g lam N) (s x) else 0)) *
        F (microReader U ghost (A + B) (p.total r s))) =
      (∏ x : U, blockMass g lam N (blockMarks N 0 (degree n (some x.val) + A x))) *
      (∏ x : U, blockMass g lam N (blockMarks N 0 (degree m (some x.val) + B x))) *
        ∑' τ : LocalTanglings U n m A B,
          tanglingWeight (fun s t => blockTanglingMass g lam N s t) U n m A B τ *
            F (uncolouredGraph U ghost (labelTanglings U n m A B τ) A B) := by
  classical
  have hi₁ (x : U) := (p.inj x).comp (Sum.inl_injective (β := {a // a ∈ portList U m B x}))
  have hi₂ (x : U) := (p.inj x).comp (Sum.inr_injective (α := {a // a ∈ portList U n A x}))
  have hw₁ (r : U → Current (Fin N)) :
      (if HasOffsetSources U 0 A (packWord p.hn r p.first) then
        ∏ x : U, bondWeight (blockCoupling g lam N) (r x) else 0) =
      ∏ x : U, isingWeight Finset.univ (placedFirst (p.marking x)) (blockCoupling g lam N) (r x) := by
    rw [packWord_blockWeight p.hn 0 A p.fitsFirst p.first hi₁]
    simp_rw [← placedFirst_eq_image p]
  have hw₂ (s : U → Current (Fin N)) :
      (if HasOffsetSources U A B (packWord p.hm s p.second) then
        ∏ x : U, bondWeight (blockCoupling g lam N) (s x) else 0) =
      ∏ x : U, isingWeight Finset.univ (placedSecond (p.marking x)) (blockCoupling g lam N) (s x) := by
    rw [packWord_blockWeight p.hm A B p.fits p.second hi₂]
    simp_rw [← placedSecond_eq_image p]
  simp_rw [hw₁, hw₂, ← p.test_partitions _ _ F hf, ← Finset.prod_mul_distrib]
  exact tested_block_sum_aux p g lam (fun τ =>
    F (uncolouredGraph U ghost (labelTanglings U n m A B τ) A B)) hN h₁ h₁' h₂ h₂'

end Phi44.Proofs.GPPS.Switch
