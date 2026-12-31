module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Lifts.Graph
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ZMod.Basic

/-! # Switching with a restriction on the second current's bonds

When the second microscopic current is padded by isolated sourceless blocks,
its allowed bonds form a subgraph of the outer volume. To apply (3.6), fix the
first current on the excluded bonds and switch on the remaining couplings.
-/

open Filter Finset
open scoped ENNReal NNReal symmDiff

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

/-- Restrict a current to the selected bonds. -/
@[expose] public noncomputable def restrictBonds {V : Type} (P : Edge V → Prop)
    (n : Current V) : Current V := by
  classical
  exact n.filter P

/-- Keep the original coupling on the selected bonds and set it to zero elsewhere. -/
@[expose] public noncomputable def restrictCoupling {V : Type} (P : Edge V → Prop)
    (K : Edge V → ℝ≥0) (e : Edge V) : ℝ≥0 := by
  classical
  exact if P e then K e else 0

private abbrev OnBonds {V : Type} (P : Edge V → Prop) (n : Current V) :=
  ∀ e ∈ n.support, P e

private noncomputable def restrictEquiv {V : Type} (P : Edge V → Prop) :
    Current V ≃ {r : Current V // OnBonds (fun e => ¬ P e) r} ×
      {r : Current V // OnBonds P r} := by
  classical
  refine
    { toFun := fun n => ⟨⟨restrictBonds (fun e => ¬ P e) n, ?_⟩, ⟨restrictBonds P n, ?_⟩⟩
      invFun := fun p => p.1.val + p.2.val
      left_inv := ?_
      right_inv := ?_ }
  · intro e he hp
    exact Finsupp.mem_support_iff.mp he (by simp [restrictBonds, hp])
  · intro e he
    by_contra hp
    exact Finsupp.mem_support_iff.mp he (by simp [restrictBonds, hp])
  · intro n
    change restrictBonds (fun e => ¬ P e) n + restrictBonds P n = n
    ext e
    by_cases hp : P e <;> simp [restrictBonds, hp]
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> ext e <;>
      by_cases hp : P e
    · have hzero : r e = 0 := Finsupp.notMem_support_iff.mp (fun h => hr e h hp)
      simp [restrictBonds, hp, hzero]
    · have hzero : s e = 0 := Finsupp.notMem_support_iff.mp (fun h => hp (hs e h))
      simp [restrictBonds, hp, hzero]
    · have hzero : r e = 0 := Finsupp.notMem_support_iff.mp (fun h => hr e h hp)
      simp [restrictBonds, hp, hzero]
    · have hzero : s e = 0 := Finsupp.notMem_support_iff.mp (fun h => hp (hs e h))
      simp [restrictBonds, hp, hzero]

private theorem degree_add {V : Type} (n m : Current V) (x : V) :
    degree (n + m) x = degree n x + degree m x := by
  classical
  unfold degree
  rw [Finsupp.sum_add_index' (by simp)]
  intro e i j
  split <;> simp

private noncomputable def sourceSet {V : Type} (U : Finset V) (n : Current V) : Finset V := by
  classical
  exact U.filter (fun x => Odd (degree n x))

private noncomputable def cut {V : Type} (U : Finset V) (K : Edge V → ℝ≥0) :
    Edge V → ℝ≥0 := restrictCoupling (fun e => ∀ x ∈ e, x ∈ U) K

private theorem bondWeight_restrict {V : Type} (P : Edge V → Prop) (K : Edge V → ℝ≥0)
    (n : Current V) (hn : OnBonds P n) : bondWeight (restrictCoupling P K) n = bondWeight K n := by
  classical
  apply Finsupp.prod_congr
  intro e he
  simp [restrictCoupling, hn e he]

private theorem isingWeight_zero_off {V : Type} (U S : Finset V) (K : Edge V → ℝ≥0)
    (P : Edge V → Prop) (n : Current V) (hn : ¬ OnBonds P n) :
    isingWeight U S (restrictCoupling P K) n = 0 := by
  classical
  by_cases hs : IsingSources S n
  · rw [isingWeight, ite_eq_left hs]
    unfold OnBonds at hn
    push Not at hn
    obtain ⟨e, he, hp⟩ := hn
    exact Lifts.bondWeight_zero_of_bad_edge _ n he (Or.inr (by simp [restrictCoupling, hp]))
  · simp [isingWeight, hs]

private theorem sources_of_bondWeight_ne_zero {V : Type} (U : Finset V)
    (K : Edge V → ℝ≥0) (n : Current V) (hn : bondWeight (cut U K) n ≠ 0) :
    IsingSources (sourceSet U n) n := by
  classical
  intro x
  by_cases hx : x ∈ U
  · simp [sourceSet, hx]
  · have hz : degree n x = 0 := by
      unfold degree Finsupp.sum
      refine Finset.sum_eq_zero fun e he => ite_eq_right fun h => ?_
      apply hn
      apply Lifts.bondWeight_zero_of_bad_edge _ n he
      right
      have hh : ¬ ∀ z ∈ e, z ∈ U := fun hz => hx (hz x h.1)
      simp [cut, restrictCoupling, hh]
    simp [sourceSet, hz, hx]

private theorem sources_add_iff {V : Type} (S R : Finset V) (n r : Current V)
    (hr : IsingSources R r) :
    by classical exact IsingSources S (r + n) ↔ IsingSources (S ∆ R) n := by
  classical
  unfold IsingSources
  refine forall_congr' fun x => ?_
  rw [degree_add, Finset.mem_symmDiff]
  have hx := hr x
  simp only [Nat.odd_iff] at hx ⊢
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ R <;>
    simp [hs, ht] at hx ⊢ <;> omega

private theorem isingWeight_restrict_first {V : Type} (P : Edge V → Prop) (U S : Finset V)
    (K : Edge V → ℝ≥0) (r n : Current V) (hr : OnBonds (fun e => ¬ P e) r)
    (hn : OnBonds P n) :
    by
      classical
      exact isingWeight U S K (r + n) =
        bondWeight (cut U K) r * isingWeight U (S ∆ sourceSet U r) (restrictCoupling P K) n := by
  classical
  have hd : Disjoint r.support n.support := Finset.disjoint_left.mpr fun e he he' =>
    hr e he (hn e he')
  have hw : bondWeight (cut U K) (r + n) = bondWeight (cut U K) r * bondWeight (cut U K) n :=
    Finsupp.prod_add_index_of_disjoint hd _
  have hK : cut U (restrictCoupling P K) = restrictCoupling P (cut U K) := by
    funext e
    by_cases he : P e <;> simp [cut, restrictCoupling, he]
  change (if IsingSources S (r + n) then bondWeight (cut U K) (r + n) else 0) =
    bondWeight (cut U K) r * (if IsingSources (S ∆ sourceSet U r) n then
      bondWeight (cut U (restrictCoupling P K)) n else 0)
  rw [hw, hK, bondWeight_restrict P _ _ hn]
  by_cases h : bondWeight (cut U K) r = 0
  · simp [h]
  · rw [sources_add_iff S _ n r (sources_of_bondWeight_ne_zero U K r h)]
    split <;> simp

private theorem restrict_add_of_support {V : Type} (P : Edge V → Prop) (r n m : Current V)
    (hr : OnBonds (fun e => ¬ P e) r) (hn : OnBonds P n) (hm : OnBonds P m) :
    restrictBonds P (r + n + m) = n + m := by
  classical
  ext e
  by_cases he : P e
  · have hzero : r e = 0 := Finsupp.notMem_support_iff.mp (fun h => hr e h he)
    simp [restrictBonds, he, hzero]
  · have hn₀ : n e = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hn e h))
    have hm₀ : m e = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hm e h))
    simp [restrictBonds, he, hn₀, hm₀]

private theorem tsum_on_bonds {V : Type} (P : Edge V → Prop)
    (F : Current V → ℝ≥0∞) (hf : ∀ n, ¬ OnBonds P n → F n = 0) :
    (∑' r : {r : Current V // OnBonds P r}, F r.val) = ∑' n, F n := by
  classical
  calc
    _ = ∑' n, ({n | OnBonds P n} : Set (Current V)).indicator F n :=
      _root_.tsum_subtype {n | OnBonds P n} F
    _ = _ := by
      apply tsum_congr
      intro n
      by_cases hn : OnBonds P n
      · exact Set.indicator_of_mem (show n ∈ ({n | OnBonds P n} : Set (Current V)) from hn) F
      · rw [Set.indicator_of_notMem (show n ∉ ({n | OnBonds P n} : Set (Current V)) from hn), hf n hn]

private theorem expand_masked {V : Type} (P : Edge V → Prop) (U S T : Finset V)
    (K : Edge V → ℝ≥0) (F : Current V → ℝ≥0∞) :
    by
      classical
      exact
        (∑' (a : Current V) (b : Current V),
          isingWeight U S K a * isingWeight U T (restrictCoupling P K) b * F (a + b)) =
        ∑' r : {r : Current V // OnBonds (fun e => ¬ P e) r}, bondWeight (cut U K) r.val *
          ∑' (a : Current V) (b : Current V),
            isingWeight U (S ∆ sourceSet U r.val) (restrictCoupling P K) a *
            isingWeight U T (restrictCoupling P K) b * F (r.val + (a + b)) := by
  classical
  rw [← (restrictEquiv P).symm.tsum_eq]
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro r
  change (∑' a : {a : Current V // OnBonds P a}, ∑' b : Current V,
      isingWeight U S K (r.val + a.val) *
        isingWeight U T (restrictCoupling P K) b * F (r.val + a.val + b)) = _
  rw [← ENNReal.tsum_mul_left]
  calc
    _ = ∑' a : {a : Current V // OnBonds P a}, bondWeight (cut U K) r.val *
        ∑' b : Current V, isingWeight U (S ∆ sourceSet U r.val) (restrictCoupling P K) a.val *
          isingWeight U T (restrictCoupling P K) b * F (r.val + (a.val + b)) := by
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      rw [isingWeight_restrict_first P U S K r.val a.val r.property a.property, add_assoc,
        mul_assoc]
      ac_rfl
    _ = _ := by
      apply tsum_on_bonds P (fun a => bondWeight (cut U K) r.val *
        ∑' b : Current V, isingWeight U (S ∆ sourceSet U r.val) (restrictCoupling P K) a *
          isingWeight U T (restrictCoupling P K) b * F (r.val + (a + b)))
      intro a ha
      rw [isingWeight_zero_off _ _ _ _ _ ha]
      simp

/-- Switching remains valid when the second current may use only the selected
bonds. Its pairing event uses the induced current on precisely those bonds. -/
public theorem ising_switch_masked (hsw : GPPSIsingSwitching.Stmt)
    {V : Type} (P : Edge V → Prop) (U S T : Finset V) (hS : S ⊆ U) (hT : T ⊆ U)
    (K : Edge V → ℝ≥0) (F : Current V → ℝ≥0∞) {C : ℝ≥0} (hF : ∀ a, F a ≤ C) :
    by
      classical
      exact
        (∑' (a : Current V) (b : Current V),
          isingWeight U S K a * isingWeight U T (restrictCoupling P K) b * F (a + b)) =
        ∑' (a : Current V) (b : Current V),
          isingWeight U (S ∆ T) K a * isingWeight U ∅ (restrictCoupling P K) b *
          (if IsingPairing U T (restrictBonds P (a + b)) then F (a + b) else 0) := by
  classical
  rw [expand_masked P U S T K F]
  rw [expand_masked P U (S ∆ T) ∅ K
    (fun q => if IsingPairing U T (restrictBonds P q) then F q else 0)]
  apply tsum_congr
  intro r
  congr 1
  have hsub : S ∆ sourceSet U r.val ⊆ U :=
    symmDiff_subset_union.trans (Finset.union_subset hS (Finset.filter_subset _ _))
  rw [hsw V U U (S ∆ sourceSet U r.val) T (Finset.Subset.refl U) hsub hT
    (restrictCoupling P K) (fun q => F (r.val + q)) ⟨C, fun _ => hF _⟩]
  have hsrc : S ∆ sourceSet U r.val ∆ T = S ∆ T ∆ sourceSet U r.val := by
    rw [symmDiff_assoc, symmDiff_comm (sourceSet U r.val), ← symmDiff_assoc]
  simp only [hsrc]
  apply tsum_congr
  intro a
  apply tsum_congr
  intro b
  by_cases ha : OnBonds P a
  · by_cases hb : OnBonds P b
    · rw [← add_assoc, restrict_add_of_support P r.val a b r.property ha hb]
    · simp [isingWeight_zero_off U ∅ K P b hb]
  · simp [isingWeight_zero_off U _ K P a ha]

end Phi44.Proofs.GPPS.Switch
