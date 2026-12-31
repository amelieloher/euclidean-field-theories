module

public import Phi44.Proofs.Foundations.GPPS.Lifts.Endpoints
public import Phi44.Proofs.Foundations.GPPS.Lifts.BundleSum
import Phi44.Proofs.Foundations.GPPS.Lifts.MassSum

/-! # Exact lift sums by exterior words and independent block masses -/

open Finset Phi44.GPPS
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Lifts

variable {V : Type} {N : ℕ} {U : Finset V} {ghost : Bool} {n : Current (Option V)}

/-- A lift sum before multiplying by the common normalization. -/
@[expose] public noncomputable def rawMass (g lam : ℝ) (N : ℕ) (U : Finset V)
    (ghost : Bool) (K : Edge (Option V) → ℝ≥0) (A : Moment V)
    (n : Current (Option V)) (C : Prop → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' m : Current (Option (V × Fin N)),
    if IsLiftSource U A m ∧ ProjectsTo m n ∧ C (IsGoodLift m) then
      bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) m
    else 0

public theorem raw_unsupported (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V)
    (C : Prop → Prop) (hn : ¬ Supported U ghost n) : rawMass g lam N U ghost K A n C = 0 := by
  classical
  unfold rawMass
  apply ENNReal.tsum_eq_zero.mpr
  intro m
  split_ifs with h
  · apply bondWeight_zero_of_unsupported
    intro hm
    exact hn (projection_supported hm h.2.1)
  · rfl

private abbrev Exterior (N : ℕ) (n : Current (Option V)) :=
  (e : n.support) → Fiber N e.val →₀ ℕ

private abbrev RightTotal (b : Exterior N n) : Prop :=
  ∀ e : n.support, (b e).sum (fun _ k => k) = n e.val

private noncomputable def exteriorWeight (g : ℝ) (K : Edge (Option V) → ℝ≥0)
    (b : Exterior N n) : ℝ≥0∞ :=
  ∏ e : n.support, (b e).prod (fun _ k => extIntensity g N K e.val ^ k / (k.factorial : ℝ≥0∞))

private theorem summand_split (hn : Supported U ghost n)
    (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V) (C : Prop → Prop)
    (a : Axes N U n) : by
    classical
    let b : Exterior N n := fun e => a (.inr e)
    exact (if IsLiftSource U A (pack a) ∧ ProjectsTo (pack a) n ∧ C (IsGoodLift (pack a)) then
          bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) (pack a)
        else 0) =
      if RightTotal b ∧ C (ExtGood A b U) then
        exteriorWeight g K b * ∏ x : U,
          isingWeight univ (internalMarks A b x.val) (blockCoupling g lam N) (a (.inl x))
      else 0 := by
  classical
  dsimp only
  let b : Exterior N n := fun e => a (.inr e)
  have hproj : ProjectsTo (pack a) n ↔ RightTotal b := pack_projects hn a
  by_cases hs : IsLiftSource U A (pack a)
  · have hgood := pack_good hn a A hs
    simp only [hs, true_and, hproj, propext hgood]
    by_cases ht : RightTotal b ∧ C (ExtGood A b U)
    · rw [ite_eq_left ht, ite_eq_left ht, pack_weight hn, mul_comm, exteriorWeight]
      congr 1
      apply Finset.prod_congr rfl
      intro x _
      have hx := (pack_source hn a A).mp hs x
      simp only [isingWeight, hx, ite_true, Finset.mem_univ, implies_true]
    · rw [ite_eq_right ht, ite_eq_right ht]
  · have hh : ¬ ∀ x : U, IsingSources (internalMarks A b x.val) (a (.inl x)) :=
      fun h => hs ((pack_source hn a A).mpr h)
    obtain ⟨x, hx⟩ := not_forall.mp hh
    have hz : (∏ x : U, isingWeight univ (internalMarks A b x.val)
        (blockCoupling g lam N) (a (.inl x))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by simp [isingWeight, hx])
    dsimp only [b] at hz
    simp only [hs, false_and, ite_false]
    rw [hz, mul_zero, ite_self]

private theorem raw_exterior (hn : Supported U ghost n)
    (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V) (C : Prop → Prop) : by
    classical
    exact rawMass g lam N U ghost K A n C =
      ∑' b : Exterior N n, if RightTotal b ∧ C (ExtGood A b U) then
        exteriorWeight g K b * ∏ x : U, blockMass g lam N (internalMarks A b x.val)
      else 0 := by
  classical
  unfold rawMass
  rw [tsum_pack (U := U) (ghost := ghost) hn _]
  · let e : Axes N U n ≃ ((x : U) → Current (Fin N)) × Exterior N n :=
      Equiv.sumPiEquivProdPi _
    simp_rw [summand_split hn]
    rw [← e.symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    apply tsum_congr
    intro b
    change (∑' r : U → Current (Fin N), if RightTotal b ∧ C (ExtGood A b U) then
      exteriorWeight g K b * ∏ x : U,
        isingWeight univ (internalMarks A b x.val) (blockCoupling g lam N) (r x)
      else 0) = _
    split_ifs
    · rw [ENNReal.tsum_mul_left, tsum_prod_fintype]
      rfl
    · simp
  · intro m hm
    split at hm
    · rename_i h
      refine ⟨?_, h.2.1⟩
      by_contra hbad
      exact hm (bondWeight_zero_of_unsupported _ _ _ _ hbad)
    · exact (hm rfl).elim

public theorem raw_labeled (hn : Supported U ghost n)
    (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V) (C : Prop → Prop) : by
    classical
    exact rawMass g lam N U ghost K A n C =
      (∏ e : n.support, extIntensity g N K e.val ^ n e.val / ((n e.val).factorial : ℝ≥0∞)) *
        ∑' w : Words N n, if C (ExtGood A (wordCounts hn w) U) then
          ∏ x : U, blockMass g lam N (internalMarks A (wordCounts hn w) x.val)
        else 0 := by
  classical
  let : DecidableEq (n.support : Type) := Classical.decEq _
  let (e : n.support) : Finite (Fiber N e.val) := fiberFinite e.val (hn e.val e.property).1
  let (e : n.support) : Fintype (Fiber N e.val) := Fintype.ofFinite _
  let f (b : Exterior N n) :=
    if C (ExtGood A b U) then ∏ x : U, blockMass g lam N (internalMarks A b x.val) else 0
  rw [raw_exterior hn]
  have hmass :
      (∑' b : Exterior N n, if RightTotal b ∧ C (ExtGood A b U) then
        exteriorWeight g K b * ∏ x : U, blockMass g lam N (internalMarks A b x.val)
        else 0) =
      ∑' b : {b : Exterior N n // RightTotal b}, exteriorWeight g K b.val * f b.val := by
    let S : Set (Exterior N n) := {b | RightTotal b}
    calc
      _ = ∑' b, S.indicator (fun b => exteriorWeight g K b * f b) b := by
        apply tsum_congr
        intro b
        by_cases h : RightTotal b
        · have hs : b ∈ S := h
          have hcond : (RightTotal b ∧ C (ExtGood A b U)) = C (ExtGood A b U) :=
            propext (and_iff_right h)
          simp only [hcond, Set.indicator_of_mem hs, f, mul_ite, mul_zero]
        · have hs : b ∉ S := h
          simp only [h, false_and, ite_false, Set.indicator_of_notMem hs]
      _ = _ := (_root_.tsum_subtype S _).symm
  rw [hmass]
  let e (e' : n.support) :
      {b : Fiber N e'.val →₀ ℕ // b.sum (fun _ k => k) = n e'.val} ≃
        Allocation (Fiber N e'.val) (n e'.val) :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun b => by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      rfl
  let E : {b : Exterior N n // RightTotal b} ≃
      ((j : n.support) → Allocation (Fiber N j.val) (n j.val)) :=
    Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight e)
  rw [← E.symm.tsum_eq]
  have h (q : (e' : n.support) → Allocation (Fiber N e'.val) (n e'.val)) :
      exteriorWeight g K (E.symm q).val =
        ∏ e' : n.support, ∏ x, extIntensity g N K e'.val ^ (q e').val x /
          (((q e').val x).factorial : ℝ≥0∞) := by
    unfold exteriorWeight
    apply Finset.prod_congr rfl
    intro e' _
    rw [Finsupp.prod_fintype _ _ (by simp)]
    rfl
  simp_rw [h]
  rw [sum_labeled_bundles, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  have hb : (E.symm (fun e => allocation (w e))).val = wordCounts hn w := by
    funext j
    ext x
    rw [wordCounts_apply]
    rfl
  rw [hb]

end Phi44.Proofs.GPPS.Lifts
