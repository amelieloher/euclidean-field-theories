module

public import Phi44.Proofs.Foundations.GPPS.Lifts.Endpoints
import Phi44.Proofs.Foundations.GPPS.Lifts.BundleSum
import all Phi44.Proofs.Foundations.GPPS.Lifts.Split
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Microscopic lift sums with a test

The decomposition into independent blocks and labeled exterior copies from
GPPS Lemma 3.43 can keep an arbitrary test of the microscopic configuration
inside the sums.
-/

open Finset Phi44.GPPS Phi44.Proofs.GPPS.Lifts
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Switch

variable {V : Type} {N : ℕ} {U : Finset V} {ghost : Bool} {n : Current (Option V)}

private abbrev Exterior (N : ℕ) (n : Current (Option V)) :=
  (e : n.support) → Fiber N e.val →₀ ℕ

private abbrev Interior (N : ℕ) (U : Finset V) := U → Current (Fin N)

private abbrev RightTotal (b : Exterior N n) : Prop :=
  ∀ e : n.support, (b e).sum (fun _ k => k) = n e.val

private def axes (r : Interior N U) (b : Exterior N n) : Axes N U n :=
  (Equiv.sumPiEquivProdPi _).symm (r, b)

/-- Assemble the separate block currents with the assigned exterior copies. -/
@[expose] public noncomputable def packWord (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) : Current (Option (V × Fin N)) :=
  pack ((Equiv.sumPiEquivProdPi _).symm (r, wordCounts hn w))

private noncomputable def exteriorWeight (g : ℝ) (K : Edge (Option V) → ℝ≥0)
    (b : Exterior N n) : ℝ≥0∞ :=
  ∏ e : n.support, (b e).prod (fun _ k => extIntensity g N K e.val ^ k / (k.factorial : ℝ≥0∞))

private theorem sum_exterior (hn : Supported U ghost n)
    (g : ℝ) (K : Edge (Option V) → ℝ≥0) (f : Exterior N n → ℝ≥0∞) :
    (∑' b : {b : Exterior N n // RightTotal b}, exteriorWeight g K b.val * f b.val) =
      (∏ e : n.support, extIntensity g N K e.val ^ n e.val / ((n e.val).factorial : ℝ≥0∞)) *
        ∑' w : Words N n, f (wordCounts hn w) := by
  classical
  let : DecidableEq (n.support : Type) := Classical.decEq _
  let (e : n.support) : Finite (Fiber N e.val) := fiberFinite e.val (hn e.val e.property).1
  let (e : n.support) : Fintype (Fiber N e.val) := Fintype.ofFinite _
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

/-- At fixed projection, a tested sum of microscopic weights factors into
the exterior coefficient, the sum over placements, and the block weights. -/
public theorem tested_lift_words (hn : Supported U ghost n) (g lam : ℝ)
    (K : Edge (Option V) → ℝ≥0) (F : Current (Option (V × Fin N)) → ℝ≥0∞) :
    by
      classical
      exact
        (∑' m, if ProjectsTo m n then
          bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) m * F m
          else 0) =
        (∏ e : n.support, extIntensity g N K e.val ^ n e.val / ((n e.val).factorial : ℝ≥0∞)) *
          ∑' w : Words N n, ∑' r : U → Current (Fin N),
            (∏ x : U, bondWeight (blockCoupling g lam N) (r x)) * F (packWord hn r w) := by
  classical
  rw [tsum_pack (U := U) (ghost := ghost) hn _]
  · let e : Axes N U n ≃ Interior N U × Exterior N n := Equiv.sumPiEquivProdPi _
    rw [← e.symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    let f (b : Exterior N n) :=
      ∑' r : Interior N U, (∏ x : U, bondWeight (blockCoupling g lam N) (r x)) *
        F (pack (axes r b))
    have he (b : Exterior N n) :
        (∑' r : Interior N U, if ProjectsTo (pack (axes r b)) n then
          bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost)
            (pack (axes r b)) * F (pack (axes r b)) else 0) =
          if RightTotal b then exteriorWeight g K b * f b else 0 := by
      have hp (r : Interior N U) : ProjectsTo (pack (axes r b)) n ↔ RightTotal b :=
        pack_projects hn (axes r b)
      simp only [hp]
      split_ifs with hb
      · rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro r
        rw [pack_weight hn]
        change _ * exteriorWeight g K b * F (pack (axes r b)) =
          exteriorWeight g K b * (_ * F (pack (axes r b)))
        ac_rfl
      · simp
    change (∑' b : Exterior N n, ∑' r : Interior N U, if ProjectsTo (pack (axes r b)) n then
      bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost)
        (pack (axes r b)) * F (pack (axes r b)) else 0) = _
    simp_rw [he]
    have ht : (∑' b : Exterior N n, if RightTotal b then exteriorWeight g K b * f b else 0) =
        ∑' b : {b : Exterior N n // RightTotal b}, exteriorWeight g K b.val * f b.val := by
      let S : Set (Exterior N n) := {b | RightTotal b}
      calc
        _ = ∑' b, S.indicator (fun b => exteriorWeight g K b * f b) b := by
          apply tsum_congr
          intro b
          by_cases hb : RightTotal b
          · rw [ite_eq_left hb, Set.indicator_of_mem (show b ∈ S from hb)]
          · rw [ite_eq_right hb, Set.indicator_of_notMem (show b ∉ S from hb)]
        _ = _ := (_root_.tsum_subtype S _).symm
    rw [ht]
    exact sum_exterior hn g K f
  · intro m hm
    split at hm
    next h =>
      refine ⟨?_, h⟩
      by_contra hbad
      exact hm (by rw [bondWeight_zero_of_unsupported _ _ _ _ hbad, zero_mul])
    next => exact (hm rfl).elim

/-- The degree inside one ordinary block is the sum of its internal degree
and the histogram of its assigned exterior endpoints. -/
public theorem packWord_degree (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) (x : U) (i : Fin N) :
    by
      classical
      exact degree (packWord hn r w) (Lifts.inBlock x.val i) =
        degree (r x) i + histogram (wordEquiv hn w x) i := by
  classical
  unfold packWord
  rw [degree_pack hn, dite_eq_left x.property]
  change degree (r x) i + extDegree (wordCounts hn w) x.val i = _
  rw [extDegree_word hn]

/-- At each internal bond the assembled current has precisely the block's
current count. -/
public theorem packWord_internal_apply (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) (x : U) (i j : Fin N) :
    packWord hn r w s(Lifts.inBlock x.val i, Lifts.inBlock x.val j) = r x s(i, j) := by
  classical
  unfold packWord pack
  change (axisJoin (axes r (wordCounts hn w))).mapDomain place
    (place (n := n) ⟨Sum.inl x, s(i, j)⟩) = _
  rw [Finsupp.mapDomain_apply_of_injective (place_injective hn), axisJoin_apply]
  rfl

/-- At an exterior bond above a live projected edge the microscopic count is
the number of copies assigned to it. -/
public theorem packWord_external_apply (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) (e : n.support) (b : Fiber N e.val) :
    packWord hn r w b.val = histogram (w e) b := by
  classical
  unfold packWord pack
  change (axisJoin (axes r (wordCounts hn w))).mapDomain place
    (place (U := U) ⟨Sum.inr e, b⟩) = _
  rw [Finsupp.mapDomain_apply_of_injective (place_injective hn), axisJoin_apply]
  exact wordCounts_apply hn w e b

/-- The labeled construction projects to its prescribed current. -/
public theorem packWord_projects (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) :
    ProjectsTo (packWord hn r w) n := by
  classical
  unfold packWord
  apply (pack_projects hn _).mpr
  intro e
  change (wordCounts hn w e).sum (fun _ k => k) = n e.val
  let : Finite (Fiber N e.val) := fiberFinite e.val (hn e.val e.property).1
  let : Fintype (Fiber N e.val) := Fintype.ofFinite _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp_rw [wordCounts_apply]
  exact histogram_total (w e)

/-- The internal degrees at a site outside the block volume vanish. -/
public theorem packWord_degree_outside (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) {x : V} (hx : x ∉ U) (i : Fin N) :
    degree (packWord hn r w) (Lifts.inBlock x i) = 0 := by
  classical
  unfold packWord
  rw [degree_pack hn, dite_eq_right hx]
  change 0 + extDegree (wordCounts hn w) x i = 0
  rw [extDegree_outside hn _ hx, add_zero]

/-- Every exterior bond with positive microscopic count has a live projected
edge. -/
public theorem packWord_external_mem_support (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) (b : Edge (Option (V × Fin N)))
    (hb : ¬ (b.map blockSite).IsDiag) (hpos : 0 < packWord hn r w b) :
    b.map blockSite ∈ n.support := by
  classical
  let m := packWord hn r w
  have hp := packWord_projects hn r w
  have hm : b ∈ m.support := Finsupp.mem_support_iff.mpr hpos.ne'
  apply Finsupp.mem_support_iff.mpr
  rw [hp, Finsupp.sum]
  apply Nat.ne_of_gt (hpos.trans_le ?_)
  simpa [hb, m] using
    (Finset.single_le_sum (f := fun b' =>
      if ¬ (b.map blockSite).IsDiag ∧ b'.map blockSite = b.map blockSite then m b' else 0)
      (fun _ _ => Nat.zero_le _) hm)

/-- On a good placement an exterior bond is present exactly when one of the
assigned labels names it. -/
public theorem packWord_external_pos_iff (hn : Supported U ghost n)
    (r : U → Current (Fin N)) (w : Words N n) (b : Edge (Option (V × Fin N)))
    (hb : ¬ (b.map blockSite).IsDiag) :
    0 < packWord hn r w b ↔ ∃ (e : n.support) (i : Fin (n e.val)), (w e i).val = b := by
  classical
  constructor
  · intro h
    let e : n.support := ⟨b.map blockSite, packWord_external_mem_support hn r w b hb h⟩
    let f : Fiber N e.val := ⟨b, rfl⟩
    have hh : 0 < packWord hn r w f.val := h
    rw [packWord_external_apply] at hh
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hh
    have hi' : w e i = f := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
    exact ⟨e, i, congrArg Subtype.val hi'⟩
  · rintro ⟨e, i, rfl⟩
    rw [packWord_external_apply]
    apply Finset.card_pos.mpr
    exact ⟨i, by simp⟩

end Phi44.Proofs.GPPS.Switch
