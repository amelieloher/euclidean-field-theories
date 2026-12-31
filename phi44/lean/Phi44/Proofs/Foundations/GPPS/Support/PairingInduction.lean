module

public import Phi44.Proofs.Foundations.GPPS.Support.PairingData
public import Phi44.Proofs.Foundations.GPPS.Support.ComponentSum
import Phi44.Proofs.Foundations.GPPS.Support.ComplementBound
import Phi44.Proofs.Foundations.GPPS.Support.ComplementScale
import Phi44.Proofs.Foundations.GPPS.Support.ExchangeTilt
import Phi44.Proofs.Foundations.GPPS.Support.GoodComponent
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Phi44.Proofs.Foundations.GPPS.Support.ScaledPartitionMass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Prescribed pairings in the complete-block law

GPPS Lemma 4.6, equation (4.1), at each fixed mass for all sufficiently
large sizes. The induction hypothesis at one reference mass transfers to
the interval of effective masses of all the unexplored blocks.
-/

open Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem headPair_inter {k : ℕ} {V : Type} [DecidableEq V]
    (e : Fin (k + 1) × Bool ↪ V) {A : Finset V}
    (hx : e (0, false) ∈ A) (hy : e (0, true) ∈ A)
    (hA : Disjoint A (pairMarkSet (pairTail e))) :
    pairMarkSet e ∩ A = {e (0, false), e (0, true)} := by
  ext z
  rw [pairMarkSet_split, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hz | hz, hza⟩
    · exact hz
    · exact (Finset.disjoint_left.mp hA hza hz).elim
  · intro hz
    refine ⟨Or.inl hz, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

private theorem headPair_sdiff_card {k : ℕ} {V : Type} [DecidableEq V]
    (e : Fin (k + 1) × Bool ↪ V) {A : Finset V}
    (hx : e (0, false) ∈ A) (hy : e (0, true) ∈ A)
    (hA : Disjoint A (pairMarkSet (pairTail e))) :
    (pairMarkSet e \ A).card = 2 * k := by
  rw [Finset.card_sdiff, Finset.inter_comm A, headPair_inter e hx hy hA, Finset.card_pair, pairMarkSet_card]
  · omega
  · exact e.injective.ne (fun h => Bool.false_ne_true (congrArg Prod.snd h))

public theorem prescribed_pairs_lower (hSwitch : GPPSIsingSwitching.Stmt)
    (hMom : GPPSBlockMoments.Stmt) {g : ℝ} (hg : 0 < g) (k : ℕ) (lam : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ e : Fin k × Bool ↪ Fin N,
      ENNReal.ofReal ε * (blockMass g lam N (pairMarkSet e) * blockMass g lam N ∅) ≤
        doubleEventMass g lam N (pairMarkSet e) ∅ (prescribedPairs e) := by
  classical
  induction k generalizing lam with
  | zero =>
    refine ⟨1, zero_lt_one, Eventually.of_forall fun N e => ?_⟩
    have he (q : CurrentPair (Fin N)) : prescribedPairs e q := fun i => Fin.elim0 i.1
    rw [ENNReal.ofReal_one, one_mul, doubleEventMass]
    simp only [he, ite_true, ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      blockMass, le_refl]
  | succ k ih =>
    obtain ⟨C, hC, hG⟩ := twoMark_good_component (lam := lam) hSwitch hMom hg (2 * k)
    let B := (3 * g) ^ (1 / 2 : ℝ) * C + |8 + lam|
    let lo := -8 - B
    let hi := -8 + B
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hlohi : lo ≤ hi := by dsimp [lo, hi]; linarith
    have heven : Even (2 * k) := ⟨k, by omega⟩
    obtain ⟨a, ha, hA⟩ := ih lo
    obtain ⟨c, hc, hcomp⟩ := compact_event_lower hMom hg hlohi ha heven (show Even 0 from ⟨0, rfl⟩)
    obtain ⟨b, hb, hQ⟩ := complement_ratio_lower (lam := lam) hMom hg hC heven
    obtain ⟨f, _, hf, _, hP⟩ := scaled_partition_bounds (lam := lam) hMom hg (k := 2) ⟨1, rfl⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hA.and
      (hcomp.and (((hMom g hg lo 0).2.2.1).and ((hMom g hg hi 0).2.2.1))))
    refine ⟨c * (b : ℝ) / 2, by positivity, ?_⟩
    filter_upwards [hG, hQ, hP, complement_size_eventually C (max M 1),
      (hMom g hg lam 2).2.2.1] with N hG hQ hP hsize hmass e
    let : DecidableEq (Fin N) := instDecidableEqFin N
    let x := e (0, false)
    let y := e (0, true)
    let S := pairMarkSet e
    let P : Finset (Fin N) := {x, y}
    let R := pairMarkSet (pairTail e)
    let Z := blockMass g lam N ∅
    let ZP := blockMass g lam N P
    let W := blockMass g lam N S
    let K := blockCoupling g lam N
    let D (A : Finset (Fin N)) := x ∈ A ∧ y ∈ A ∧ (A.card : ℝ) ≤ C * Real.sqrt N ∧ Disjoint A R
    let J := (Finset.univ : Finset (Finset (Fin N))).filter D
    let F (A : Finset (Fin N)) (q : CurrentPair (Fin (Fintype.card (Fin N) - A.card))) : ℝ≥0∞ :=
      if h : Disjoint A R then if prescribedPairs (removeHeadMarks e A h) q then 1 else 0 else 0
    have hxy : x ≠ y := e.injective.ne (fun h => Bool.false_ne_true (congrArg Prod.snd h))
    have hPc : P.card = 2 := Finset.card_pair hxy
    have hZP : ZP ≠ ⊤ := by
      unfold ZP
      rw [blockMass_eq_marks_card, hPc]
      exact hmass.2.2.2.2.ne
    have hZPpos : 0 < ZP := by
      by_contra hn
      have hh := (hP P hPc).1
      change (f : ℝ≥0∞) * Z ≤ markScale g N ^ 2 * ZP at hh
      rw [le_zero_iff.mp (le_of_not_gt hn), mul_zero] at hh
      exact (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hf.ne') (blockMass_empty_pos g lam N).ne').not_ge hh
    have hD (A : Finset (Fin N)) : A ∈ J ↔ D A := by simp [J]
    have hW : (2 : ℝ≥0∞)⁻¹ * (ZP * Z) ≤
        ∑ A ∈ J, componentEventMass A x P ∅ K (fun _ => 1) := by
      rw [sum_componentEventMass_eq]
      refine (hG x y hxy R (pairMarkSet_card _).le
        (head_not_mem_pairTail e false) (head_not_mem_pairTail e true)).trans ?_
      unfold doubleEventMass
      apply ENNReal.tsum_le_tsum
      intro q
      simp only [hD, D, mem_component.mpr (Relation.ReflTransGen.refl :
        IsingConnected Finset.univ (q.1 + q.2) x x), true_and]
      split <;> exact le_rfl
    have hOne (A : Finset (Fin N)) (hAj : A ∈ J) :
        (ENNReal.ofReal c * b * W) * componentEventMass A x P ∅ K (fun _ => 1) ≤
          ZP * componentEventMass A x S ∅ K (F A) := by
      obtain ⟨hx, hy, hAc, hAr⟩ := (hD A).mp hAj
      let m := Fintype.card (Fin N) - A.card
      let l := restrictedMass g lam N m
      have hmn : max M 1 ≤ m := hsize A hAc
      have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hmn)
      have hL : l ∈ Set.Icc lo hi :=
        complementMass_mem_Icc hg (by omega : 0 < N) A hAc
      obtain ⟨hIH, hC', hLo, hHi⟩ := hM m ((le_max_left M 1).trans hmn)
      have hfin : blockMass g l m ∅ ≠ ⊤ := by
        have hLpos : 0 < blockExchange g l m :=
          hHi.2.1.trans_le (blockExchange_antitone hg m hL.2)
        exact ne_top_of_le_ne_top hLo.2.2.2.1.ne
          (blockMass_antitone hg hL.1 hLpos.le hLo.2.1 ∅)
      have hS : S.card = 2 * k + 2 := by rw [pairMarkSet_card]; omega
      have hR : (S \ A).card = 2 * k := headPair_sdiff_card e hx hy hAr
      have hmarks : complementMarkSet A S = pairMarkSet (removeHeadMarks e A hAr) :=
        complementMarkSet_eq_tail e A hx hy hAr
      apply component_normalized_lower hg A S P hx (headPair_inter e hx hy hAr) (F A)
        (ENNReal.ofReal c) b hm0 hfin (hQ A S P hAc hS hPc hR)
      dsimp only
      rw [hmarks]
      have hmass' := hC' (pairMarkSet (removeHeadMarks e A hAr)) ∅ (pairMarkSet_card _) rfl
        (prescribedPairs (removeHeadMarks e A hAr)) (hIH _) l hL
      rw [doubleEventMass_eq_tested] at hmass'
      apply hmass'.trans_eq
      unfold testedPairMass
      refine tsum_congr fun q => ?_
      simp only [F, dite_eq_left hAr, l, m]
    have hsum : (ENNReal.ofReal c * b * W) *
        (∑ A ∈ J, componentEventMass A x P ∅ K (fun _ => 1)) ≤
        ZP * (∑ A ∈ J, componentEventMass A x S ∅ K (F A)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum hOne
    have hgood : (∑ A ∈ J, componentEventMass A x S ∅ K (F A)) ≤
        doubleEventMass g lam N S ∅ (prescribedPairs e) := by
      apply sum_componentEventMass_le J x S F
      · intro A hAj q
        have hAr := ((hD A).mp hAj).2.2.2
        simp only [F, dite_eq_left hAr]
        split <;> simp
      · intro A hAj q hq hne
        obtain ⟨_, hy, _, hAr⟩ := (hD A).mp hAj
        apply prescribedPairs_of_component e q hq hy hAr
        simp only [F, dite_eq_left hAr, ne_eq, ite_eq_right_iff, not_forall] at hne
        exact hne.1
    change ENNReal.ofReal (c * (b : ℝ) / 2) * (W * Z) ≤ _
    apply (ENNReal.mul_le_mul_iff_right hZPpos.ne' hZP).mp
    calc
      _ = (ENNReal.ofReal c * b * W) * ((2 : ℝ≥0∞)⁻¹ * (ZP * Z)) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc.le,
          ENNReal.ofReal_coe_nnreal]
        have htwo : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
        rw [htwo]
        ac_rfl
      _ ≤ _ := (mul_le_mul_right hW _).trans (hsum.trans (mul_le_mul_right hgood _))

end Phi44.Proofs.GPPSSupport
