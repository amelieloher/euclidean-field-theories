module

public import Phi44.Proofs.Foundations.GPPS.Mag.Gap
import all Phi44.Proofs.Foundations.GPPS.Mag.Comparison
import all Phi44.Proofs.Foundations.GPPS.Perc.Pairing
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass

/-! # A sourced connection to the ghost in GPPS (6.1)

Switching with both ghost flags on forces full pairing for each positive
atom. Failure of ordinary pairing then forces a path to the ghost.
-/

open Filter MeasureTheory Relation
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSPerc Phi44.Proofs.GPPSCluster

private theorem full_pairing (hs : GPPSTangledSwitching.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {U : Finset Site} {K : Edge (Option Site) → ℝ≥0} {A : Moment Site}
    (hoff : ∀ z ∉ U, A z = 0)
    {n m : Current (Option Site)} (τ : LocalTanglings U n m A 0)
    (hn : currentWeight g lam U true K A n ≠ 0)
    (hm : currentWeight g lam U false K 0 m ≠ 0)
    (hτ : tanglingWeight ρ U n m A 0 τ ≠ 0) :
    TangledPairing U true 0 A (uncolouredGraph U true (labelTanglings U n m A 0 τ) A 0).adj := by
  classical
  let G q := uncolouredGraph U true q A 0
  let P q := TangledPairing U true 0 A (G q).adj
  let good (q : TangledPair Site) : ℝ≥0∞ := if P q then 1 else 0
  let bad (q : TangledPair Site) : ℝ≥0∞ := if P q then 0 else 1
  have hb : (fun q => bad q + good q) = fun _ => 1 := by
    funext q
    by_cases h : P q <;> simp [bad, good, h]
  have hsw := (hs g hg lam).2.2.2 ρ hρ Site U U (Finset.Subset.refl U) true true K 0 A
    (fun _ => rfl) (fun h => Bool.noConfusion h) hoff (fun h => Bool.noConfusion h)
    (fun _ => 1) (fun _ _ _ _ _ _ => rfl) ⟨1, fun _ => le_rfl⟩
  simp only [zero_add] at hsw
  have hg' : tangledSum g lam ρ U U true true K A 0 good =
      currentMass g lam U true K A * currentMass g lam U true K 0 := by
    rw [← hsw.2.2, tangledSum_one hρ 0 A true true hoff, mul_comm]
  have hadd := tangledSum_add (g := g) (lam := lam) (ρ := ρ) (U := U) (K := K)
    (A := A) (B := 0) (ghost := true) (ghost' := true) bad good
  rw [hb, tangledSum_one hρ A 0 true true (fun _ _ => rfl), ← hg'] at hadd
  have hfin : tangledSum g lam ρ U U true true K A 0 good ≠ ⊤ := hsw.2.1.ne
  have hz : tangledSum g lam ρ U U true true K A 0 bad = 0 := by
    exact (ENNReal.add_left_inj hfin).mp (hadd.symm.trans (zero_add _).symm)
  have heq : currentWeight g lam U true K 0 m = currentWeight g lam U false K 0 m := by
    have hc : bondWeight (cutCoupling K U true) m = bondWeight (cutCoupling K U false) m := by
      unfold bondWeight Finsupp.prod
      refine Finset.prod_congr rfl fun e he' => ?_
      have h := Phi44.Proofs.GPPS.Switch.current_endpoint hm (Finsupp.mem_support_iff.mp he')
      have ht : ∀ z ∈ e, (z : Option Site).elim (true = true) (· ∈ U) := by
        intro z hz
        cases z with
        | none => rfl
        | some z => exact h _ hz
      have hct : cutCoupling K U true e = K e := by
        unfold cutCoupling
        exact ite_eq_left ht
      have hcf : cutCoupling K U false e = K e := by
        unfold cutCoupling
        exact ite_eq_left h
      dsimp only
      rw [hct, hcf]
    simp only [currentWeight, hc]
  unfold tangledSum at hz
  have hnm := ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp hz n) m
  rw [heq, mul_eq_zero] at hnm
  have hin := hnm.resolve_left (mul_ne_zero hn hm)
  have hatom := ENNReal.tsum_eq_zero.mp hin τ
  by_contra hp
  exact hτ (by simpa only [bad, show ¬ P (labelTanglings U n m A 0 τ) from hp, ite_false, mul_one]
    using hatom)

private theorem pairing_iff_reach {U : Finset Site} {x y : Site} (hx : x ∈ U) (hy : y ∈ U)
    (hne : x ≠ y) (ghost : Bool) (G : TangledGraph Site (Port Site)) :
    TangledPairing U ghost 0 (pairMoment x y) G.adj ↔
      ReflTransGen (fun a b => a.elim (ghost = true) (fun v => v.1 ∈ U) ∧
        b.elim (ghost = true) (fun v => v.1 ∈ U) ∧ G.adj a b)
        (some (x, .inr 0)) (some (y, .inr 0)) := by
  classical
  let A := pairMoment x y
  let u : TangledVertex Site (Port Site) := some (x, .inr 0)
  let v : TangledVertex Site (Port Site) := some (y, .inr 0)
  let R : TangledVertex Site (Port Site) → TangledVertex Site (Port Site) → Prop :=
    fun a b => a.elim (ghost = true) (fun w => w.1 ∈ U) ∧ b.elim (ghost = true) (fun w => w.1 ∈ U) ∧ G.adj a b
  let M : Finset (TangledVertex Site (Port Site)) :=
    U.biUnion fun z => (Finset.range (A z)).image fun i => some (z, Sum.inr i)
  have hm : M = {u, v} := by
    ext a
    simp only [M, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨z, _, i, hi, rfl⟩
      by_cases hzx : z = x
      · subst z
        have ha : A x = 1 := by simp [A, pairMoment, hne]
        have h0 : i = 0 := by omega
        simp [u, h0]
      · by_cases hzy : z = y
        · subst z
          have ha : A y = 1 := by simp [A, pairMoment, hne.symm]
          have h0 : i = 0 := by omega
          simp [v, h0]
        · change i < pairMoment x y z at hi
          rw [pairMoment_zero hzx hzy] at hi
          exact (Nat.not_lt_zero _ hi).elim
    · rintro (rfl | rfl)
      · exact ⟨x, hx, 0, by simp [A, pairMoment, hne], rfl⟩
      · exact ⟨y, hy, 0, by simp [A, pairMoment, hne.symm], rfl⟩
  have hpar : ¬ Odd (∑ z ∈ U, A z) := by
    change ¬ Odd (∑ z ∈ U, pairMoment x y z)
    rw [pairMoment_sum hx hy]
    decide
  unfold TangledPairing
  have hh : ¬ Odd (∑ z ∈ U, pairMoment x y z) := hpar
  simp only [Pi.zero_apply, zero_add, hh, and_false, ite_false, Finset.union_empty]
  have hh' : (∀ a ∈ M, Even (M.filter fun b => ReflTransGen R a b).card) ↔ ReflTransGen R u v := by
    rw [hm]
    have huv : u ≠ v := fun h => hne (congrArg Prod.fst (Option.some.inj h))
    have _ : Std.Symm R := ⟨fun _ _ h =>
      ⟨h.2.1, h.1, ⟨h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩⟩⟩
    constructor
    · intro h
      by_contra hno
      have hh := h u (Finset.mem_insert_self _ _)
      rw [Finset.filter_insert, ite_eq_left (show ReflTransGen R u u from .refl),
        Finset.filter_singleton, ite_eq_right hno] at hh
      simp at hh
    · intro h a ha
      have he : ({u, v} : Finset _).filter (ReflTransGen R a) = {u, v} := by
        apply Finset.filter_eq_self.mpr
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact .refl
        · exact h
        · exact symm h
        · exact .refl
      rw [he, Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using huv),
        Finset.card_singleton]
      decide
  convert hh' using 1
  apply forall_congr' fun a => ?_
  apply imp_congr
  · simp only [M, A, Finset.mem_biUnion, Finset.mem_image]
  · apply Eq.to_iff
    congr 1
    congr 1
    ext b
    simp only [Finset.mem_filter, M, A, Finset.mem_biUnion, Finset.mem_image, R]

private theorem lift_erased_reach {U : Finset Site} {A : Moment Site} {q : TangledPair Site}
    {u : ClusterVertex} (hu : IsGraphVertex U true q A 0 u)
    {v : TangledVertex Site (Port Site)}
    (h : ReflTransGen (uncolouredGraph U true q A 0).adj (eraseColour q.1.1 A u) v) :
    ∃ a : ClusterVertex, IsGraphVertex U true q A 0 a ∧ eraseColour q.1.1 A a = v ∧
      ReflTransGen (tangledGraph U true q A 0).adj u a := by
  induction h with
  | refl => exact ⟨u, hu, rfl, .refl⟩
  | @tail b c hb hc ih =>
    obtain ⟨a, ha, he, hp⟩ := ih
    obtain ⟨_, _, hc⟩ := hc
    have hh := hc.2
    change (∃ i j, (tangledGraph U true q A 0).adj i j ∧
      eraseColour q.1.1 A i = b ∧ eraseColour q.1.1 A j = c) ∨
      (∃ i j, (tangledGraph U true q A 0).adj i j ∧
      eraseColour q.1.1 A i = c ∧ eraseColour q.1.1 A j = b) at hh
    have hstep : ∃ i j, (tangledGraph U true q A 0).adj i j ∧
       eraseColour q.1.1 A i = b ∧ eraseColour q.1.1 A j = c := by
      rcases hh with hh | ⟨i, j, ⟨hi, hj, hij⟩, hci, hbj⟩
      · exact hh
      · exact ⟨j, i, ⟨hj, hi, hij.symm⟩, hbj, hci⟩
    obtain ⟨i, j, hij, hi, hj⟩ := hstep
    have hai : a = i := by
      by_contra hn
      exact erase_ne ha hij.1 hn (he.trans hi.symm)
    exact ⟨j, hij.2.1, hj, hp.tail (hai.symm ▸ hij)⟩

/-- On a positive atom excluded by the ordinary pairing event, the first
source connects to the ghost in the coloured graph. -/
public theorem sourced_reaches_ghost (hs : GPPSTangledSwitching.Stmt) {g lam : ℝ} (hg : 0 < g)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {U : Finset Site}
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    {K : Edge (Option Site) → ℝ≥0} {n m : Current (Option Site)}
    (τ : LocalTanglings U n m (pairMoment x y) 0)
    (hn : currentWeight g lam U true K (pairMoment x y) n ≠ 0)
    (hm : currentWeight g lam U false K 0 m ≠ 0)
    (hτ : tanglingWeight ρ U n m (pairMoment x y) 0 τ ≠ 0)
    (hbad : badPairing U (pairMoment x y) (labelTanglings U n m (pairMoment x y) 0 τ) ≠ 0) :
    ReflTransGen (tangledGraph U true (labelTanglings U n m (pairMoment x y) 0 τ)
      (pairMoment x y) 0).adj (some (x, (false, .inr 0))) none := by
  classical
  let A := pairMoment x y
  let q := labelTanglings U n m A 0 τ
  let G := uncolouredGraph U true q A 0
  have hfull := full_pairing hs hg hρ
    (fun z hz => pairMoment_zero (fun e => hz (e.symm ▸ hx)) (fun e => hz (e.symm ▸ hy))) τ hn hm hτ
  have h := (pairing_iff_reach hx hy hne true G).mp hfull
  have hno : ¬ TangledPairing U false 0 A G.adj := fun hh => hbad (by simp [badPairing, A, G, q, hh])
  let R (a b : TangledVertex Site (Port Site)) :=
    a.elim (true = true) (fun v => v.1 ∈ U) ∧ b.elim (true = true) (fun v => v.1 ∈ U) ∧ G.adj a b
  let R' (a b : TangledVertex Site (Port Site)) :=
    a.elim (false = true) (fun v => v.1 ∈ U) ∧ b.elim (false = true) (fun v => v.1 ∈ U) ∧ G.adj a b
  let u : TangledVertex Site (Port Site) := some (x, .inr 0)
  have hwalk {v} (h : ReflTransGen R u v) : v ≠ none →
      ReflTransGen R' u v ∨ ReflTransGen R u none := by
    induction h with
    | refl => exact fun _ => Or.inl .refl
    | @tail a b h hab ih =>
      intro hb
      by_cases ha : a = none
      · exact Or.inr (ha ▸ h)
      · rcases ih ha with h | h
        · have hc : R' a b := by
            rcases a with _ | a <;> rcases b with _ | b
            · contradiction
            · contradiction
            · contradiction
            · exact hab
          exact Or.inl (h.tail hc)
        · exact Or.inr h
  have hghost := (hwalk h (by simp)).resolve_left fun hh =>
    hno ((pairing_iff_reach hx hy hne false G).mpr hh)
  have hv : IsGraphVertex U true q A 0 (some (x, (false, .inr 0))) :=
    ⟨hx, by simp [A, pairMoment, hne]⟩
  have hp : ReflTransGen G.adj (eraseColour q.1.1 A (some (x, (false, .inr 0)))) none :=
    ReflTransGen.mono (fun _ _ e => e.2.2) _ _ hghost
  obtain ⟨a, _, ha, hpath⟩ := lift_erased_reach hv hp
  have : a = none := by
    cases a with
    | none => rfl
    | some a => simp [eraseColour] at ha
  exact this ▸ hpath

end Phi44.Proofs.GPPSMag
