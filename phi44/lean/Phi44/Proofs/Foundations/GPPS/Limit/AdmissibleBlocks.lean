module

public import Phi44.Proofs.Foundations.GPPS.Limit.AdmissibleLabels
public import Phi44.Proofs.Foundations.GPPS.Limit.EvenDegree
import Phi44.Proofs.Foundations.GPPS.Limit.BlockCode
import Mathlib.Data.Finsupp.Encodable

/-! # Admissible local blocks in every cylinder limit -/

open Filter MeasureTheory Set
open scoped ENNReal Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private def countAt (z : BarePair) (c : Bool) (e : Edge (Option Site)) : ℕ :=
  (if c then z.2 else z.1) e

private def latticeLabels (z : BarePair) (x : Site) : Set (ColouredPort Site) :=
  {p | ∃ (y : Site) (i : ℕ), y ∈ latticeNeighbours x ∧ p.2 = .inl (some y, i) ∧
    i < countAt z p.1 s(some x, some y)}

private theorem latticeLabels_eq_of_agree {z w : BarePair} {x : Site}
    (h : ∀ e ∈ latticeIncident x, z.1 e = w.1 e ∧ z.2 e = w.2 e) :
    latticeLabels z x = latticeLabels w x := by
  ext p
  refine exists_congr fun y => exists_congr fun i => and_congr_right fun hy => and_congr_right fun _ => ?_
  have he := h _ (Finset.mem_image_of_mem _ hy : s(some x, some y) ∈ latticeIncident x)
  cases p.1
  · simp only [countAt, Bool.false_eq_true, ite_false, he.1]
  · simp only [countAt, ite_true, he.2]

private theorem latticeLabels_of_lists {g lam : ℝ} {U : Finset Site} {η : Field}
    {x : Site} (hU : latticeNeighbours x ⊆ U) {n m : Current (Option Site)}
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 n ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0) :
    latticeLabels (n, m) x = Set.range (taggedPort (portList U n 0 x) (portList U m 0 x)) := by
  ext p
  rw [mem_range_taggedPort]
  have hport : (if p.1 then portList U m 0 x else portList U n 0 x) =
      portList U (if p.1 then m else n) 0 x := by cases p.1 <;> rfl
  rw [hport, mem_sourceless_portList]
  constructor
  · rintro ⟨y, i, hy, hp, hi⟩
    refine ⟨some y, i, hp, hU hy, fun h => ne_of_mem_latticeNeighbours hy (Option.some.inj h).symm, ?_⟩
    cases hp' : p.1 <;> simpa [countAt, hp'] using hi
  · rintro ⟨v, i, hp, _, _, hi⟩
    have he : s(some x, v) ∈ latticeIncident x := by
      by_contra h
      cases hp' : p.1
      · have hi' : i < n s(some x, v) := by simpa [hp'] using hi
        exact (Nat.not_lt_zero i) (incident_current_zero hU hn v h ▸ hi')
      · have hi' : i < m s(some x, v) := by simpa [hp'] using hi
        exact (Nat.not_lt_zero i) (incident_current_zero hU hm v h ▸ hi')
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp he
    have hv : v = some y := by
      rcases Sym2.eq_iff.mp heq with h | h
      · exact h.2.symm
      · exact (h.2.trans h.1).symm
    subst v
    exact ⟨y, i, hy, hp, by cases hp' : p.1 <;> simpa [countAt, hp'] using hi⟩

private theorem latticeLabels_of_support {q : TangledPair Site} (h : HasLatticeSupport q)
    (x : Site) : latticeLabels q.1 x = {p | IsActivePort q x p} := by
  ext p
  obtain ⟨c, p⟩ := p
  constructor
  · rintro ⟨y, i, hy, rfl, hi⟩
    change x ∈ (Set.univ : Set Site) ∧ y ∈ (Set.univ : Set Site) ∧
      some y ≠ some x ∧ i < (if c then q.1.2 else q.1.1) s(some x, some y)
    exact ⟨trivial, trivial, fun hh => ne_of_mem_latticeNeighbours hy (Option.some.inj hh).symm, hi⟩
  · intro hp
    cases p with
    | inr i =>
      have hh : i < (if c then (0 : Moment Site) x else (0 : Moment Site) x) := hp.2
      cases c <;> exact (Nat.not_lt_zero i hh).elim
    | inl v =>
      obtain ⟨y, i⟩ := v
      cases y with
      | none => exact (Bool.noConfusion (show false = true from hp.2.1))
      | some y =>
        have hi : i < countAt q.1 c s(some x, some y) := hp.2.2.2
        have hne : q.1.1 s(some x, some y) ≠ 0 ∨ q.1.2 s(some x, some y) ≠ 0 := by
          cases c
          · exact Or.inl (Nat.ne_of_gt ((Nat.zero_le i).trans_lt hi))
          · exact Or.inr (Nat.ne_of_gt ((Nat.zero_le i).trans_lt hi))
        obtain ⟨z, k, he⟩ := h _ hne
        have hy : y ∈ latticeNeighbours x := by
          rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (mem_latticeNeighbours x y).mpr ⟨k, Or.inl
              ((Option.some.inj hb).trans (congrArg (· + unitVec k) (Option.some.inj ha).symm))⟩
          · exact (mem_latticeNeighbours x y).mpr ⟨k, Or.inr
              (eq_sub_of_add_eq ((congrArg (· + unitVec k) (Option.some.inj hb)).trans (Option.some.inj ha).symm))⟩
        exact ⟨y, i, hy, rfl, hi⟩

private def hasBlockCertificate (x : Site) (q : TangledPair Site) : Prop :=
  ∃ (n m : Current (Option Site)) (M : BlockCode),
    q.1 ∈ bareAtom (latticeIncident x) n m ∧
      q.2 x = decodeBlock M ∧ AdmissibleMatrixOn (latticeLabels (n, m) x) (decodeBlock M)

private theorem measurable_hasBlockCertificate (x : Site) : MeasurableSet {q | hasBlockCertificate x q} := by
  classical
  have hh : {q | hasBlockCertificate x q} =
      ⋃ n : Current (Option Site), ⋃ m : Current (Option Site), ⋃ M : BlockCode,
        if AdmissibleMatrixOn (latticeLabels (n, m) x) (decodeBlock M) then
          {q : TangledPair Site | q.1 ∈ bareAtom (latticeIncident x) n m} ∩ {q | q.2 x = decodeBlock M}
        else ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, hasBlockCertificate, Set.mem_iUnion]
    refine exists_congr fun n => exists_congr fun m => exists_congr fun M => ?_
    by_cases h : AdmissibleMatrixOn (latticeLabels (n, m) x) (decodeBlock M) <;> simp [h]
  rw [hh]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun M => ?_
  split_ifs
  · have hq : Measurable fun q : TangledPair Site => q.2 x :=
      (measurable_pi_apply x).comp measurable_snd
    exact (measurable_fst (measurable_bareAtom (latticeIncident x) n m)).inter
      (hq (measurableSet_singleton (decodeBlock M)))
  · exact MeasurableSet.empty

private theorem certificate_cylinder (x : Site) : IsCurrentCylinder {q | hasBlockCertificate x q} := by
  refine ⟨latticeIncident x, {x}, fun p q h h' => ?_⟩
  change (∃ n m M, p.1 ∈ bareAtom (latticeIncident x) n m ∧
      p.2 x = decodeBlock M ∧ AdmissibleMatrixOn (latticeLabels (n, m) x) (decodeBlock M)) ↔ _
  have hx := h' _ (Finset.mem_singleton_self x)
  have heq (n m : Current (Option Site)) :
      p.1 ∈ bareAtom (latticeIncident x) n m ↔ q.1 ∈ bareAtom (latticeIncident x) n m := by
    change ((∀ e ∈ latticeIncident x, p.1.1 e = n e) ∧ (∀ e ∈ latticeIncident x, p.1.2 e = m e)) ↔
      ((∀ e ∈ latticeIncident x, q.1.1 e = n e) ∧ (∀ e ∈ latticeIncident x, q.1.2 e = m e))
    exact and_congr (forall₂_congr fun e he => by rw [(h e he).1])
      (forall₂_congr fun e he => by rw [(h e he).2])
  change (∃ n m M, p.1 ∈ bareAtom (latticeIncident x) n m ∧
      p.2 x = decodeBlock M ∧ AdmissibleMatrixOn (latticeLabels (n, m) x) (decodeBlock M)) ↔
    (∃ n m M, q.1 ∈ bareAtom (latticeIncident x) n m ∧
      q.2 x = decodeBlock M ∧ AdmissibleMatrixOn (latticeLabels (n, m) x) (decodeBlock M))
  simp only [hx, heq]

private theorem certificate_of_finite_atom {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) (r : ℕ) {x : Site} (hx : x ∈ box r)
    (hr : latticeNeighbours x ⊆ box r) {n m : Current (Option Site)}
    (hn : currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n ≠ 0)
    (hm : currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m ≠ 0)
    (τ : LocalTanglings (box r) n m 0 0) (hτ : tanglingWeight ρ (box r) n m 0 0 τ ≠ 0) :
    hasBlockCertificate x (labelTanglings (box r) n m 0 0 τ) := by
  classical
  let q := labelTanglings (box r) n m 0 0 τ
  let z : box r := ⟨x, hx⟩
  let M := encodeBlock (q.2 x)
  have hM : decodeBlock M = q.2 x := labelTanglings_encode_decode τ x
  refine ⟨n, m, M, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, hM.symm, ?_⟩
  have h₀ : ρ _ _ (τ z) ≠ 0 := by
    intro hz
    exact hτ (Finset.prod_eq_zero (Finset.mem_univ z) hz)
  obtain ⟨_, _, h⟩ := hρ
  have had := (h _ _ (even_ports_of_weight_ne_zero hn z) (even_ports_of_weight_ne_zero hm z)).2.1 _ h₀
  rw [hM, latticeLabels_of_lists hr hn hm, show q.2 x = _ from labelTanglings_block τ z]
  exact admissibleMatrixOn_of_admissible (sourceless_portList_nodup _ _ _) (sourceless_portList_nodup _ _ _) had

/-- On every cylinder limit the block partitions remain admissible. -/
public theorem mixed_limit_admissible_blocks {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P) :
    ∀ᵐ q ∂P, HasAdmissibleBlocks q := by
  have he (x : Site) : ∀ᵐ q ∂P, hasBlockCertificate x q := by
    let E := {q | hasBlockCertificate x q}
    have hbox : ∀ᶠ r in atTop, latticeNeighbours x ⊆ box r :=
      (eventually_all_finset _).mpr fun y _ => eventually_mem_box y
    have hn : ∀ᶠ r in atTop, mixedLaw g lam ρ r Eᶜ = 0 := by
      filter_upwards [eventually_mem_box x, hbox] with r hx hr
      apply mixed_law_null_of_atoms r (measurable_hasBlockCertificate x).compl
      intro n m hn hm τ hτ hh
      exact hh (certificate_of_finite_atom hρ r hx hr hn hm τ hτ)
    have hc : IsCurrentCylinder Eᶜ := by
      obtain ⟨F, S, h⟩ := certificate_cylinder x
      exact ⟨F, S, fun p q hp hq => not_congr (h p q hp hq)⟩
    have hh := mixed_limit_ae_not_of_eventual_null hP (measurable_hasBlockCertificate x).compl hc hn
    exact hh.mono fun _ h => not_not.mp h
  filter_upwards [mixed_limit_lattice_support hP, ae_all_iff.mpr he] with q hq h
  intro x
  obtain ⟨n, m, M, hcounts, hM, had⟩ := h x
  have hset : latticeLabels q.1 x = latticeLabels (n, m) x :=
    latticeLabels_eq_of_agree fun e he' => ⟨hcounts.1 e he', hcounts.2 e he'⟩
  rw [← hset, latticeLabels_of_support hq, ← hM] at had
  exact had

end Phi44.Proofs.GPPSLimit
