module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.PartitionSupport
import Phi44.Proofs.Foundations.GPPS.Support.Switch
import Phi44.Proofs.Foundations.GPPS.Support.Normalization
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Phi44.Proofs.Foundations.GPPS.Support.Limit
import Mathlib.Data.Finset.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Positivity of tanglings

GPPS Proposition 4.1, §4.4. The prescribed-pairing estimate and the
finite-cost merger bound give a positive atom bound in the single-source
law. Finite Ising switching transfers it to admissible two-colour atoms,
and a finite minimum passes to every common block subsequence.
-/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open GPPS GPPSSupport

private def markEmbedding {N s t : ℕ} (hN : s + t ≤ N) : Fin s ⊕ Fin t ↪ Fin N where
  toFun i := ⟨markIndex i, by
    cases i with
    | inl a => exact a.isLt.trans_le ((Nat.le_add_right s t).trans hN)
    | inr b => exact (Nat.add_lt_add_left b.isLt s).trans_le hN⟩
  inj' i j h := by
    have hh := congrArg Fin.val h
    change markIndex i = markIndex j at hh
    rcases i with a | b <;> rcases j with a' | b'
    · exact congrArg Sum.inl (Fin.ext hh)
    · exact (Nat.ne_of_lt (a.isLt.trans_le (Nat.le_add_right _ _)) hh).elim
    · exact (Nat.ne_of_lt (a'.isLt.trans_le (Nat.le_add_right _ _)) hh.symm).elim
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel hh))

private theorem markEmbedding_range {N s t : ℕ} (hN : s + t ≤ N) :
    markedVertices (markEmbedding hN) = blockMarks N 0 (s + t) := by
  ext x
  simp only [mem_markedVertices, Set.mem_range, blockMarks, Finset.mem_filter,
    Finset.mem_univ, true_and, Nat.zero_le, zero_add]
  constructor
  · rintro ⟨i, rfl⟩
    change markIndex i < s + t
    cases i with
    | inl a => exact a.isLt.trans_le (Nat.le_add_right s t)
    | inr b => exact Nat.add_lt_add_left b.isLt s
  · intro hx
    by_cases h : x.val < s
    · exact ⟨.inl ⟨x.val, h⟩, Fin.ext rfl⟩
    · exact ⟨.inr ⟨x.val - s, by omega⟩, Fin.ext (by
        change s + (x.val - s) = x.val
        omega)⟩

private def labelColor {s t : ℕ} (i : Fin s ⊕ Fin t) : Bool :=
  i.elim (fun _ => false) (fun _ => true)

private theorem admissible_color_class_even {s t : ℕ} {p : LocalTangling s t}
    (hp : IsAdmissible p) (i : Fin s ⊕ Fin t) :
    (by
      classical
      exact Even ((Finset.univ : Finset (Fin s ⊕ Fin t)).filter
        (fun j => p i j = true ∧ labelColor i = labelColor j)).card) := by
  classical
  let L := (Finset.univ : Finset (Fin s)).filter (fun j => p i (.inl j) = true)
  let R := (Finset.univ : Finset (Fin t)).filter (fun j => p i (.inr j) = true)
  cases i with
  | inl a =>
    have he : (Finset.univ : Finset (Fin s ⊕ Fin t)).filter (fun j =>
        p (.inl a) j = true ∧ labelColor (.inl a : Fin s ⊕ Fin t) = labelColor j) =
        L.disjSum (∅ : Finset (Fin t)) := by
      ext z
      cases z <;> simp [L, labelColor]
    rw [he, Finset.card_disjSum, Finset.card_empty, add_zero]
    exact (hp.2 (.inl a)).1
  | inr b =>
    have he : (Finset.univ : Finset (Fin s ⊕ Fin t)).filter (fun j =>
        p (.inr b) j = true ∧ labelColor (.inr b : Fin s ⊕ Fin t) = labelColor j) =
        (∅ : Finset (Fin s)).disjSum R := by
      ext z
      cases z <;> simp [R, labelColor]
    rw [he, Finset.card_disjSum, Finset.card_empty, zero_add]
    exact (hp.2 (.inr b)).2

private theorem sourcedAtom_as_event {g lam : ℝ} {N s t : ℕ} (hN : s + t ≤ N)
    (p : LocalTangling s t) :
    sourcedAtom g lam N s t p =
      doubleEventMass g lam N (markedVertices (markEmbedding hN)) ∅
        (realizesClasses (markEmbedding hN) (fun i j => p i j = true)) := by
  classical
  rw [markEmbedding_range]
  unfold sourcedAtom doubleEventMass
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro n
  apply tsum_congr
  intro m
  have he : Realizes p (n + m) ↔
      realizesClasses (markEmbedding hN) (fun i j => p i j = true) (n, m) := by
    constructor
    · intro h i j
      exact (h i j (markEmbedding hN i) (markEmbedding hN j) rfl rfl).symm
    · intro h i j u v hu hv
      have hu' : markEmbedding hN i = u := Fin.ext hu.symm
      have hv' : markEmbedding hN j = v := Fin.ext hv.symm
      rw [← hu', ← hv']
      exact (h i j).symm
  simp only [he]

private theorem atom_lower (hSwitch : GPPSIsingSwitching.Stmt)
    (hMom : GPPSBlockMoments.Stmt) {g lam : ℝ} (hg : 0 < g)
    {s t : ℕ} (hs : Even s) (ht : Even t) {p : LocalTangling s t} (hp : IsAdmissible p) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ᶠ N in atTop, (c : ℝ≥0∞) ≤ blockTanglingMass g lam N s t p := by
  obtain ⟨k, hk⟩ := hs.add ht
  have hk' : Fintype.card (Fin s ⊕ Fin t) = 2 * k := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hcolor : Equivalence (fun i j => p i j = true ∧ labelColor i = labelColor j) :=
    ⟨fun i => ⟨hp.1.refl i, rfl⟩, fun h => ⟨hp.1.symm h.1, h.2.symm⟩,
      fun h₁ h₂ => ⟨hp.1.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩⟩
  obtain ⟨a, ha, hAtom⟩ := even_partition_lower (lam := lam) hSwitch hMom hg hp.1 hcolor
    (fun _ _ h => h.1) hk' (fun i => by
      convert admissible_color_class_even hp i using 2
      ext j
      simp only [Finset.mem_filter])
  let B := singleMoment g lam (s + t) / (singleMoment g lam s * singleMoment g lam t)
  have hB : 0 < B := div_pos (evenMoment_pos hMom hg (hs.add ht))
    (mul_pos (evenMoment_pos hMom hg hs) (evenMoment_pos hMom hg ht))
  refine ⟨Real.toNNReal (a * (B / 2)), Real.toNNReal_pos.mpr (by positivity), ?_⟩
  filter_upwards [hAtom, eventually_ge_atTop (s + t),
    (normalizationLimit (lam := lam) hMom hg hs ht).eventually (Ioi_mem_nhds (half_lt_self hB))]
    with N hAtom hN hScale
  let Z := blockMass g lam N (blockMarks N 0 (s + t)) * blockMass g lam N ∅
  let D := blockMass g lam N (blockMarks N 0 s) * blockMass g lam N (blockMarks N s t)
  have hpre : ENNReal.ofReal a * Z ≤ sourcedAtom g lam N s t p := by
    have h := hAtom (markEmbedding hN)
    rw [markEmbedding_range] at h
    rw [sourcedAtom_as_event hN, markEmbedding_range]
    exact h
  have hb : ENNReal.ofReal (B / 2) ≤ Z / D :=
    (ENNReal.ofReal_le_ofReal (show B / 2 < (Z / D).toReal from hScale).le).trans
      ENNReal.ofReal_toReal_le
  calc
    _ = ENNReal.ofReal a * ENNReal.ofReal (B / 2) := ENNReal.ofReal_mul ha.le
    _ ≤ ENNReal.ofReal a * (Z / D) := mul_le_mul_right hb _
    _ = (ENNReal.ofReal a * Z) / D := (mul_div_assoc _ _ _).symm
    _ ≤ _ := by
      rw [atom_eq_sourced hSwitch hN hp]
      exact ENNReal.div_le_div_right hpre _

/-- GPPS Proposition 4.1. Every admissible atom of bounded multiplicity has
positive mass uniformly over all simultaneous block subsequential limits. -/
public theorem gppsPositivityOfTanglings_of (h1 : Phi44.GPPSIsingSwitching.Stmt)
    (h2 : Phi44.GPPSBlockMoments.Stmt) : Phi44.GPPSPositivityOfTanglings.Stmt := by
  intro g hg lam M
  apply uniformLimit M
  intro s t hs ht _ p hp
  exact atom_lower h1 h2 hg hs ht hp

end Phi44.Proofs
