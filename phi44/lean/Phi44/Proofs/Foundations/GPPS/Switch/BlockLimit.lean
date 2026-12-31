module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences

/-! # Complete-block connectivity atoms

The finite laws in GPPS Definition 3.33 are pushforwards of the two independent
block currents. The common subsequence in Corollary 3.40 can be extracted in
the compact product of their atom coordinates.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

private def mark {s t N : ℕ} (h : s + t ≤ N) (i : Fin s ⊕ Fin t) : Fin N :=
  ⟨markIndex i, by cases i <;> simp only [markIndex, Sum.elim_inl, Sum.elim_inr] <;> omega⟩

private theorem mark_injective {s t N : ℕ} (h : s + t ≤ N) :
    Function.Injective (mark h) := by
  intro i j hij
  have he := congrArg Fin.val hij
  change markIndex i = markIndex j at he
  cases i <;> cases j <;> simp only [markIndex, Sum.elim_inl, Sum.elim_inr] at he
  · exact congrArg Sum.inl (Fin.ext he)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private noncomputable def atom {s t N : ℕ} (h : s + t ≤ N) (q : Current (Fin N)) :
    LocalTangling s t := by
  classical
  exact fun i j => decide (IsingConnected Finset.univ q (mark h i) (mark h j))

private theorem atom_test {s t N : ℕ} (h : s + t ≤ N) (q : Current (Fin N))
    (p : LocalTangling s t) :
    (∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
      (p i j = true ↔ IsingConnected Finset.univ q u v)) ↔ p = atom h q := by
  classical
  constructor
  · intro hp
    funext i j
    rw [Bool.eq_iff_iff]
    simpa [atom] using hp i j (mark h i) (mark h j) rfl rfl
  · rintro rfl i j u v hu hv
    have hu' : u = mark h i := Fin.ext hu
    have hv' : v = mark h j := Fin.ext hv
    subst u
    subst v
    simp [atom]

private theorem ising_pairing_of_weights (hsw : GPPSIsingSwitching.Stmt)
    {V : Type} (U S T : Finset V) (hS : S ⊆ U) (hT : T ⊆ U)
    (K : Edge V → ℝ≥0) (n m : Current V)
    (hn : isingWeight U S K n ≠ 0) (hm : isingWeight U T K m ≠ 0) :
    IsingPairing U T (n + m) := by
  classical
  let F : Current V → ℝ≥0∞ := fun q => if IsingPairing U T q then 0 else 1
  have he := hsw V U U S T (Finset.Subset.refl U) hS hT K F
    ⟨1, fun q => by unfold F; split <;> simp⟩
  have hz : (∑' (a : Current V) (b : Current V),
      isingWeight U S K a * isingWeight U T K b * F (a + b)) = 0 := by
    rw [he]
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    apply ENNReal.tsum_eq_zero.mpr
    intro b
    by_cases hab : IsingPairing U T (a + b) <;> simp [F, hab]
  have hle : isingWeight U S K n * isingWeight U T K m * F (n + m) ≤ 0 := by
    rw [← hz]
    calc
      _ ≤ ∑' b, isingWeight U S K n * isingWeight U T K b * F (n + b) :=
        ENNReal.le_tsum m
      _ ≤ _ := ENNReal.le_tsum (f := fun a => ∑' b,
        isingWeight U S K a * isingWeight U T K b * F (a + b)) n
  by_contra ht
  simp [F, ht, hn, hm] at hle

private theorem connected_symm {V : Type} {U : Finset V} {q : Current V} {u v : V}
    (h : IsingConnected U q u v) : IsingConnected U q v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨hx, hy, hxy, hq⟩ := hstep
    exact (Relation.ReflTransGen.single ⟨hy, hx, hxy.symm, by
      rwa [Sym2.eq_swap]⟩).trans ih

private theorem pairing_all {V : Type} (U T : Finset V) (q : Current V)
    (h : IsingPairing U T q) (u : V) :
    by classical exact Even (T.filter (IsingConnected U q u)).card := by
  classical
  by_cases he : (T.filter (IsingConnected U q u)).Nonempty
  · obtain ⟨v, hv⟩ := he
    obtain ⟨hT, huv⟩ := Finset.mem_filter.mp hv
    have ht := h v hT
    convert ht using 2
    ext w
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => ⟨(connected_symm huv).trans, huv.trans⟩)
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem first_marks {s t N : ℕ} (h : s + t ≤ N) (u : Fin N) :
    u ∈ blockMarks N 0 s ↔ ∃ j : Fin s, mark h (.inl j) = u := by
  simp only [blockMarks, Finset.mem_filter, Finset.mem_univ, true_and, zero_le,
    zero_add]
  exact ⟨fun hu => ⟨⟨u.val, hu⟩, Fin.ext rfl⟩,
    fun ⟨j, hj⟩ => hj ▸ j.isLt⟩

private theorem last_marks {s t N : ℕ} (h : s + t ≤ N) (u : Fin N) :
    u ∈ blockMarks N s t ↔ ∃ j : Fin t, mark h (.inr j) = u := by
  simp only [blockMarks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hu
    exact ⟨⟨u.val - s, by omega⟩, Fin.ext (by
      change s + (u.val - s) = u.val
      omega)⟩
  · rintro ⟨j, rfl⟩
    change s ≤ s + j.val ∧ s + j.val < s + t
    omega

private theorem card_marks {ι V : Type} [Fintype ι] (f : ι → V)
    (hf : Function.Injective f) (S : Finset V) (hS : ∀ u, u ∈ S ↔ ∃ j, f j = u)
    (P : V → Prop) : by
      classical
      exact (Finset.univ.filter (fun j => P (f j))).card = (S.filter P).card := by
  classical
  apply Finset.card_bij (fun j _ => f j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(hS _).mpr ⟨j, rfl⟩, (Finset.mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ hij => hf hij
  · intro u hu
    obtain ⟨j, rfl⟩ := (hS _).mp (Finset.mem_filter.mp hu).1
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩

private theorem atom_admissible (hsw : GPPSIsingSwitching.Stmt)
    {s t N : ℕ} (h : s + t ≤ N) (g lam : ℝ) (n m : Current (Fin N))
    (hn : isingWeight Finset.univ (blockMarks N 0 s) (blockCoupling g lam N) n ≠ 0)
    (hm : isingWeight Finset.univ (blockMarks N s t) (blockCoupling g lam N) m ≠ 0) :
    IsAdmissible (atom h (n + m)) := by
  classical
  have h1 := ising_pairing_of_weights hsw Finset.univ _ _ (Finset.subset_univ _)
    (Finset.subset_univ _) _ m n hm hn
  have h2 := ising_pairing_of_weights hsw Finset.univ _ _ (Finset.subset_univ _)
    (Finset.subset_univ _) _ n m hn hm
  rw [add_comm m n] at h1
  unfold IsAdmissible
  simp only [atom, decide_eq_true_eq]
  refine ⟨⟨fun _ => Relation.ReflTransGen.refl, connected_symm,
    Relation.ReflTransGen.trans⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [card_marks (fun j => mark h (.inl j))
      ((mark_injective h).comp Sum.inl_injective) _ (first_marks h)]
    exact pairing_all _ _ _ h1 _
  · rw [card_marks (fun j => mark h (.inr j))
      ((mark_injective h).comp Sum.inr_injective) _ (last_marks h)]
    exact pairing_all _ _ _ h2 _

private theorem block_atoms (hsw : GPPSIsingSwitching.Stmt)
    {s t N : ℕ} (h : s + t ≤ N) (g lam : ℝ)
    (h₁ : 0 < blockMass g lam N (blockMarks N 0 s))
    (h₁' : blockMass g lam N (blockMarks N 0 s) < ⊤)
    (h₂ : 0 < blockMass g lam N (blockMarks N s t))
    (h₂' : blockMass g lam N (blockMarks N s t) < ⊤) :
    (∑ p : LocalTangling s t, blockTanglingMass g lam N s t p) = 1 ∧
      ∀ p : LocalTangling s t, ¬ IsAdmissible p → blockTanglingMass g lam N s t p = 0 := by
  classical
  let w₁ := isingWeight Finset.univ (blockMarks N 0 s) (blockCoupling g lam N)
  let w₂ := isingWeight Finset.univ (blockMarks N s t) (blockCoupling g lam N)
  let D := blockMass g lam N (blockMarks N 0 s) * blockMass g lam N (blockMarks N s t)
  let a (p : LocalTangling s t) (n m : Current (Fin N)) :=
    if p = atom h (n + m) then w₁ n * w₂ m else 0
  have ha (p : LocalTangling s t) : blockTanglingMass g lam N s t p =
      (∑' (n : Current (Fin N)) (m : Current (Fin N)), a p n m) / D := by
    unfold blockTanglingMass
    simp only [atom_test h, D, a, w₁, w₂]
  simp only [ha]
  constructor
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have hs : (∑ p : LocalTangling s t, ∑' n, ∑' m, a p n m) =
        ∑' p : LocalTangling s t, ∑' n, ∑' m, a p n m := by
      symm
      rw [tsum_fintype]
    rw [hs]
    rw [ENNReal.tsum_comm (f := fun p n => ∑' m, a p n m)]
    have he (n : Current (Fin N)) : (∑' p, ∑' m, a p n m) = w₁ n * ∑' m, w₂ m := by
      rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro m
      rw [tsum_fintype]
      simp [a]
    simp only [he, ENNReal.tsum_mul_right]
    change D * D⁻¹ = 1
    exact ENNReal.mul_inv_cancel (mul_ne_zero h₁.ne' h₂.ne') (ENNReal.mul_lt_top h₁' h₂').ne
  · intro p hp
    have hz (n m : Current (Fin N)) : a p n m = 0 := by
      by_cases hn : w₁ n = 0
      · simp [a, hn]
      by_cases hm : w₂ m = 0
      · simp [a, hm]
      have hne : p ≠ atom h (n + m) := fun he => hp (he ▸ atom_admissible hsw h g lam n m hn hm)
      simp [a, hne]
    simp [hz]

/-- GPPS Lemma 3.35 and Corollary 3.40. A common subsequence of all finite
probability vectors preserves both total mass and admissible support. -/
public theorem exists_tangling_limit_of (hsw : GPPSIsingSwitching.Stmt) (g lam : ℝ)
    (hpos : ∀ s t : ℕ, Even s → Even t → ∀ᶠ N in atTop,
      s + t ≤ N ∧ 0 < blockExchange g lam N ∧
      0 < blockMass g lam N (blockMarks N 0 s) ∧
      blockMass g lam N (blockMarks N 0 s) < ⊤ ∧
      0 < blockMass g lam N (blockMarks N s t) ∧
      blockMass g lam N (blockMarks N s t) < ⊤) :
    ∃ ρ : TanglingFamily, IsTanglingLimit g lam ρ := by
  let u (N : ℕ) : TanglingFamily := fun s t p => blockTanglingMass g lam N s t p
  obtain ⟨ρ, seq, hseq, hu⟩ := CompactSpace.tendsto_subseq u
  refine ⟨ρ, seq, hseq, fun s t hs ht => ?_⟩
  have hN := hseq.tendsto_atTop.eventually (hpos s t hs ht)
  have he := hN.mono fun k h =>
    block_atoms hsw h.1 g lam h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have hp (p : LocalTangling s t) :
      Tendsto (fun k => blockTanglingMass g lam (seq k) s t p) atTop (𝓝 (ρ s t p)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu s) t) p
  refine ⟨?_, ?_, hN, hp⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun p _ => hp p)
      (tendsto_const_nhds.congr' (he.mono fun _ h => h.1.symm))
  · intro p hp₀
    by_contra hbad
    exact hp₀ (tendsto_nhds_unique (hp p)
      (tendsto_const_nhds.congr' (he.mono fun _ h => (h.2 p hbad).symm)))

end Phi44.Proofs.GPPS.Switch
