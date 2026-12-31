module

public import Phi44.Proofs.Foundations.GPPS.Support.CurrentPath
import Phi44.Proofs.Foundations.GPPS.Support.Edge
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Logic.Equiv.Finset

/-! # Identifying two vertices on opposite sides of a current cut

The complementary side is moved by the transposition of the two vertices.
The occupied edges of the two sides remain disjoint, and the vertex whose
label is vacated has zero degree. This is the map in GPPS Lemma 4.7.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def gluedCurrent {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (x y : V) (n : Current V) : Current V :=
  cutCurrent A n +
    extendCurrent (Equiv.swap x y).toEmbedding (cutCurrent Aᶜ n)

noncomputable def gluedPair {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (x y : V) (q : CurrentPair V) : CurrentPair V :=
  (gluedCurrent A x y q.1, gluedCurrent A x y q.2)

private theorem cutCurrent_eval {V : Type} (A : Finset V) (n : Current V) (e : Edge V) :
    (by classical exact cutCurrent A n e = if ∀ z ∈ e, z ∈ A then n e else 0) := by
  classical
  rw [cutCurrent, Finsupp.filter_apply]

theorem cutCurrent_edge {V : Type} (A : Finset V) (n : Current V) (x y : V) :
    (by classical exact cutCurrent A n s(x, y) = if x ∈ A ∧ y ∈ A then n s(x, y) else 0) := by
  classical
  rw [cutCurrent_eval]
  have hh : (∀ z ∈ (s(x, y) : Edge V), z ∈ A) ↔ x ∈ A ∧ y ∈ A := by
    exact ⟨fun h => ⟨h x (Sym2.mem_mk_left _ _), h y (Sym2.mem_mk_right _ _)⟩,
      fun h z hz => (Sym2.mem_iff.mp hz).elim (fun he => he ▸ h.1) (fun he => he ▸ h.2)⟩
  simp only [hh]

theorem extendCurrent_perm_edge {V : Type} (p : Equiv.Perm V) (n : Current V) (u v : V) :
    extendCurrent p.toEmbedding n s(u, v) = n s(p.symm u, p.symm v) := by
  simpa only [Sym2.map_mk, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
    extendCurrent_apply p.toEmbedding n s(p.symm u, p.symm v)

theorem gluedCurrent_edge {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (x y : V) (n : Current V) (u v : V) :
    gluedCurrent A x y n s(u, v) = cutCurrent A n s(u, v) +
      cutCurrent Aᶜ n s(Equiv.swap x y u, Equiv.swap x y v) := by
  simp only [gluedCurrent, Finsupp.add_apply, extendCurrent_perm_edge, Equiv.symm_swap]

theorem gluedCurrent_add {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (x y : V) (n m : Current V) :
    gluedCurrent A x y (n + m) = gluedCurrent A x y n + gluedCurrent A x y m := by
  have hc (B : Finset V) : cutCurrent B (n + m) = cutCurrent B n + cutCurrent B m := by
    ext b
    classical
    simp only [cutCurrent_eval, Finsupp.add_apply]
    split <;> simp
  simp only [gluedCurrent, hc, extendCurrent_add]
  ac_rfl

theorem gluedPair_add {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (x y : V) (q : CurrentPair V) :
    (gluedPair A x y q).1 + (gluedPair A x y q).2 = gluedCurrent A x y (q.1 + q.2) :=
  (gluedCurrent_add A x y q.1 q.2).symm

theorem gluedCurrent_vacated {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) {x y : V} (hx : x ∈ A) (hy : y ∉ A) (n : Current V) (v : V) :
    gluedCurrent A x y n s(y, v) = 0 := by
  rw [gluedCurrent_edge, Equiv.swap_apply_right, cutCurrent_edge, cutCurrent_edge]
  simp only [hy, false_and, ite_false, Finset.mem_compl, hx, not_true_eq_false, zero_add]

theorem gluedCurrent_away {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (n : Current V) {x y u v : V}
    (hu : u ≠ x) (hu' : u ≠ y) (hv : v ≠ x) (hv' : v ≠ y)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) :
    gluedCurrent A x y n s(u, v) = n s(u, v) := by
  rw [gluedCurrent_edge, Equiv.swap_apply_of_ne_of_ne hu hu', Equiv.swap_apply_of_ne_of_ne hv hv']
  exact congrArg (fun m : Current V => m s(u, v)) (cutCurrent_parts A n hcut)

theorem gluedCurrent_at_join {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (n : Current V) {x y v : V} (hx : x ∈ A) (hy : y ∉ A)
    (hv : v ≠ x) (hv' : v ≠ y) (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) :
    gluedCurrent A x y n s(x, v) = n s(x, v) + n s(y, v) := by
  rw [gluedCurrent_edge, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv hv',
    cutCurrent_edge, cutCurrent_edge]
  by_cases h : v ∈ A
  · have hh : n s(y, v) = 0 := Sym2.eq_swap ▸ hcut v h y hy
    simp [hx, hy, h, hh]
  · simp [hx, hy, h, hcut x hx v h]

theorem weight_pos_diag_zero {V : Type} [Fintype V] (K : Edge V → ℝ≥0)
    (S : Finset V) {n : Current V} (hn : isingWeight Finset.univ S K n ≠ 0) (v : V) :
    n s(v, v) = 0 := by
  classical
  by_contra hv
  have h : bondWeight K n = 0 := by
    unfold bondWeight Finsupp.prod
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hv) (by simp)
  exact hn (by simp [isingWeight, h])

private theorem isingWeight_union {V : Type} [Fintype V] [DecidableEq V]
    (S T : Finset V) (hST : Disjoint S T) (K : Edge V → ℝ≥0) (n m : Current V)
    (hdisj : Disjoint n.support m.support) :
    isingWeight Finset.univ S K n * isingWeight Finset.univ T K m ≤
      isingWeight Finset.univ (S ∪ T) K (n + m) := by
  classical
  simp only [isingWeight, Finset.mem_univ, implies_true, ite_true]
  by_cases hn : IsingSources S n
  · by_cases hm : IsingSources T m
    · have hnm : IsingSources (S ∪ T) (n + m) := by
        intro v
        rw [degree_add, Nat.odd_add, ← Nat.not_odd_iff_even, hn v, hm v, Finset.mem_union]
        have hnot : ¬ (v ∈ S ∧ v ∈ T) := fun hh => Finset.disjoint_left.mp hST hh.1 hh.2
        tauto
      simp only [hn, hm, hnm, ite_true]
      unfold bondWeight
      rw [Finsupp.prod_add_index_of_disjoint hdisj]
    · simp [hm]
  · simp [hn]

theorem gluedCurrent_weight_le {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (K : Edge V → ℝ≥0) (n : Current V) {x y : V}
    (hy : y ∉ A) (hxS : x ∉ S) (hyS : y ∉ S)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0)
    (hK : ∀ b, K (b.map (Equiv.swap x y)) = K b) :
    isingWeight Finset.univ S K n ≤ isingWeight Finset.univ S K (gluedCurrent A x y n) := by
  by_cases hz : isingWeight Finset.univ S K n = 0
  · simp [hz]
  let p := (Equiv.swap x y).toEmbedding
  let m := extendCurrent p (cutCurrent Aᶜ n)
  have hD : Disjoint (cutCurrent A n).support m.support := by
    apply Finset.disjoint_left.mpr
    intro b hb hm
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective b
    have hu : u ∈ A ∧ v ∈ A := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hb (by
        change cutCurrent A n s(u, v) = 0
        rw [cutCurrent_edge, ite_eq_right h])
    have hv : Equiv.swap x y u ∉ A ∧ Equiv.swap x y v ∉ A := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hm (by
        change extendCurrent p (cutCurrent Aᶜ n) s(u, v) = 0
        dsimp only [p]
        rw [extendCurrent_perm_edge, Equiv.symm_swap, cutCurrent_edge, ite_eq_right]
        simpa only [Finset.mem_compl] using h)
    have hxy (z : V) (hz : z ∈ A) (hz' : Equiv.swap x y z ∉ A) : z = x := by
      by_contra h
      have hyz : z ≠ y := fun he => hy (he ▸ hz)
      exact hz' ((Equiv.swap_apply_of_ne_of_ne h hyz).symm ▸ hz)
    have hu' := hxy u hu.1 hv.1
    have hv' := hxy v hu.2 hv.2
    exact (Finsupp.mem_support_iff.mp hb) (by
      change cutCurrent A n s(u, v) = 0
      rw [cutCurrent_edge, ite_eq_left hu, hu', hv']
      exact weight_pos_diag_zero K S hz _)
  have hS : (S ∩ Aᶜ).map p = S ∩ Aᶜ := by
    ext z
    constructor
    · intro hz'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz'
      have h := Finset.mem_inter.mp hw
      have he : p w = w := Equiv.swap_apply_of_ne_of_ne
        (fun h' => hxS (h' ▸ h.1)) (fun h' => hyS (h' ▸ h.1))
      rwa [he]
    · intro hz'
      have h := Finset.mem_inter.mp hz'
      have he : p z = z := Equiv.swap_apply_of_ne_of_ne
        (fun h' => hxS (h' ▸ h.1)) (fun h' => hyS (h' ▸ h.1))
      exact Finset.mem_map.mpr ⟨z, hz', he⟩
  have hm : isingWeight Finset.univ (S ∩ Aᶜ) K m =
      isingWeight Finset.univ (S ∩ Aᶜ) K (cutCurrent Aᶜ n) := by
    have hh := extendCurrent_weight p (S ∩ Aᶜ) K (cutCurrent Aᶜ n)
    rw [hS] at hh
    simpa only [p, Equiv.coe_toEmbedding, hK] using hh
  have hUnion : S ∩ A ∪ S ∩ Aᶜ = S := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hDisj : Disjoint (S ∩ A) (S ∩ Aᶜ) :=
    Finset.disjoint_left.mpr fun _ hz h'z =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h'z).2) (Finset.mem_inter.mp hz).2
  calc
    _ = isingWeight Finset.univ (S ∩ A) K (cutCurrent A n) *
        isingWeight Finset.univ (S ∩ Aᶜ) K m := by rw [hm, ← isingWeight_cut A S K n hcut]
    _ ≤ _ := by
      have hh := isingWeight_union _ _ hDisj K (cutCurrent A n) m hD
      rwa [hUnion] at hh

theorem gluedPair_weight_le {N : ℕ} (g lam : ℝ) (A S : Finset (Fin N))
    (q : CurrentPair (Fin N)) {x y : Fin N}
    (hy : y ∉ A) (hxS : x ∉ S) (hyS : y ∉ S)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, q.1 s(a, b) = 0 ∧ q.2 s(a, b) = 0) :
    pairWeight S ∅ (blockCoupling g lam N) q ≤
      pairWeight S ∅ (blockCoupling g lam N) (gluedPair A x y q) := by
  have hK (b : Edge (Fin N)) : blockCoupling g lam N (b.map (Equiv.swap x y)) =
      blockCoupling g lam N b := by
    simp only [blockCoupling, Sym2.isDiag_map (Equiv.swap x y).injective]
  exact mul_le_mul' (gluedCurrent_weight_le A S _ q.1 hy hxS hyS
    (fun a ha b hb => (hcut a ha b hb).1) hK)
    (gluedCurrent_weight_le A ∅ _ q.2 hy (by simp) (by simp)
      (fun a ha b hb => (hcut a ha b hb).2) hK)

end Phi44.Proofs.GPPSSupport
