module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Gaussian degree rule for Proposition 7.13

Paper lines 1465 and 1513. A Gaussian term in Leonov–Shiryaev can
only have parts of size at most two. The pairs that join distinct
groups give a connected graph on the groups.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace Phi44.Proofs

private theorem ordFive_connected_pair_count {n l : ℕ} (β : Fin n → Fin l)
    (hl : 1 ≤ l) (π : Finpartition (univ : Finset (Fin n))) (hconn : ConnectsGroups β π)
    (hparts : ∀ P ∈ π.parts, P.card ≤ 2) : 2 * (l - 1) ≤ n := by
  classical
  let pairs := π.parts.filter fun P => P.card = 2
  have hp (P : pairs) : ∃ i j : Fin n, i ≠ j ∧ P.val = {i, j} :=
    card_eq_two.mp (mem_filter.mp P.property).2
  choose i j hij hp using hp
  let edge (P : pairs) : Sym2 (Fin l) := s(β (i P), β (j P))
  let edges := (univ : Finset pairs).image edge
  let G := SimpleGraph.fromEdgeSet (edges : Set (Sym2 (Fin l)))
  have hreach (u : Fin l) : ∀ v, G.Reachable u v := by
    let R := univ.filter (G.Reachable u)
    have hu : u ∈ R := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
    have hc : R = ∅ ∨ R = univ := hconn R fun P hP => by
      by_cases hall : ∀ a ∈ P, β a ∈ R
      · exact Or.inl hall
      · right
        push Not at hall
        obtain ⟨a, ha, hna⟩ := hall
        intro b hb hyes
        have hab : a ≠ b := fun he => hna (he ▸ hyes)
        have hcard : P.card = 2 := by
          have hsub : {a, b} ⊆ P := by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro ha hb
          have hle := card_le_card hsub
          have htwo : ({a, b} : Finset (Fin n)).card = 2 := card_eq_two.mpr ⟨a, b, hab, rfl⟩
          rw [htwo] at hle
          exact le_antisymm (hparts P hP) hle
        let q : pairs := ⟨P, mem_filter.mpr ⟨hP, hcard⟩⟩
        have hab' : β b ≠ β a := fun e => hna (e ▸ hyes)
        have hh : G.Adj (β b) (β a) := by
          apply (SimpleGraph.fromEdgeSet_adj _).mpr
          refine ⟨mem_image.mpr ⟨q, mem_univ _, ?_⟩, hab'⟩
          change s(β (i q), β (j q)) = s(β b, β a)
          have ha' : a = i q ∨ a = j q := by
            simpa only [mem_insert, mem_singleton] using (hp q ▸ ha : a ∈ ({i q, j q} : Finset (Fin n)))
          have hb' : b = i q ∨ b = j q := by
            simpa only [mem_insert, mem_singleton] using (hp q ▸ hb : b ∈ ({i q, j q} : Finset (Fin n)))
          rcases ha' with hai | haj <;> rcases hb' with hbi | hbj
          · exact (hab (hai.trans hbi.symm)).elim
          · rw [hai, hbj, Sym2.eq_swap]
          · rw [haj, hbi]
          · exact (hab (haj.trans hbj.symm)).elim
        exact hna (mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hyes).2.trans hh.reachable⟩)
    have hR : R = univ := hc.resolve_left (ne_empty_of_mem hu)
    intro v
    exact (mem_filter.mp (hR ▸ (mem_univ v : v ∈ univ) : v ∈ R)).2
  have hG : G.Connected := G.connected_iff_exists_forall_reachable.mpr
    ⟨⟨0, by omega⟩, hreach _⟩
  have he : Nat.card G.edgeSet ≤ edges.card := by
    have hsub : G.edgeSet ⊆ (edges : Set (Sym2 (Fin l))) := by
      rw [show G.edgeSet = (edges : Set (Sym2 (Fin l))) \ Sym2.diagSet from SimpleGraph.edgeSet_fromEdgeSet _]
      exact Set.sdiff_subset
    exact (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)).trans_eq (by simp)
  have he' : edges.card ≤ pairs.card := Finset.card_image_le.trans_eq (by simp)
  have hmin := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin] at hmin
  have hsum : 2 * pairs.card ≤ n := by
    calc
      _ = ∑ P ∈ pairs, P.card := by
        rw [Nat.mul_comm]
        exact (Finset.sum_const_nat fun P (hP : P ∈ pairs) => (mem_filter.mp hP).2).symm
      _ ≤ ∑ P ∈ π.parts, P.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ = n := by rw [π.sum_card_parts]; simp
  omega

/-- The nonzero Gaussian contributions to a cumulant of products have
at least twice the number of groups minus two coordinate slots. -/
public theorem ordFive_gaussian_products_zero (hgauss : GaussianCumulants.Stmt)
    (hLS : LeonovShiryaev.Stmt) {X : Type} [Fintype X] [DecidableEq X]
    (m : X → ℝ) (S : Matrix X X ℝ) (hS : S.PosSemidef)
    {n l : ℕ} (a : Fin n → X) (β : Fin n → Fin l) (hl : 1 ≤ l) (hn : n < 2 * (l - 1))
    (hmom : ∀ i, ∀ p : ℝ≥0,
      MemLp (fun φ : X → ℝ => φ (a i)) p ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)) :
    jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
      (fun j (φ : X → ℝ) => ∏ i ∈ univ.filter (fun i => β i = j), φ (a i)) = 0 := by
  classical
  let μ := (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  rw [hLS (X → ℝ) μ n l (fun i φ => φ (a i)) β hl hmom]
  refine sum_eq_zero fun π hπ => ?_
  have hconn := (mem_filter.mp hπ).2
  obtain ⟨P, hP, hlarge⟩ : ∃ P ∈ π.parts, 3 ≤ P.card := by
    by_contra! h
    exact (not_le_of_gt hn) (ordFive_connected_pair_count β hl π hconn (fun Q hQ => by
      have := h Q hQ
      omega))
  apply prod_eq_zero hP
  let e : Fin P.card ≃ P := (P.equivFinOfCardEq rfl).symm
  have he : Nonempty P := ⟨e ⟨0, by omega⟩⟩
  have hm : HasJointMoments μ (fun i : P => fun φ : X → ℝ => φ (a i)) := by
    have hh := (hgauss X m S hS).1 P.card (fun i => a (e i))
    intro Q
    have hQ := hh (Q.map e.symm.toEmbedding)
    simpa only [μ, prod_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hQ
  rw [← jointCumulantReindex (X → ℝ) P (Fin P.card) μ (fun i φ => φ (a i)) e he hm]
  exact (hgauss X m S hS).2.2.2 P.card (fun i => a (e i)) hlarge

end Phi44.Proofs
