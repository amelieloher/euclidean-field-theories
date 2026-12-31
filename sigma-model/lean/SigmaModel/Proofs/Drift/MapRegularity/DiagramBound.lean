module

public import SigmaModel.Proofs.Drift.MapRegularity.Localization
public import SigmaModel.Proofs.Drift.MapRegularity.ProductJet
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected diagram bounds for `DriftMapRegularity`

L2343–2348. Numbered edge factors allow repeated edges, including repeated covariance
entries. Connectivity bounds the distance between any two slots by a multiple of
the total length. The constant can be chosen before specifying the positions.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

/-- Adjacency of the occurrences used by the kernel factors. -/
def DiagramAdj {V E : Type*} (src dst : E → V) (v w : V) : Prop :=
  ∃ e, (src e = v ∧ dst e = w) ∨ (dst e = v ∧ src e = w)

/-- Reachability of every pair of occurrence slots. -/
def DiagramConnected {V E : Type*} (src dst : E → V) : Prop :=
  ∀ v w, Relation.ReflTransGen (DiagramAdj src dst) v w

private theorem graph_reachable {V E : Type*} {src dst : E → V} {v w : V}
    (h : Relation.ReflTransGen (DiagramAdj src dst) v w) :
    (SimpleGraph.fromRel (DiagramAdj src dst)).Reachable v w := by
  classical
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction h with
  | refl => exact .refl
  | @tail y z _ hz ih =>
    by_cases he : y = z
    · simpa only [← he] using ih
    · exact .tail ih ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨he, Or.inl hz⟩)

private theorem distance_le_of_simple_walk {V E X : Type*} [Fintype E]
    (src dst : E → V) (d : X → X → ℝ) (hn : ∀ x y, 0 ≤ d x y)
    (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (x : V → X) {v w : V}
    (p : (SimpleGraph.fromRel (DiagramAdj src dst)).Walk v w) :
    d (x v) (x w) ≤ (p.length : ℝ) * ∑ e, d (x (src e)) (x (dst e)) := by
  classical
  induction p with
  | nil => simp [h0]
  | @cons v u w hvu q ih =>
    have edge (a b : V) (he : DiagramAdj src dst a b) :
        d (x a) (x b) ≤ ∑ e, d (x (src e)) (x (dst e)) := by
      obtain ⟨e, h | h⟩ := he
      · rw [← h.1, ← h.2]
        exact single_le_sum (fun j _ => hn (x (src j)) (x (dst j))) (mem_univ e)
      · rw [← h.1, ← h.2, hs (x (dst e))]
        exact single_le_sum (fun j _ => hn (x (src j)) (x (dst j))) (mem_univ e)
    have ha := (SimpleGraph.fromRel_adj _ _ _).mp hvu
    have he : d (x v) (x u) ≤ ∑ e, d (x (src e)) (x (dst e)) := by
      rcases ha.2 with hh | hh
      · exact edge _ _ hh
      · rw [hs]
        exact edge _ _ hh
    exact (ht _ _ _).trans ((add_le_add he ih).trans_eq (by simp; ring))

/-- A uniform path-length factor, independent of the number or weights of the shapes. -/
theorem connected_length_card {V E : Type*} [Fintype V] [Fintype E]
    {src dst : E → V} (hc : DiagramConnected src dst) {X : Type*} (d : X → X → ℝ)
    (hn : ∀ x y, 0 ≤ d x y) (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (x : V → X) (v w : V) :
    d (x v) (x w) ≤ (Fintype.card V : ℝ) * ∑ e, d (x (src e)) (x (dst e)) := by
  obtain ⟨p, hp⟩ := (graph_reachable (hc v w)).exists_isPath
  exact (distance_le_of_simple_walk src dst d hn h0 hs ht x p).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length_lt.le)
      (sum_nonneg fun _ _ => hn _ _))

/-- The path-length factor depends on the diagram alone. -/
theorem connected_length_control {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (hc : DiagramConnected src dst) :
    ∃ N : ℕ, 0 < N ∧ ∀ {X : Type*} (d : X → X → ℝ),
      (∀ x y, 0 ≤ d x y) → (∀ x, d x x = 0) → (∀ x y, d x y = d y x) →
      (∀ x y z, d x z ≤ d x y + d y z) → ∀ (x : V → X) v w,
      d (x v) (x w) ≤ N * ∑ e, d (x (src e)) (x (dst e)) := by
  refine ⟨Fintype.card V + 1, by omega, ?_⟩
  intro X d hn h0 hs ht y v w
  exact (connected_length_card hc d hn h0 hs ht y v w).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (sum_nonneg fun _ _ => hn _ _))

/-- A graph product and all its line derivatives obey the same length weight.
The sum of the per-edge variation scales gives the derivative factor. -/
theorem diagram_product_bound {V E : Type*} [Fintype E] (src dst : E → V)
    {X : Type*} (d : X → X → ℝ) (x : V → X)
    (K : E → ℝ → (V → X) → ℝ) (u a : ℝ) (B r : E → ℝ) {n : ℕ}
    (hB : ∀ e, 0 ≤ B e) (hr : ∀ e, 0 ≤ r e)
    (hsmooth : ∀ e, ContDiffAt ℝ n (fun t => K e t x) u)
    (hbound : ∀ e j, j ≤ n →
      |iteratedDeriv j (fun t => K e t x) u| ≤
        B e * Real.exp (-a * d (x (src e)) (x (dst e))) * r e ^ j)
    (j : ℕ) (hj : j ≤ n) :
    |iteratedDeriv j (fun t => ∏ e, K e t x) u| ≤
      ((∏ e, B e) * (∑ e, r e) ^ j) * Real.exp (-a * ∑ e, d (x (src e)) (x (dst e))) := by
  let A (e : E) := B e * Real.exp (-a * d (x (src e)) (x (dst e)))
  refine (iteratedDeriv_product_bound univ (fun e t => K e t x)
    u A r (fun e _ => mul_nonneg (hB e) (Real.exp_pos _).le) (fun e _ => hr e)
    (fun e _ => hsmooth e) (fun e _ => hbound e) j hj).trans_eq ?_
  dsimp only [A]
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, mul_right_comm]

/-- The bound on a connected product summed over its internal slots is uniform in the period.
It includes the diameter of the external slots and arbitrary line derivatives. -/
theorem connected_product_sum_bound {n m : ℕ} {E : Type*} [Fintype E]
    (src dst : E → Fin n ⊕ Fin (m + 1)) (hc : DiagramConnected src dst)
    {N : ℕ} (hN : n + (m + 1) ≤ N)
    {X : Type} [AddCommGroup X] [Fintype X] (P : Periods X)
    (I : Fin (m + 1) → X) (K : E → ℝ → (Fin n ⊕ Fin (m + 1) → X) → ℝ)
    (u a : ℝ) (ha : 0 < a) (B r : E → ℝ) (hB : ∀ e, 0 ≤ B e) (hr : ∀ e, 0 ≤ r e)
    (j : ℕ)
    (hsmooth : ∀ e x, ContDiffAt ℝ j (fun t => K e t x) u)
    (hbound : ∀ e x k, k ≤ j →
      |iteratedDeriv k (fun t => K e t x) u| ≤
        B e * Real.exp (-a * P.dist (x (src e)) (x (dst e))) * r e ^ k) :
    let b := a / (N : ℝ) / 2
    let S := ∑' z : Lattice, Real.exp (-(b / (n + 1)) * euclNorm z)
    Real.exp (b * ⨆ i : Fin (m + 1), ⨆ l : Fin (m + 1), P.dist (I i) (I l)) *
        |iteratedDeriv j (fun t => ∑ z : Fin n → X, ∏ e, K e t (Sum.elim z I)) u| ≤
      ((∏ e, B e) * (∑ e, r e) ^ j) * S ^ n := by
  classical
  obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
  obtain ⟨h0, hn, hsym, ht, _⟩ := hmetric X P
  let len (z : Fin n → X) := ∑ e, P.dist (Sum.elim z I (src e)) (Sum.elim z I (dst e))
  let A := (∏ e, B e) * (∑ e, r e) ^ j
  let D := ⨆ i : Fin (m + 1), ⨆ l : Fin (m + 1), P.dist (I i) (I l)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlocal (z : Fin n → X) (v w : Fin n ⊕ Fin (m + 1)) :
      P.dist (Sum.elim z I v) (Sum.elim z I w) ≤ (N : ℝ) * len z :=
    (connected_length_card hc P.dist hn h0 hsym ht (Sum.elim z I) v w).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show Fintype.card (Fin n ⊕ Fin (m + 1)) ≤ N by simpa using hN))
        (sum_nonneg fun _ _ => hn _ _))
  have hdiam (z : Fin n → X) : D ≤ (N : ℝ) * len z :=
    ciSup_le fun i => ciSup_le fun l => hlocal z (.inr i) (.inr l)
  have hroot (z : Fin n → X) (i : Fin n) :
      P.dist (I 0) (z i) ≤ (N : ℝ) * len z := hlocal z (.inr 0) (.inl i)
  have hnlen (z : Fin n → X) : 0 ≤ (N : ℝ) * len z :=
    mul_nonneg hN'.le (sum_nonneg fun _ _ => hn _ _)
  have hA : 0 ≤ A := mul_nonneg (prod_nonneg fun e _ => hB e)
    (pow_nonneg (sum_nonneg fun e _ => hr e) _)
  let term (z : Fin n → X) := iteratedDeriv j (fun t => ∏ e, K e t (Sum.elim z I)) u
  have hterm (z : Fin n → X) : |term z| ≤ A * Real.exp (-(a / N) * ((N : ℝ) * len z)) := by
    rw [← mul_assoc, neg_mul, div_mul_cancel₀ _ hN'.ne']
    exact diagram_product_bound src dst P.dist (Sum.elim z I) K u a B r hB hr
      (fun e => hsmooth e _) (fun e k hk => hbound e _ k hk) j le_rfl
  have hsum := sum_exp_length P (div_pos ha hN') hA (I 0)
    (fun z => (N : ℝ) * len z) term hnlen hroot hdiam hterm
  have hcd (z : Fin n → X) : ContDiffAt ℝ j (fun t => ∏ e, K e t (Sum.elim z I)) u :=
    contDiffAt_prod fun e _ => hsmooth e _
  dsimp only
  rw [iteratedDeriv_fun_sum fun z _ => hcd z]
  have hrates : -(a / (N : ℝ) / 2 / (n + 1)) =
      -(a / (N : ℝ) / (2 * (n + 1))) := by rw [div_div (a / (N : ℝ))]
  rw [hrates]
  exact hsum

end SigmaModel.DriftMapRegularity


