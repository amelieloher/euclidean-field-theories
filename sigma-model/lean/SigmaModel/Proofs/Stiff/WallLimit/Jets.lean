module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Tools.Jet.Products

/-!
# ConditionalWallLimit: general jet bounds (P2:L2564)

Common bounds for finitely many functions on a compact set, linearity of the jets of a
difference of products in the jets of the differences, and the absorption of powers by the
exponential.
-/

public section

open Filter SigmaModel.LiftFlatScore

namespace SigmaModel.ConditionalWallLimit

/-- A power is bounded by the exponential of its base. -/
theorem pow_le_factorial_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x^n ≤ n.factorial * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx n
  rwa [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n), mul_comm] at h

/-- Finitely many smooth functions have a common jet bound on a compact set. -/
theorem exists_jet_family {H F ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι] {r : ℕ} {K : Set H}
    (hK : IsCompact K) (f : ι → H → F) (hf : ∀ i, ∀ x ∈ K, ContDiffAt ℝ r (f i) x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, ∀ x ∈ K, JetAt r (f i) x B := by
  have := Fintype.ofFinite ι
  choose B hB h using fun i => JetAt.compact (r := r) hK (hf i)
  have hnn : ∀ i, 0 ≤ B i := fun i => zero_le_one.trans (hB i)
  refine ⟨1 + ∑ i, B i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnn i),
    fun i x hx => (h i x hx).mono ?_⟩
  exact (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The jets of a difference of products are linear in the jets of the differences. -/
theorem exists_jetAt_prod_sub {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (r : ℕ)
    (s : Finset ι) {B : ℝ} (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (f h : ι → H → ℝ) (x : H) (ε : ℝ), (∀ i ∈ s, JetAt r (f i) x B) →
      (∀ i ∈ s, JetAt r (h i) x B) → (∀ i ∈ s, JetAt r (fun y => f i y - h i y) x ε) →
      JetAt r (fun y => ∏ i ∈ s, f i y - ∏ i ∈ s, h i y) x (c * ε) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun f h x ε _ _ _ => ?_⟩
    simpa using JetAt.const r (0 : ℝ) x
  | insert i s hi ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨2^r * ((max 1 (s.card : ℝ))^r * B^s.card) + 2^r * B * c, by positivity,
      fun f h x ε hf hh hfh => ?_⟩
    have hf' : ∀ j ∈ s, JetAt r (f j) x B := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h1 := (hfh i (Finset.mem_insert_self _ _)).mul (Tools.jetAt_finset_prod s hf')
    have h2 := (hh i (Finset.mem_insert_self _ _)).mul
      (ih f h x ε hf' (fun j hj => hh j (Finset.mem_insert_of_mem hj))
        fun j hj => hfh j (Finset.mem_insert_of_mem hj))
    refine ((h1.add h2).congr (Eventually.of_forall fun y => ?_)).mono (le_of_eq ?_)
    · simp only [Finset.prod_insert hi]
      ring
    · rw [Finset.prod_const]
      ring

end SigmaModel.ConditionalWallLimit
