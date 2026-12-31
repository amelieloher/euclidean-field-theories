module

public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! The finite order-four pair product differs from the order-five convolution
only in the negligible low and high coefficient pairs, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜]
  {n r : ℕ} {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- Exact cancellation of the common pairs in the two finite sums. -/
theorem sum_sdiff_sub_sum_sdiff {J R : Type} [DecidableEq J] [AddCommGroup R] (A B : Finset J)
    (f : J → R) :
    (∑ j ∈ A, f j) - ∑ j ∈ B, f j =
      (∑ j ∈ A \ B, f j) - ∑ j ∈ B \ A, f j := by
  have hA := sum_sdiff (s₁ := A ∩ B) (s₂ := A) (f := f) inter_subset_left
  have hB := sum_sdiff (s₁ := A ∩ B) (s₂ := B) (f := f) inter_subset_right
  have heA : A \ (A ∩ B) = A \ B := by ext; simp
  have heB : B \ (A ∩ B) = B \ A := by ext; simp
  rw [heA] at hA
  rw [heB] at hB
  rw [← hA, ← hB]
  abel

/-- Only summands in the symmetric difference enter the finite-sum error. -/
theorem smoothLe_sdiff_error {J : Type} [DecidableEq J] (A B : Finset J)
    (f : J → Config G n → 𝕜) (D : ℝ)
    (hA : ∀ j ∈ A \ B, T.SmoothLe r u o E (f j) D)
    (hB : ∀ j ∈ B \ A, T.SmoothLe r u o E (f j) D) :
    T.SmoothLe r u o E (fun V => (∑ j ∈ A, f j V) - ∑ j ∈ B, f j V)
      (((A \ B).card + (B \ A).card : ℝ) * D) := by
  have h := smoothLe_sub (Tools.smoothLe_sum (A \ B) hA)
    (Tools.smoothLe_sum (B \ A) hB)
  have he : (fun V => (∑ j ∈ A, f j V) - ∑ j ∈ B, f j V) =
      fun V => (∑ j ∈ A \ B, f j V) - ∑ j ∈ B \ A, f j V :=
    funext fun V => sum_sdiff_sub_sum_sdiff A B (f · V)
  rw [he]
  simpa only [sum_const,nsmul_eq_mul,add_mul] using h

private def pairA : Finset (ℕ × ℕ) := (range 4) ×ˢ (range 4)
private def pairB : Finset (ℕ × ℕ) :=
  ((range 6) ×ˢ (range 6)).filter (fun p => p.1 + p.2 < 6)

private theorem pairA_high (p : ℕ × ℕ) (hp : p ∈ pairA \ pairB) :
    p.1 < 4 ∧ p.2 < 4 ∧ 6 ≤ p.1+p.2 := by
  simp only [pairA,pairB,mem_sdiff,mem_product,mem_range,mem_filter] at hp
  omega

private theorem pairB_low (p : ℕ × ℕ) (hp : p ∈ pairB \ pairA) :
    p.1+p.2 < 6 ∧ (p.1 < 2 ∨ p.2 < 2) := by
  simp only [pairA,pairB,mem_sdiff,mem_product,mem_range,mem_filter] at hp
  omega

/-- The excluded high pair has sum at least six; the included pairs
outside the order-four product must have one coefficient of order at most one. -/
theorem pair_truncation_jet_error (F : (ℕ × ℕ) → Config G n → 𝕜) (D : ℝ)
    (hD : 0 ≤ D)
    (high : ∀ p : ℕ × ℕ, p.1 < 4 → p.2 < 4 → 6 ≤ p.1 + p.2 →
      T.SmoothLe r u o E (F p) D)
    (low : ∀ p : ℕ × ℕ, p.1 + p.2 < 6 → (p.1 < 2 ∨ p.2 < 2) →
      T.SmoothLe r u o E (F p) D) :
    T.SmoothLe r u o E (fun V =>
      (∑ p ∈ (range 4) ×ˢ (range 4), F p V) -
        ∑ p ∈ ((range 6) ×ˢ (range 6)).filter (fun p => p.1 + p.2 < 6), F p V)
      (52 * D) := by
  have h := smoothLe_sdiff_error pairA pairB F D
    (fun p hp => let t := pairA_high p hp; high p t.1 t.2.1 t.2.2)
    (fun p hp => let t := pairB_low p hp; low p t.1 t.2)
  obtain ⟨hs,a,ha,hj⟩ := h
  have hc : (pairA \ pairB).card + (pairB \ pairA).card ≤ 52 := by decide
  exact ⟨hs,a,ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD),hj⟩

end SigmaModel.WindowRetained
