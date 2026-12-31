module

public import SigmaModel.Defs.Obs.Class

/-! Finite sums at fixed anchor and load (L1648–L1652). -/

public section

namespace SigmaModel.ExpSmoothTerms

open Classical

abbrev InputKey (G : Type) := G × (Finset G × Finset (EdgeOf G))

abbrev AnchorBound {G : Type} [AddCommGroup G] (T : Periods G) (M : ℕ)
    (N : G → Finset G → Finset (EdgeOf G) → ℝ) (δ : ℝ) : Prop :=
  ∀ x (S : Finset (Finset G × Finset (EdgeOf G))),
    ∑ k ∈ S, Real.exp (32 * T.load M k.1) * N x k.1 k.2 ≤ δ

/-- A finite set of fine keys at a single anchor and load pays the anchor budget. -/
theorem anchor_layer {G : Type} [AddCommGroup G] (T : Periods G) (M : ℕ)
    (N : G → Finset G → Finset (EdgeOf G) → ℝ) {δ : ℝ}
    (hb : AnchorBound T M N δ) (S : Finset (InputKey G)) (x : G) (h : ℕ)
    (hx : ∀ k ∈ S, k.1 = x) (hh : ∀ k ∈ S, T.load M k.2.1 = h) :
    ∑ k ∈ S, N k.1 k.2.1 k.2.2 ≤ Real.exp (-32 * h) * δ := by
  have hi : Set.InjOn Prod.snd (S : Set (InputKey G)) := by
    intro a ha b hbb he
    exact Prod.ext ((hx _ ha).trans (hx _ hbb).symm) he
  have hsum := hb x (S.image Prod.snd)
  rw [Finset.sum_image hi] at hsum
  have he : (∑ k ∈ S, Real.exp (32 * T.load M k.2.1) * N x k.2.1 k.2.2) =
      Real.exp (32 * h) * ∑ k ∈ S, N k.1 k.2.1 k.2.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hh k hk, hx k hk]
  rw [he] at hsum
  calc
    _ = Real.exp (-32 * h) *
        (Real.exp (32 * h) * ∑ k ∈ S, N k.1 k.2.1 k.2.2) := by
      rw [← mul_assoc, ← Real.exp_add, show -32 * (h : ℝ) + 32 * h = 0 by ring,
        Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

/-- Summing the anchor budgets on a finite set with a common load. -/
theorem layer_sum {G : Type} [AddCommGroup G] (T : Periods G) (M : ℕ)
    (N : G → Finset G → Finset (EdgeOf G) → ℝ) {δ : ℝ}
    (hb : AnchorBound T M N δ) (S : Finset (InputKey G)) (A : Finset G) (h : ℕ)
    (hx : ∀ k ∈ S, k.1 ∈ A) (hh : ∀ k ∈ S, T.load M k.2.1 = h) :
    ∑ k ∈ S, N k.1 k.2.1 k.2.2 ≤ A.card * (Real.exp (-32 * h) * δ) := by
  rw [← Finset.sum_fiberwise_of_maps_to hx (fun k => N k.1 k.2.1 k.2.2)]
  refine (Finset.sum_le_sum fun x _ => anchor_layer T M N hb _ x h
    (fun k hk => (Finset.mem_filter.mp hk).2)
    (fun k hk => hh k (Finset.mem_filter.mp hk).1)).trans_eq ?_
  simp

end SigmaModel.ExpSmoothTerms
