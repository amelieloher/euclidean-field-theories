module

public import SigmaModel.Proofs.Pred.Poincare.Rectangle

/-! Summing rectangular Poincaré estimates over a partition, P2:L2398. -/

public section

namespace SigmaModel.Pred.Poincare

private theorem sum_partition {X Y : Type} {a b : Y → ℕ}
    (e : (Σ Y, Fin (a Y) × Fin (b Y)) ≃ X) (F : X → ℝ) (hF : Summable F) :
    Summable (fun Y => ∑ p : Fin (a Y) × Fin (b Y), F (e ⟨Y,p⟩)) ∧
    (∑' x, F x) = ∑' Y, ∑ p : Fin (a Y) × Fin (b Y), F (e ⟨Y,p⟩) := by
  have hs := hF.comp_injective e.injective
  refine ⟨?_, ?_⟩
  · simpa only [tsum_fintype, Function.comp_def] using hs.sigma
  · exact (e.tsum_eq F).symm.trans
      (by simpa only [tsum_fintype, Function.comp_def] using hs.tsum_sigma)

private theorem mean_support {X Y : Type} {a b : Y → ℕ}
    (e : (Σ Y, Fin (a Y) × Fin (b Y)) ≃ X) (f : X → ℝ)
    (hf : (Function.support f).Finite) (w : ∀ Y, Fin (a Y) × Fin (b Y) → ℝ) :
    (Function.support fun Y => ∑ p, w Y p * f (e ⟨Y,p⟩)).Finite := by
  refine (hf.image (fun x => (e.symm x).1)).subset ?_
  intro Y hY
  by_contra hn
  apply hY
  apply Finset.sum_eq_zero
  intro p _
  have hx : f (e ⟨Y,p⟩) = 0 := by
    by_contra h
    exact hn ⟨_, h, by simp⟩
  simp [hx]

/-- Rectangles forming a partition, with the two forward translations represented
by integer offset increments. The statement applies to a finite or countable partition. -/
theorem partition_poincare {X Y : Type} {a b : Y → ℕ}
    (point : Y → ℕ → ℕ → X) (e : (Σ Y, Fin (a Y) × Fin (b Y)) ≃ X)
    (he : ∀ Y p, e ⟨Y,p⟩ = point Y p.1.val p.2.val)
    (shift : X → Fin 2 → X) (hi : ∀ μ, Function.Injective (fun x => shift x μ))
    (hs₀ : ∀ Y i j, point Y (i+1) j = shift (point Y i j) 0)
    (hs₁ : ∀ Y i j, point Y i (j+1) = shift (point Y i j) 1)
    {N : ℕ} (ha : ∀ Y, a Y ≤ N) (hb : ∀ Y, b Y ≤ N)
    {W : ℝ} (hW : 0 ≤ W) (w : ∀ Y, Fin (a Y) × Fin (b Y) → ℝ)
    (hw : ∀ Y p, 0 ≤ w Y p ∧ w Y p ≤ W) (hw1 : ∀ Y, ∑ p, w Y p = 1)
    (f : X → ℝ) (hf : (Function.support f).Finite) :
    (∑' x, f x^2) ≤ 4 * W * (N : ℝ)^4 *
      (∑' x, ∑ μ : Fin 2, (f (shift x μ) - f x)^2) +
      2 * (N : ℝ)^2 * (∑' Y, (∑ p, w Y p * f (e ⟨Y,p⟩))^2) := by
  let F (x : X) := f x^2
  let G (x : X) := ∑ μ : Fin 2, (f (shift x μ) - f x)^2
  let m (Y : Y) := ∑ p, w Y p * f (e ⟨Y,p⟩)
  have hF : Summable F := summable_of_hasFiniteSupport (hf.subset (by
    intro x hx; by_contra hn
    have hz := Function.notMem_support.mp hn
    exact hx (by simp [F, hz])))
  have hG : Summable G := by
    apply summable_of_hasFiniteSupport
    refine ((hf.union (hf.preimage (hi 0).injOn)).union
      (hf.preimage (hi 1).injOn)).subset ?_
    intro x hx
    by_contra hn
    have h0 : f x = 0 := Function.notMem_support.mp (fun h => hn (Or.inl (Or.inl h)))
    have h1 : f (shift x 0) = 0 := Function.notMem_support.mp (fun h => hn (Or.inl (Or.inr h)))
    have h2 : f (shift x 1) = 0 := Function.notMem_support.mp (fun h => hn (Or.inr h))
    exact hx (by simp [G, Fin.sum_univ_two, h0, h1, h2])
  have hm : Summable (fun Y => m Y ^ 2) := summable_of_hasFiniteSupport
    ((mean_support e f hf w).subset (by
      intro Y hY; by_contra hn
      have hz : m Y = 0 := Function.notMem_support.mp hn
      exact hY (by simp [hz])))
  have hlocal (Y : Y) :
      (∑ p, F (e ⟨Y,p⟩)) ≤
        4 * W * (N : ℝ)^4 * (∑ p, G (e ⟨Y,p⟩)) + 2 * (N : ℝ)^2 * m Y ^ 2 := by
    have hr := rectangle_poincare (fun i j => f (point Y i j)) (ha Y) (hb Y)
      hW (w Y) (hw Y) (hw1 Y)
    simpa only [F, G, m, he, hs₀, hs₁, Fin.sum_univ_two, Fintype.sum_prod_type,
      Finset.sum_add_distrib] using hr
  obtain ⟨hF', hFe⟩ := sum_partition e F hF
  obtain ⟨hG', hGe⟩ := sum_partition e G hG
  have hsum := hF'.tsum_le_tsum hlocal
    ((hG'.mul_left (4 * W * (N : ℝ)^4)).add (hm.mul_left (2 * (N : ℝ)^2)))
  rw [Summable.tsum_add (hG'.mul_left _) (hm.mul_left _), tsum_mul_left, tsum_mul_left] at hsum
  rwa [← hFe, ← hGe] at hsum

end SigmaModel.Pred.Poincare


