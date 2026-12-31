module

public import YMFlow.M3.Proofs.Annulus.TwoSum
public import YMFlow.M3.Proofs.Annulus.Tail

/-!
# l.annulus, helper: the estimate of one piece (B:976-990)

A lattice sum `Σ_{(s,s')} a a' Σ_v L(s,s',v)` whose lines agree, after the cutoff, with a smooth function
(`cut·L = g(v + c, U, U')`): by `two_sum` for `g` and the tail `(1 - cut)L`, it is the leading integral
`∫ lead g x M M'` up to the error of `two_sum` and `Σ|a a'(1 - cut)L|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [CompleteSpace E₁] [CompleteSpace E₂] {ι₁ ι₂ : Type} [Countable ι₁] [Countable ι₂]

/-- **One piece.** -/
theorem piece_est {g : Sp E₁ E₂ → ℝ} (hg : ContDiff ℝ 3 g) {ρ B₀ B₃ : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : ∀ p : Sp E₁ E₂, ρ < ‖p.1‖ → g p = 0) (hB0 : ∀ p, |g p| ≤ B₀)
    (hB3 : ∀ p, ‖iteratedFDeriv ℝ 3 g p‖ ≤ B₃) {a : ι₁ → ℝ} {a' : ι₂ → ℝ} {U : ι₁ → E₁} {U' : ι₂ → E₂}
    (ha : Summable fun s => |a s| * (1 + ‖U s‖) ^ 3) (ha' : Summable fun s => |a' s| * (1 + ‖U' s‖) ^ 3)
    (h0 : ∑' s, a s = 0) (h0' : ∑' s, a' s = 0) (c : ι₁ → ι₂ → Dir → ℝ) {L cut : (ι₁ × ι₂) × Pt ℤ → ℝ}
    (hcut : ∀ p, cut p * L p = g (ptR p.2 + c p.1.1 p.1.2, U p.1.1, U' p.1.2))
    (hT : Summable fun p => |a p.1.1 * a' p.1.2 * ((1 - cut p) * L p)|) :
    |∑' ss : ι₁ × ι₂, a ss.1 * a' ss.2 * ∑' v, L (ss, v) -
        ∫ x, lead g x (∑' s, a s • U s) (∑' s, a' s • U' s)| ≤
      (4 * (2 * ρ + 3) ^ 4 + (2 * ρ) ^ 4) * B₃ * (∑' s, |a s| * (1 + ‖U s‖) ^ 3) *
        (∑' s, |a' s| * (1 + ‖U' s‖) ^ 3) + ∑' p, |a p.1.1 * a' p.1.2 * ((1 - cut p) * L p)| := by
  obtain ⟨hs2, he2⟩ := two_sum hg hρ hsupp hB0 hB3 ha ha' h0 h0' c
  set G : (ι₁ × ι₂) × Pt ℤ → ℝ := fun p => g (ptR p.2 + c p.1.1 p.1.2, U p.1.1, U' p.1.2)
  have hL : ∀ p, L p = G p + (1 - cut p) * L p := fun p => by
    simp only [G, ← hcut p]; ring
  have hG : ∀ ss : ι₁ × ι₂, Summable fun v => G (ss, v) := fun ss =>
    summable_of_ball (c := c ss.1 ss.2) (ρ := ρ) fun v hv => hsupp _ hv
  have e := split_sum (a := a) (a' := a') hL hG hs2 hT
  rw [e]
  have hTs : |∑' p, a p.1.1 * a' p.1.2 * ((1 - cut p) * L p)| ≤
      ∑' p, |a p.1.1 * a' p.1.2 * ((1 - cut p) * L p)| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (hT.congr fun p => (Real.norm_eq_abs _).symm)
  have he2' : |∑' ss : ι₁ × ι₂, a ss.1 * a' ss.2 * ∑' v, G (ss, v) -
      ∫ x, lead g x (∑' s, a s • U s) (∑' s, a' s • U' s)| ≤
      (4 * (2 * ρ + 3) ^ 4 + (2 * ρ) ^ 4) * B₃ * (∑' s, |a s| * (1 + ‖U s‖) ^ 3) *
        (∑' s, |a' s| * (1 + ‖U' s‖) ^ 3) := he2
  have t2 := abs_add_le (∑' ss : ι₁ × ι₂, a ss.1 * a' ss.2 * ∑' v, G (ss, v) -
      ∫ x, lead g x (∑' s, a s • U s) (∑' s, a' s • U' s)) (∑' p, a p.1.1 * a' p.1.2 * ((1 - cut p) * L p))
  have e3 : ∑' ss : ι₁ × ι₂, a ss.1 * a' ss.2 * ∑' v, G (ss, v) + ∑' p, a p.1.1 * a' p.1.2 * ((1 - cut p) * L p) -
      ∫ x, lead g x (∑' s, a s • U s) (∑' s, a' s • U' s) = (∑' ss : ι₁ × ι₂, a ss.1 * a' ss.2 * ∑' v, G (ss, v) -
      ∫ x, lead g x (∑' s, a s • U s) (∑' s, a' s • U' s)) + ∑' p, a p.1.1 * a' p.1.2 * ((1 - cut p) * L p) := by ring
  rw [e3]
  linarith

end YMFlow.M3.Proofs.Annulus
