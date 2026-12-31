module

public import Phi44Eps.Proofs.S1112.Point.Disc
public import Phi44Eps.Proofs.S1112.Point.Frame
import Phi44Eps.Proofs.S1112.Analytic.Main

/-!
# The two-point function on the lines `x' + ℤvᵢ`

Paper `paper/phi44eps.tex`, lines 4176–4186. Near a site `x` with `0 ≤ x_k ≤ x_1` all sites `x' = x - ∑ kᵢvᵢ + ∑ lᵢvᵢ` with `|kᵢ|, |lᵢ| ≤ R/200` satisfy `x'·vᵢ ≥ R/2` (`good_combine`). By Lemma 11.6 the function
`j ↦ R^{3-α} G_∞(x' + jvᵢ)` is the restriction of a function `F(j/R)`, holomorphic and bounded on the disc of radius `1/20` (`exists_disc`).
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.PointRate

/-- `x·vᵢ ≥ R/2` for `i = 1,2,3`. -/
@[expose] def Good (R : ℝ) (u : Site) : Prop := ∀ i, R / 2 ≤ ((∑ k, u k * dir i k : ℤ) : ℝ)

theorem exists_disc : ∃ M ε₀ : ℝ, 0 < M ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ R : ℝ, M ≤ R → ∀ u : Site, Good R u → ∀ i,
    ∃ F : ℂ → ℂ, IsDisc M F ∧ ∀ j : ℤ, |(j : ℝ) / R| < 1 / 20 → (F ((j / R : ℝ) : ℂ)).re = R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) (u + j • dir i) := by
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := twoPointAnalytic
  refine ⟨C, ε₀, hC, hε₀, fun ε h0 h1 g hg R hR u hu i => ?_⟩
  have hR0 : 0 < R := hC.trans_le hR
  obtain ⟨F, h2, h3, h4⟩ := H ε h0 h1 g hg R hR (dir i) (dir_mem i) u (hu i)
  have hm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 20)) : (R : ℂ) * z ∈ Metric.ball (0 : ℂ) (R / 20) := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    calc R * ‖z‖ < R * (1 / 20) := by gcongr
      _ = R / 20 := by ring
  have hp : 0 < R ^ (3 - alphaExp ε) := Real.rpow_pos_of_pos hR0 _
  refine ⟨fun z => ((R ^ (3 - alphaExp ε) : ℝ) : ℂ) * F (R * z), ⟨(h2.comp (differentiable_id.const_mul _).differentiableOn fun z hz => hm hz).const_mul _, fun z hz => ?_⟩, fun j hj => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    calc _ ≤ R ^ (3 - alphaExp ε) * (C * R ^ (alphaExp ε - 3)) := by gcongr; exact h3 _ (hm hz)
      _ = C * (R ^ (3 - alphaExp ε) * R ^ (alphaExp ε - 3)) := by ring
      _ = C := by rw [← Real.rpow_add hR0, show 3 - alphaExp ε + (alphaExp ε - 3) = 0 by ring, Real.rpow_zero, mul_one]
  · have e : (R : ℂ) * ((j / R : ℝ) : ℂ) = (j : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hR0.ne', Complex.ofReal_intCast]
    have hj' : |(j : ℝ)| < R / 20 := by
      rw [abs_div, abs_of_pos hR0, div_lt_iff₀ hR0] at hj
      linarith
    simp only [e, h4 j hj']
    rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem good_combine {R : ℝ} {x : Site} (hx : siteNorm x = R) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ x 0) {k l : Fin 3 → ℤ} (hk : ∀ i, |(k i : ℝ)| ≤ R / 200) (hl : ∀ i, |(l i : ℝ)| ≤ R / 200) :
    Good R (x - combine k + combine l) := by
  have hR0 : 0 ≤ R := hx ▸ norm_nonneg _
  have e : R ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 := by
    rw [← hx, siteNorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [siteToSpace]
  have a0 : (0 : ℝ) ≤ x 0 := by exact_mod_cast h0 0
  have a1 : (0 : ℝ) ≤ x 1 := by exact_mod_cast h0 1
  have a2 : (0 : ℝ) ≤ x 2 := by exact_mod_cast h0 2
  have b1 : (x 1 : ℝ) ≤ x 0 := by exact_mod_cast h1 1
  have b2 : (x 2 : ℝ) ≤ x 0 := by exact_mod_cast h1 2
  have c1 : (x 1 : ℝ) ^ 2 ≤ (x 0 : ℝ) ^ 2 := pow_le_pow_left₀ a1 b1 2
  have c2 : (x 2 : ℝ) ^ 2 ≤ (x 0 : ℝ) ^ 2 := pow_le_pow_left₀ a2 b2 2
  have hbig : 57 / 100 * R ≤ x 0 := by
    refine le_of_sq_le_sq ?_ a0
    nlinarith [sq_nonneg R]
  have k0 := abs_le.1 (hk 0)
  have k1 := abs_le.1 (hk 1)
  have k2 := abs_le.1 (hk 2)
  have l0 := abs_le.1 (hl 0)
  have l1 := abs_le.1 (hl 1)
  have l2 := abs_le.1 (hl 2)
  have p0 : (x - combine k + combine l) 0 = x 0 - (k 0 + k 1 + k 2) + (l 0 + l 1 + l 2) := rfl
  have p1 : (x - combine k + combine l) 1 = x 1 - k 1 + l 1 := rfl
  have p2 : (x - combine k + combine l) 2 = x 2 - k 2 + l 2 := rfl
  have key (d : Site) (h0 : d 0 = 1) (h12 : (d 1 = 0 ∧ d 2 = 0) ∨ (d 1 = 1 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 1)) : R / 2 ≤ ((∑ a, (x - combine k + combine l) a * d a : ℤ) : ℝ) := by
    rw [Fin.sum_univ_three, p0, p1, p2, h0]
    push_cast
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> push_cast <;> linarith
  intro i
  match i with
  | 0 => exact key _ rfl (Or.inl ⟨rfl, rfl⟩)
  | 1 => exact key _ rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | 2 => exact key _ rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))

end Phi44Eps.Proofs.PointRate
