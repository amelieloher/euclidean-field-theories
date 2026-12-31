module

public import SigmaModel.Proofs.Compact.MinimumMatch.HessianMatch
public import SigmaModel.Statements.Compact.Kernels

/-!
# Uniform matched Hessian estimate with the logarithmic radius margin,
P2:L1057–1062, L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- There is a unit tangent direction at an aligned spin when the dimension is
at least three. -/
theorem aligned_direction (n : ℕ) (hn : 3 ≤ n) :
    ∃ (e : Sph n) (v : Bg.SpinTangent e), ‖v‖ = 1 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  let e : Sph n := ⟨EuclideanSpace.single i 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]; norm_num⟩
  let v : Bg.SpinTangent e := ⟨EuclideanSpace.single j 1, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℝ (EuclideanSpace.single i 1 : Amb n) (EuclideanSpace.single j 1) = 0
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hij]⟩
  refine ⟨e, v, ?_⟩
  change ‖(EuclideanSpace.single j 1 : Amb n)‖ = 1
  simp

/-- Uniformly bound corresponding entries of the Hessian at constants,
using the quartic remainder and a margin large relative to the chart radius. -/
theorem exponential_hessian_match (hq : CompactQuarticJets.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (C rate Cstar csp agr : ℝ)
    (hC : 0 < C) (hrate : 0 < rate) (hCstar : 0 < Cstar) (hcsp : 0 < csp)
    (hagr : 0 < agr) :
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 3 ≤ R → 3 ≤ R' →
      ∀ (U : Config (Site R R) n → ℝ) (U' : Config (Site R' R') n → ℝ)
        (K : Matrix (Site R R) (Site R R) ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ),
        IsRegularEnergy τ C rate U → IsRegularEnergy τ C rate U' →
        IsScalarHessian U K → IsScalarHessian U' K' →
        (∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
        (∀ x y, |K' x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
        K.transpose = K → K'.transpose = K' →
        (∀ x, ∑ y, K x y = 0) → (∀ x, ∑ y, K' x y = 0) →
        ∀ (sameGrid : Bool) (s₀ : ℕ), IncrementMatch sameGrid τ C agr s₀ U U' →
        ∀ (x : Site R R) (x' : Site R' R') (s : ℕ), s₀ ≤ s →
        D * (1 + |Real.log τ|) ≤ s →
        ∀ m : Match ({x} : Finset (Site R R)) ({x'} : Finset (Site R' R')) s,
          m.sameGrid = sameGrid →
          ∀ y : neighbourhood ({x} : Finset (Site R R)) s,
            |K x y - K' x' (m.equiv y)| ≤ D * Real.exp (-η * s) := by
  obtain ⟨B, ρ, τ₀, hB, hρ, hτ₀, hτ₀1, hquartic⟩ :=
    hq n hn C rate Cstar csp hC hrate hCstar hcsp
  let D := 512 * C + 3 * B + 8 / agr + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, agr / 4, τ₀, hD, by positivity, hτ₀, hτ₀1, ?_⟩
  intro τ hτ hτle R R' _ _ hR hR' U U' K K' hU hU' hH hH' hK hK' hs hs' hr hr'
    sameGrid s₀ hinc x x' s hs₀ hmargin m hm y
  obtain ⟨e, v, hv⟩ := aligned_direction n hn
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀1
  let h := τ / 16 * Real.exp (-(agr / 4) * s)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhe : h ≤ τ / 16 := by
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ agr / 4))
        (by positivity))) (by positivity)).trans_eq (mul_one _)
  have hτ' : 4 * h < τ := by linarith
  have hh1 : h < 1 / 4 := by linarith
  have hJ := (hquartic R hR τ hτ hτle U K hU hH hK).1
  have hJ' := (hquartic R' hR' τ hτ hτle U' K' hU' hH' hK').1
  have hjet (q : Config (Site R R) n) (hq : q ∈ chart τ)
      (hch : ∀ bond, chord q bond ≤ 4 * h) (w : Amb n) (hw : ‖w‖ ≤ 1) :
      |jet (remainder K U) q ![x] ![w]| ≤ B * (4 * h) ^ 3 := by
    have h := hJ q hq (4 * h) (by positivity) hτ'.le hch 1 (by norm_num) (by norm_num)
      ![x] ![w] (fun j => by fin_cases j; simpa using hw)
    simpa [diameter, siteDist] using h
  have hjet' (q : Config (Site R' R') n) (hq : q ∈ chart τ)
      (hch : ∀ bond, chord q bond ≤ 4 * h) (w : Amb n) (hw : ‖w‖ ≤ 1) :
      |jet (remainder K' U') q ![x'] ![w]| ≤ B * (4 * h) ^ 3 := by
    have h := hJ' q hq (4 * h) (by positivity) hτ'.le hch 1 (by norm_num) (by norm_num)
      ![x'] ![w] (fun j => by fin_cases j; simpa using hw)
    simpa [diameter, siteDist] using h
  have hbound := hessian_match_entry U U' K K' hh hτ' hh1 hB.le hC.le hU.1 hU'.1
    hs hs' hr hr' e v hv x x' s s₀ hs₀ sameGrid m hm hinc hjet hjet' y
  have hsq : h ^ 2 = τ ^ 2 / 256 * Real.exp (-(agr / 2) * s) := by
    dsimp only [h]
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    congr 1 <;> ring
  have hlog : 2 * |Real.log τ| ≤ agr / 4 * s := by
    have hD' : 8 / agr ≤ D := by dsimp [D]; linarith
    have h1 := mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ 1 + |Real.log τ|)
    have h2 : 8 / agr * (1 + |Real.log τ|) ≤ s := h1.trans hmargin
    have h3 := mul_le_mul_of_nonneg_right h2 hagr.le
    rw [mul_comm (8 / agr), mul_assoc, div_mul_cancel₀ _ hagr.ne'] at h3
    linarith [abs_nonneg (Real.log τ)]
  have hpow : (τ ^ 2)⁻¹ ≤ Real.exp (agr / 4 * s) := by
    rw [← Real.exp_log hτ, ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hn := Real.log_nonpos hτ.le hτ1.le
    rw [abs_of_nonpos hn] at hlog
    simpa using hlog
  have hτpow : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1.le
  refine hbound.trans ?_
  rw [hsq]
  have hterm₁ : 2 * C * Real.exp (-agr * s) /
      (τ ^ 2 / 256 * Real.exp (-(agr / 2) * s)) ≤ 512 * C * Real.exp (-(agr / 4) * s) := by
    calc
      _ = (512 * C) * ((τ ^ 2)⁻¹ * Real.exp (-(agr / 2) * s)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]
        have he : Real.exp (-agr * s) * Real.exp (-(-(agr / 2) * s)) =
            Real.exp (-(agr / 2) * s) := by rw [← Real.exp_add]; congr 1; ring
        rw [show 2 * C * Real.exp (-agr * s) / (τ ^ 2 / 256) *
          Real.exp (-(-(agr / 2) * s)) =
          (2 * C / (τ ^ 2 / 256)) *
            (Real.exp (-agr * s) * Real.exp (-(-(agr / 2) * s))) by ring, he]
        field_simp
        ring
      _ ≤ (512 * C) * (Real.exp (agr / 4 * s) * Real.exp (-(agr / 2) * s)) := by
        gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hterm₂ : 768 * B * (τ ^ 2 / 256 * Real.exp (-(agr / 2) * s)) ≤
      3 * B * Real.exp (-(agr / 4) * s) := by
    calc
      _ = 3 * B * (τ ^ 2 * Real.exp (-(agr / 2) * s)) := by ring
      _ ≤ 3 * B * (1 * Real.exp (-(agr / 4) * s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have he : Real.exp (-(agr / 2) * s) ≤ Real.exp (-(agr / 4) * s) := by
          apply Real.exp_le_exp.mpr
          have hp : 0 ≤ agr * (s : ℝ) := by positivity
          linarith
        exact mul_le_mul hτpow he (Real.exp_nonneg _) zero_le_one
      _ = _ := by ring
  calc
    _ ≤ 512 * C * Real.exp (-(agr / 4) * s) + 3 * B * Real.exp (-(agr / 4) * s) :=
      add_le_add hterm₁ hterm₂
    _ ≤ _ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      dsimp [D]
      linarith [show 0 ≤ 8 / agr by positivity]

end SigmaModel.CompactMinimumComparison
