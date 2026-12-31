module

public import YMFlow.M2.Proofs.GaussAverage.Lattice
public import YMFlow.Lib.Series.Series02

/-!
# l.gaussaverage, helper: the row sums of the `L²` and `L¹` norms (09:38)

For a family of terms with (e.everyfield), finite supports and the bound `G` of the norm at the fields
`|·| ≤ Λ`, and a random field `Y`: the weighted sum over `es` of `‖D𝓡(A + Y)(e₁, es)‖_{L²}` (and of the `L¹`
norms) is at most `Q (G + 2E(R) + E(0) s) + far`, `s ≥ P(bad)^{1/2}`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The factor of the near tuples. -/
@[expose] def Qn (R : ℕ) (D : ℝ) : ℝ := (((4 * (2 * R + 1) ^ 4 : ℕ) : ℝ)) ^ 2 * (1 + 2 * (R : ℝ)) ^ D

theorem Qn_nonneg (R : ℕ) (D : ℝ) : 0 ≤ Qn R D := by unfold Qn; positivity

/-- The bound of the far tuples. -/
@[expose] def farB (c C β D : ℝ) (R : ℕ) : ℝ :=
  C * β ^ C * Real.exp (-(c / (1 + Real.log β ^ 2) * R / 2)) * Kp (c / (1 + Real.log β ^ 2) / 2) D *
    max 1 (Lib.Series.Sρ (c / (1 + Real.log β ^ 2) / 8)) ^ 2

theorem farB_nonneg {c C β : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hβ : 0 ≤ β) (D : ℝ) (R : ℕ) :
    0 ≤ farB c C β D R := by
  unfold farB
  have := Kp_nonneg (a := c / (1 + Real.log β ^ 2) / 2) (by positivity) D
  have := Real.rpow_nonneg hβ C
  positivity

/-- **The row sum of the pointwise bounds.** -/
theorem rowsum_le {c C β D g M : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hM : 0 ≤ M) (e₁ : Link ℤ) {j : ℕ} (hj : j ≤ 2) (R : ℕ) {s : ℝ≥0∞} (hs : s ≤ ENNReal.ofReal M) :
    ∑' es : Fin j → Link ℤ, wt D e₁ es *
        (alphaB (ENNReal.ofReal g) c C β R e₁ es + betaB c C β R e₁ es * s) ≤
      ENNReal.ofReal (Qn R D * (g + 2 * Eb c C β R + Eb c C β 0 * M) + farB c C β D R) := by
  have hE := fun x => Eb_nonneg (c := c) hC hβ x
  set X : ℝ≥0∞ := ENNReal.ofReal (g + 2 * Eb c C β R + Eb c C β 0 * M)
  have hpt : ∀ es : Fin j → Link ℤ, wt D e₁ es *
      (alphaB (ENNReal.ofReal g) c C β R e₁ es + betaB c C β R e₁ es * s) ≤
      (if rho e₁ es < R then wt D e₁ es * X else 0) +
        (if rho e₁ es < R then 0 else wt D e₁ es * ENNReal.ofReal (Eb c C β (rho e₁ es))) := by
    intro es
    unfold alphaB betaB
    split_ifs with h
    · rw [add_zero]
      gcongr
      simp only [X]
      rw [ENNReal.ofReal_add (by have := hE R; positivity) (mul_nonneg (hE 0) hM),
        ENNReal.ofReal_add hg (by have := hE R; positivity), ENNReal.ofReal_mul (hE 0),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      gcongr
    · simp
  have hX : X ≤ ENNReal.ofReal (g + 2 * Eb c C β R + Eb c C β 0 * M) := le_rfl
  calc _ ≤ ∑' es : Fin j → Link ℤ, ((if rho e₁ es < R then wt D e₁ es * X else 0) +
        (if rho e₁ es < R then 0 else wt D e₁ es * ENNReal.ofReal (Eb c C β (rho e₁ es)))) :=
        ENNReal.tsum_le_tsum hpt
    _ = (∑' es : Fin j → Link ℤ, if rho e₁ es < R then wt D e₁ es * X else 0) +
        ∑' es : Fin j → Link ℤ,
          (if rho e₁ es < R then 0 else wt D e₁ es * ENNReal.ofReal (Eb c C β (rho e₁ es))) :=
        ENNReal.tsum_add
    _ ≤ ENNReal.ofReal (((4 * (2 * R + 1) ^ 4 : ℕ) : ℝ) ^ j * (1 + 2 * (R : ℝ)) ^ D) * X +
        ENNReal.ofReal (C * β ^ C * Real.exp (-(c / (1 + Real.log β ^ 2) * R / 2)) *
          Kp (c / (1 + Real.log β ^ 2) / 2) D) *
          ENNReal.ofReal (Lib.Series.Sρ (c / (1 + Real.log β ^ 2) / 8)) ^ j :=
        add_le_add (near_sum_le hD e₁ R X) (far_sum_le hD e₁ hj R hc hC hβ)
    _ ≤ ENNReal.ofReal (Qn R D) * X + ENNReal.ofReal (farB c C β D R) := by
        refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) X) ?_
        · unfold Qn
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ hj) (by positivity)
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
        · have hK := Kp_nonneg (a := c / (1 + Real.log β ^ 2) / 2) (by positivity) D
          have hb := Real.rpow_nonneg hβ C
          unfold farB
          rw [ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ max 1 (Lib.Series.Sρ (c / (1 + Real.log β ^ 2) / 8)) ^ 2),
            ENNReal.ofReal_pow (by positivity)]
          refine mul_le_mul_right ?_ _
          calc ENNReal.ofReal (Lib.Series.Sρ (c / (1 + Real.log β ^ 2) / 8)) ^ j ≤
              ENNReal.ofReal (max 1 (Lib.Series.Sρ (c / (1 + Real.log β ^ 2) / 8))) ^ j := by
                gcongr; exact le_max_right _ _
            _ ≤ _ := pow_le_pow_right₀ (by simp) hj
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Qn_nonneg R D), ← ENNReal.ofReal_add
          (mul_nonneg (Qn_nonneg R D) (by have := hE R; have := hE 0; positivity))
          (farB_nonneg hc hC hβ D R)]

variable {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}

/-- **The `L²` norms**: `Σ_es w (E[|D𝓡(A+Y)|²])^{1/2} ≤ Σ_es w (α + β P(bad)^{1/2})`. -/
theorem l2_sum_le (hev : EveryFieldFam c C β r)
    (hdep : ∀ i, ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {j : ℕ} (hj : j < 6) {Λ : ℝ} (hΛ : 0 ≤ Λ) {G : ℝ≥0∞} (e₁ : Link ℤ)
    (hgood : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Λ) → ∀ es : Fin j → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) B (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤ G)
    (R : ℕ) (D : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Field ℤ (Lie N)) (Y : Ω → Field ℤ (Lie N)) :
    ∑' es : Fin j → Link ℤ, wt D e₁ es *
        (∫⁻ ω, coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) (A + Y ω)
          (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤
      ∑' es : Fin j → Link ℤ, wt D e₁ es * (alphaB G c C β R e₁ es +
        betaB c C β R e₁ es * P {ω | A + Y ω ∈ badSet e₁ R Λ} ^ ((1 : ℝ) / 2)) := by
  refine ENNReal.tsum_le_tsum fun es => mul_le_mul_right (lintegral_sq_le fun ω => ?_) _
  refine (point_bound hev hdep hj hΛ e₁ hgood R (A + Y ω) es).trans (le_of_eq ?_)
  congr 1

/-- **The `L¹` norms**: `Σ_es w E[|D𝓡(A+Y)|] ≤ Σ_es w (α + β P(bad))`. -/
theorem l1_sum_le (hev : EveryFieldFam c C β r)
    (hdep : ∀ i, ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {j : ℕ} (hj : j < 6) {Λ : ℝ} (hΛ : 0 ≤ Λ) {G : ℝ≥0∞} (e₁ : Link ℤ)
    (hgood : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Λ) → ∀ es : Fin j → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) B (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤ G)
    (R : ℕ) (D : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Field ℤ (Lie N)) (Y : Ω → Field ℤ (Lie N)) :
    ∑' es : Fin j → Link ℤ, wt D e₁ es *
        ∫⁻ ω, coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) (A + Y ω)
          (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ∂P ≤
      ∑' es : Fin j → Link ℤ, wt D e₁ es * (alphaB G c C β R e₁ es +
        betaB c C β R e₁ es * P {ω | A + Y ω ∈ badSet e₁ R Λ} ^ ((1 : ℝ) / 2)) := by
  refine ENNReal.tsum_le_tsum fun es => mul_le_mul_right ?_ _
  refine (lintegral_le_ab fun ω => ?_).trans (add_le_add_right (mul_le_mul_right (prob_le_sqrt _) _) _)
  refine (point_bound hev hdep hj hΛ e₁ hgood R (A + Y ω) es).trans (le_of_eq ?_)
  congr 1

end YMFlow.M2.Proofs.GaussAverage
