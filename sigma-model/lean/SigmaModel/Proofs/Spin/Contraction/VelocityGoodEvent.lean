module

public import SigmaModel.Proofs.Spin.Contraction.ReadoutVelocity
public import SigmaModel.Proofs.Spin.Contraction.OutputWeights
public import SigmaModel.Proofs.Spin.Contraction.GraphVelocity

/-!
# Subtracting the rotation on the good chart event

L3456–L3459. On the clipping plateau the mean velocity is the leading
tangent velocity. The normal error and the common rotation give only
noise times a chart polynomial in the residual coefficient.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

private theorem plateau_velocity_error {n : ℕ} (e : Sph n) (z u : Amb n)
    {g σ H : ℝ} (hσ : 1 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2)
    (hz : ‖z‖ ≤ σ ^ 18) (hu : ‖u‖ ≤ H) (ht : inner ℝ (e : Amb n) u = 0) :
    let read := fun t : Amb n => (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
    ‖fderiv ℝ read z u - g • u‖ ≤ 2 * g ^ 2 * σ ^ 18 * H := by
  intro read
  have hσ₀ : 0 < σ := zero_lt_one.trans hσ
  have hz' : ‖spinProj (e : Amb n) z‖ < σ ^ 20 := by
    refine ((spinProj_norm_le e _).trans hz).trans_lt ?_
    exact pow_lt_pow_right₀ hσ (by decide)
  have h : ‖fderiv ℝ read z u - g • spinProj (e : Amb n) u‖ ≤
      2 * g ^ 2 * ‖spinProj (e : Amb n) z‖ * ‖spinProj (e : Amb n) u‖ :=
    chart_velocity_plateau e hσ₀ hg z u hz'
  have hproj : spinProj (e : Amb n) u = u := by simp [spinProj, ht]
  rw [hproj] at h
  have hZ : ‖spinProj (e : Amb n) z‖ ≤ σ ^ 18 := (spinProj_norm_le e _).trans hz
  have hU : ‖spinProj (e : Amb n) u‖ ≤ H := (spinProj_norm_le e _).trans hu
  have h₁ := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2 * g ^ 2 by positivity)
  have h₂ : 0 ≤ 2 * g ^ 2 * σ ^ 18 := by positivity
  exact h.trans (mul_le_mul h₁ hu (norm_nonneg _) h₂)

private theorem central_velocity_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v u : E) {g M E₀ : ℝ} (hg : 0 < g) (hu : ‖u‖ ≤ M)
    (he : ‖v - g • u‖ ≤ E₀) (hE : E₀ ≤ g) :
    ‖v‖ ≤ g * (M + 1) := by
  calc
    _ = ‖(v - g • u) + g • u‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - g • u‖ + ‖g • u‖ := norm_add_le _ _
    _ ≤ E₀ + g * M := by
      rw [norm_smul, Real.norm_of_nonneg hg.le]
      exact add_le_add he (mul_le_mul_of_nonneg_left hu hg.le)
    _ ≤ _ := by linarith

/-- Quantitative good-event velocity bounds for a lifted readout. -/
theorem good_chart_velocity {S : Finset Lattice} {n : ℕ}
    (o : S) (e : Sph n) (q : Config S n) (z u v : S → Amb n)
    {g σ H M C : ℝ} (hg₀ : 0 < g) (hσ : 1 < σ)
    (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2)
    (hZ : ∀ y, ‖z y‖ ≤ σ ^ 18)
    (hU : ∀ y, ‖u y‖ ≤ H) (ht : ∀ y, inner ℝ (e : Amb n) (u y) = 0)
    (hu : ∀ y, ‖u y - u o‖ ≤ C * euclNorm (y.1 - o.1) ^ 2)
    (ho : ‖u o‖ ≤ M) (hTan : ∀ y, inner ℝ (q y : Amb n) (v y) = 0)
    (hv : ∀ y, v y = fderiv ℝ (fun t : Amb n => (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)) (z y) (u y))
    (hch : ∀ y ≠ o, ‖(q y : Amb n) - q o‖ ≤ 24 * g * σ ^ 2 *
      euclNorm (y.1 - o.1) ^ 2)
    (hd : ∀ y ≠ o, 1 ≤ euclNorm (y.1 - o.1))
    (hsmall : 2 * g * σ ^ 18 * H ≤ 1) :
    let A := spinGenerator (q o : Amb n) (v o)
    SpinSkew A ∧ ‖A‖ ≤ g * (M + 1) ∧
      ∀ y, inner ℝ (q y : Amb n) (v y - A (q y)) = 0 ∧
        ‖v y - A (q y)‖ ≤
          (C + g * (4 * σ ^ 18 * H + 24 * (M + 1) * σ ^ 2)) *
            (g * euclNorm (y.1 - o.1) ^ 2) := by
  intro A
  let E := 2 * g ^ 2 * σ ^ 18 * H
  have herror (y : S) : ‖v y - g • u y‖ ≤ E := by
    rw [hv y]
    exact plateau_velocity_error e (z y) (u y) hσ hg (hZ y) (hU y) (ht y)
  have hE : E ≤ g := by
    have h := mul_le_mul_of_nonneg_left hsmall hg₀.le
    dsimp only [E]
    nlinarith only [h]
  have hcenter := central_velocity_bound (v o) (u o) hg₀ ho (herror o) hE
  obtain ⟨hA, hAn, hrem⟩ :=
    centre_rotation_remainder q o v u hTan hg₀.le hu herror hch hd
  refine ⟨hA, hAn.trans_le hcenter, fun y => ⟨(hrem y).1, ?_⟩⟩
  refine (hrem y).2.trans ?_
  have hcoeff : g * C + 2 * E + ‖v o‖ * (24 * g * σ ^ 2) ≤
      (C + g * (4 * σ ^ 18 * H + 24 * (M + 1) * σ ^ 2)) * g := by
    have h := mul_le_mul_of_nonneg_right hcenter (by positivity : 0 ≤ 24 * g * σ ^ 2)
    dsimp only [E]
    nlinarith only [h]
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans_eq (by ring)

end SigmaModel.SpinContraction


