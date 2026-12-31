module

public import SigmaModel.Proofs.Spin.Source.JetLeading
public import SigmaModel.Proofs.Spin.Source.HarmonicPolynomial
public import SigmaModel.Proofs.Spin.Source.RowBilinear

/-!
# The leading homogeneous polynomials
L3479–L3482. Identify the first two polynomial coefficients everywhere,
using their homogeneity and the Taylor coefficient identity near zero.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinActionExpansion

/-- The tangent component of the weighted row of ambient coordinate arrays. -/
theorem coordinateRow_project {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) (p : X → ℝ) (z : X × Fin n → ℝ) :
    spinProj e (WithLp.toLp 2 (coordinateRow p z)) =
      ∑ x, p x • (spinChartProject e z x : Amb n) := by
  let L := chartTangentCLM e
  have h : (WithLp.toLp 2 (coordinateRow p z) : Amb n) =
      ∑ x, p x • (WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n) := by
    ext j
    simp [coordinateRow]
  rw [← chartTangentCLM_apply]
  change L (WithLp.toLp 2 (coordinateRow p z)) = _
  rw [h, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul]
  change p x • chartTangentCLM e _ = _
  rw [chartTangentCLM_apply]
  rfl

private theorem coordinateRow_smul {X : Type} [Fintype X] {n : ℕ}
    (p : X → ℝ) (z : X × Fin n → ℝ) (t : ℝ) :
    coordinateRow p (t • z) = t • coordinateRow p z := by
  funext j
  simp only [coordinateRow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- On the coefficient-identification region the tangent clip is the identity. -/
theorem harmonic_jet_first_two_uncut {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (p : X → ℝ) (hp : ∑ x, p x = 1) (z : X × Fin n → ℝ)
    (hz : ∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ < σ ^ 20) :
    let v := spinProj e (WithLp.toLp 2 (coordinateRow p z))
    spinHarmonicJet (l := l) e σ p 1 z = fderiv ℝ (harmonic l) (e : Amb n) v ∧
      spinHarmonicJet (l := l) e σ p 2 z =
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n) v v := by
  intro v
  have H := harmonic_jet_first_two (l := l) hn hl e σ p hp z
  have hclip (x : X) : spinChartClip σ (spinChartProject e z x) = spinChartProject e z x :=
    clip_eq_self hσ _ ((spinProj_norm_le e _).trans (hz x).le)
  simp only [hclip, ← coordinateRow_project e p z, iteratedFDeriv_two_apply] at H
  exact H

/-- The polynomial representatives of degrees one and two are the linear
and quadratic expressions in the projected row, on the whole coordinate space. -/
theorem harmonic_polynomial_first_two {X : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (p : X → ℝ) (hp : ∑ x, p x = 1)
    (A₁ : (Fin l → Fin n) → (Fin 1 → X × Fin n) → ℝ)
    (A₂ : (Fin l → Fin n) → (Fin 2 → X × Fin n) → ℝ)
    (hA₁ : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A₁ j) z = spinHarmonicJet (l := l) e σ p 1 z j)
    (hA₂ : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A₂ j) z = spinHarmonicJet (l := l) e σ p 2 z j)
    (z : X × Fin n → ℝ) :
    let v := spinProj e (WithLp.toLp 2 (coordinateRow p z))
    vectorWickEval A₁ z = fderiv ℝ (harmonic l) (e : Amb n) v ∧
      vectorWickEval A₂ z =
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n) v v := by
  intro v
  obtain ⟨t, ht, htz⟩ := site_scaling_small σ hσ z
  have h₁ : vectorWickEval A₁ (t • z) = spinHarmonicJet (l := l) e σ p 1 (t • z) := by
    ext j
    exact hA₁ j _ htz
  have h₂ : vectorWickEval A₂ (t • z) = spinHarmonicJet (l := l) e σ p 2 (t • z) := by
    ext j
    exact hA₂ j _ htz
  have hscale : spinProj e (WithLp.toLp 2 (coordinateRow p (t • z))) = t • v := by
    rw [coordinateRow_smul]
    rw [← chartTangentCLM_apply]
    change chartTangentCLM e (t • WithLp.toLp 2 (coordinateRow p z)) = t • v
    rw [map_smul, chartTangentCLM_apply]
  have H := harmonic_jet_first_two_uncut (l := l) hn hl e σ hσ p hp (t • z) htz
  dsimp only at H
  rw [hscale] at H
  rw [vectorWickEval_smul, H.1, pow_one, map_smul] at h₁
  rw [vectorWickEval_smul, H.2, map_smul, map_smul, smul_apply] at h₂
  simp only [smul_smul] at h₂
  rw [show (1 / 2 : ℝ) * (t * t) = t ^ 2 * (1 / 2) by ring, ← smul_smul] at h₂
  constructor
  · exact smul_right_injective _ ht.ne' h₁
  · exact smul_right_injective _ (pow_pos ht 2).ne' h₂

end SigmaModel.SpinSource
