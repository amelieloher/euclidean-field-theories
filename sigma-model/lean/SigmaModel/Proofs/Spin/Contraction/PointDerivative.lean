module

public import SigmaModel.Proofs.Spin.Contraction.GoodDerivativePair
public import SigmaModel.Proofs.Spin.Contraction.IntegratedContraction

/-!
# Integrated derivatives of the fixed-centre tensor test

L3456–L3468. Use the good-event velocity and value estimates and the
global site estimate on the exceptional set. The scalar projection
commutes with the covariance and the first-moment integral.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped Topology

/-- The tensor and its projection obey integrated bounds under the same law. -/
theorem point_derivative_bounds {Ω : Type*} [MeasurableSpace Ω]
    {S : Finset Lattice} {n l : ℕ} {b J : ℝ}
    (hn : 2 ≤ n) (hb : 1 < b) (o : S) (e : Sph n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : Set Ω) (hbad : MeasurableSet bad)
    (q : Ω → Config S n) (v : Ω → S → Amb n)
    (f F : (S → Amb n) → Tensor n l) (hf : SpinTestNear b f) (heq : SpinEquivariant f)
    (hExt : ∀ q : Config S n, F =ᶠ[𝓝 (ambientConfig q)]
      fun z => spinChordCutoff (descendingCutoff 1 2) b z • f z)
    (score : Ω → ℝ)
    {M C D₀ g A B K R₀ : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (hD₀ : 0 ≤ D₀) (hg : 0 < g) (hA : 1 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hN : spinSemi o b J 6 f ≠ ⊤) (hN₁ : spinSemi o b J 10 (spinParallel o f) ≠ ⊤)
    (hH : ∀ e q : Sph n, ‖harmonic l (e : Amb n) - harmonic l q‖ ≤ C * ‖(e : Amb n) - q‖)
    (hHd : ∀ e : Sph n, ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ C)
    (hscore : ∀ᵐ z ∂μ, |score z| ≤ R₀) (hR₀ : 0 ≤ R₀) (hsi : Integrable score μ)
    (hgood : ∀ z ∉ bad, spinGood b 1 (q z) ∧ ∃ (R : Amb n →L[ℝ] Amb n),
      SpinSkew R ∧ ‖R‖ ≤ D₀ * g ∧ ‖v z o‖ ≤ D₀ * g ∧
      (∀ y, inner ℝ (q z y : Amb n) (v z y - R (q z y)) = 0) ∧
      ∀ y, ‖v z y - R (q z y)‖ ≤ M * (spinNoise b * euclNorm (y.1 - o.1) ^ 2))
    (hvalue : ∀ z ∉ bad, ‖f (ambientConfig (q z))‖ ≤ C * (spinSemi o b J 6 f).toReal *
      (spinSize o b J (q z)).toReal ^ 7)
    (herr : ∀ z ∈ bad, ‖fderiv ℝ F (ambientConfig (q z)) (v z)‖ ≤
      B * (spinSemi o b J 6 f).toReal) :
    let N := (spinSemi o b J 6 f).toReal
    let N₁ := (spinSemi o b J 10 (spinParallel o f)).toReal
    let a := fun z => (spinSize o b J (q z)).toReal
    let c := fun z => ‖(q z o : Amb n) - e‖
    let d := fun z => fderiv ℝ F (ambientConfig (q z)) (v z)
    let F₀ := fun z => F (ambientConfig (q z))
    let cov := fun z => (score z - ∫ y, score y ∂μ) • F₀ z
    let D := (∫ z, d z ∂μ) - ∫ z, cov z ∂μ
    let R := ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * D₀ * C
    let C' := 1 + R + C * M + C * R + C ^ 2 * D₀
    Integrable d μ → Integrable F₀ μ → Integrable cov μ →
    AEStronglyMeasurable a μ → AEStronglyMeasurable c μ →
    (∀ p : ℕ, 2 ≤ p → p ≤ 14 → Integrable (fun z => a z ^ p) μ ∧
      (∫ z, a z ^ p ∂μ) ≤ (2 * A) ^ p) →
    Integrable (fun z => c z ^ 2) μ → (∫ z, c z ^ 2 ∂μ) ≤ K * (g * A) ^ 2 →
    ‖D‖ ≤ M * N * (2 * A) ^ 6 + R * g * N * (2 * A) ^ 7 +
      B * N * (μ bad).toReal + 2 * R₀ * ∫ z, ‖F₀ z‖ ∂μ ∧
    |inner ℝ D (harmonic l (e : Amb n))| ≤
      M * N₁ * (2 * A) ^ 10 +
      C' * N * (g * (2 * A) ^ 7 + (K + 1) * 2 ^ 6 * g * A ^ 7 +
        g * ((K + 1) * 2 ^ 7 * g * A ^ 8)) +
      B * N * (μ bad).toReal + 2 * R₀ * ∫ z, ‖F₀ z‖ ∂μ := by
  intro N N₁ a c d F₀ cov D R C' hdi hFi hci ham hcm hm hci₂ hmc
  have hN₀ : 0 ≤ N := ENNReal.toReal_nonneg
  have hN₁₀ : 0 ≤ N₁ := ENNReal.toReal_nonneg
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have ha (z : Ω) : 0 ≤ a z := ENNReal.toReal_nonneg
  have hc (z : Ω) : 0 ≤ c z := norm_nonneg _
  have hbds (z : Ω) (hz : z ∉ bad) :=
    let ⟨hq, R₁, hR₁, hA₁, hv₁, ht, hv⟩ := hgood z hz
    good_derivative_pair hn hb o (q z) hq e f F hf heq hExt (v z) R₁ hR₁ hM hC hD₀ hg.le
      ht hv hA₁ hv₁ hH hHd hN hN₁ (hvalue z hz)
  have hGood (z : Ω) (hz : z ∉ bad) : ‖d z‖ ≤ M * N * a z ^ 6 + R * g * N * a z ^ 7 :=
    (hbds z hz).1
  have hGood₁ (z : Ω) (hz : z ∉ bad) :
      |inner ℝ (d z) (harmonic l (e : Amb n))| ≤ M * N₁ * a z ^ 10 +
        C' * N * (g * a z ^ 7 + c z * a z ^ 6 + g * (c z * a z ^ 7)) := by
    have H := (hbds z hz).2
    change |inner ℝ (d z) (harmonic l (e : Amb n))| ≤
      M * N₁ * a z ^ 10 + (M * N * a z ^ 6 + R * g * N * a z ^ 7) * (C * c z) +
        C * N * a z ^ 7 * (C * (D₀ * g)) at H
    refine H.trans ?_
    have h₁ : C * M ≤ C' := by
      dsimp only [C']
      linarith [mul_nonneg hC hR, mul_nonneg (sq_nonneg C) hD₀]
    have h₂ : C * R ≤ C' := by
      dsimp only [C']
      linarith [mul_nonneg hC hM.le, mul_nonneg (sq_nonneg C) hD₀]
    have h₃ : C ^ 2 * D₀ ≤ C' := by
      dsimp only [C']
      linarith [mul_nonneg hC hM.le, mul_nonneg hC hR]
    have H₁ := mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ N * (c z * a z ^ 6) by positivity [ha z, hc z])
    have H₂ := mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ N * (g * (c z * a z ^ 7)) by positivity [ha z, hc z])
    have H₃ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ N * (g * a z ^ 7) by positivity [ha z])
    nlinarith only [H₁, H₂, H₃]
  refine ⟨integrated_tensor_bound μ bad hbad d F₀ score a hdi hFi hsi ha
    (hm 6 (by decide) (by decide)).1 (hm 7 (by decide) (by decide)).1
    hM.le hR hg.le hN₀ hB hR₀ (hm 6 (by decide) (by decide)).2
    (hm 7 (by decide) (by decide)).2 hGood herr hscore, ?_⟩
  let T := harmonic l (e : Amb n)
  let v' := fun z => inner ℝ (d z) T
  let f' := fun z => inner ℝ (F₀ z) T
  have hv'i : Integrable v' μ := hdi.inner_const T
  have hf'i : Integrable f' μ := hFi.inner_const T
  have hcov' : Integrable (fun z => (score z - ∫ y, score y ∂μ) • f' z) μ := by
    have H := hci.inner_const (𝕜 := ℝ) T
    simpa only [cov, f', real_inner_smul_left, smul_eq_mul] using H
  have he : inner ℝ D T = (∫ z, v' z ∂μ) -
      ∫ z, (score z - ∫ y, score y ∂μ) • f' z ∂μ := by
    dsimp only [D]
    rw [inner_sub_left, real_inner_comm T (∫ z, d z ∂μ),
      real_inner_comm T (∫ z, cov z ∂μ),
      ← integral_inner (𝕜 := ℝ) hdi T, ← integral_inner (𝕜 := ℝ) hci T]
    congr 1
    · apply integral_congr_ae
      exact ae_of_all _ fun z => real_inner_comm _ _
    · apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change inner ℝ T (cov z) = (score z - ∫ y, score y ∂μ) • f' z
        rw [real_inner_comm (cov z) T, show cov z = (score z - ∫ y, score y ∂μ) • F₀ z from rfl,
          real_inner_smul_left]
        rfl
  have herr' (z : Ω) (hz : z ∈ bad) : ‖v' z‖ ≤ B * N := by
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_harmonic_le _ _)).trans (herr z hz)
  have hF' : (∫ z, ‖f' z‖ ∂μ) ≤ ∫ z, ‖F₀ z‖ ∂μ := by
    apply integral_mono hf'i.norm hFi.norm
    intro z
    change ‖f' z‖ ≤ ‖F₀ z‖
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_harmonic_le _ _))
  have HR := integrated_longitudinal_bound μ bad hbad v' f' score a c hv'i hf'i hsi ha hc ham hcm
    (hm 10 (by decide) (by decide)).1 (hm 7 (by decide) (by decide)).1
    (hm 12 (by decide) (by decide)).1 (hm 14 (by decide) (by decide)).1
    hci₂ hA hM.le hC' hg hN₀ hN₁₀ hB hK hR₀
    (hm 10 (by decide) (by decide)).2 (hm 7 (by decide) (by decide)).2
    (hm 12 (by decide) (by decide)).2 (hm 14 (by decide) (by decide)).2 hmc
    (fun z hz => by simpa only [Real.norm_eq_abs, v'] using hGood₁ z hz) herr' hscore
  change |inner ℝ D T| ≤ _
  rw [he, ← Real.norm_eq_abs]
  exact HR.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF' (by positivity)))

end SigmaModel.SpinContraction
