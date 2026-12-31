module

public import SigmaModel.Proofs.Spin.Source.TestRemainder

/-!
# Integrated and deterministic test remainders
L3472–L3475 and L3500. One unused power of the noise absorbs the
polynomial chart-scale factors in the Taylor remainder.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction

/-- Remainder estimates on a free chart and at a deterministic point. -/
theorem scalar_test_integrated (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → 1 < σ →
        σ ≤ 2 * (1 + Real.log b) → (n : ℝ) ≤ σ ^ 2 →
        |spinNoise b| * (2 * σ ^ 20) ≤ 1 / 2 →
        ∀ {X : Type} [Fintype X] [DecidableEq X] (e : Sph n) (p : X → ℝ)
          (L : Tensor n l →L[ℝ] ℝ), (∑ x, p x) = 1 → (∑ x, |p x|) ≤ K → ‖L‖ ≤ 1 →
          ∀ J : ScalarChartJet e σ p L, (∀ m, ∑ v, |J.scalar m v| ≤ K) →
          ∀ h : X × Fin n → ℝ, ‖h‖ ≤ K * σ ^ 20 →
          let F := fun z => L (spinLinear (n := n) l p
            (fun x => spinChartReadAmbient e (spinNoise b) σ z x))
          let err := fun z => F z - ∑ m : Fin 5, spinNoise b ^ m.val * spinWickEval (J.scalar m) z
          let R := fun z => |err z| + |fderiv ℝ err z h|
          ContDiff ℝ 1 F ∧
          (∀ z, ‖z‖ ≤ σ ^ 16 → R z ≤ C * spinNoise b ^ 4) ∧
          ∀ (P : Matrix (X × Fin n) (X × Fin n) ℝ) (u : X × Fin n → ℝ),
            P.PosSemidef → (∀ i, P i i ≤ K) → (∀ i, |u i| ≤ K * σ ^ 12) →
            (Fintype.card (X × Fin n) : ℝ) ≤ K * σ ^ 20 →
            Integrable R (gaussianCoords u P) ∧
              (∫ z, R z ∂gaussianCoords u P) ≤ C * spinNoise b ^ 4 := by
  obtain ⟨B, br, d, hB, hbr, Hr⟩ := scalar_test_error n l hn hl K hK
  let N := B + K
  have hN : 1 ≤ N := by dsimp only [N]; linarith
  obtain ⟨bt, hbt, Ht⟩ := gaussian_integrated_remainder N hN 4 d 5 (by decide)
  obtain ⟨bs, hbs, Hs⟩ := noise_mul_log_pow_small d (ε := 1) (by norm_num)
  let b₀ := max br (max bt bs)
  refine ⟨N + 1, b₀, by linarith, hbr.trans_le (le_max_left _ _), ?_⟩
  intro b σ hb hσ hσ₁ hσ' hnσ hsmall X _ _ e p L hp hpabs hL J hA h hh F err R
  obtain ⟨hF, hR, Hglob, Hloc⟩ := Hr b σ ((le_max_left _ _).trans hb)
    hσ₁ hσ' hnσ hsmall e p L hp hpabs hL J hA h hh
  have hbpos : 0 < b := by linarith [hbr.trans_le ((le_max_left _ _).trans hb)]
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  have hN₀ : 0 ≤ N := by linarith
  have hsmall' := Hs b σ ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
    (by linarith) hσ'
  have habsorb (A : ℝ) (hA : 0 ≤ A) :
      A * spinNoise b ^ 5 * σ ^ d ≤ A * spinNoise b ^ 4 := by
    calc
      _ = A * spinNoise b ^ 4 * (spinNoise b * σ ^ d) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall' (by positivity)
  have hBN : B ≤ N := by dsimp only [N]; linarith
  have hKN : K ≤ N := by dsimp only [N]; linarith
  refine ⟨hF, fun z hz => (Hloc z hz).trans ((habsorb B (by linarith)).trans ?_), ?_⟩
  · gcongr
    linarith
  · intro P u hP hdiag hmean hcard
    have H := Ht b σ ((le_max_left _ _).trans ((le_max_right _ _).trans hb)) hσ hσ'
      P u hP (fun i => (hdiag i).trans hKN)
      (fun i => (hmean i).trans (mul_le_mul_of_nonneg_right hKN (by positivity)))
      (hcard.trans (mul_le_mul_of_nonneg_right hKN (by positivity)))
      R hR.aestronglyMeasurable (fun z => by dsimp only [R]; positivity)
      (fun z => (Hglob z).trans (by gcongr))
      (fun z hz => (Hloc z hz).trans (by gcongr))
    exact ⟨H.1, H.2.trans (habsorb (N + 1) (by linarith))⟩

end SigmaModel.SpinSource
