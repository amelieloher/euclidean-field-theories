module

public import SigmaModel.Proofs.Spin.Source.HarmonicPolynomial
public import SigmaModel.Proofs.Spin.Harmonic.Expansion

/-!
# Polynomial version of the test remainder
L3474–L3475. The polynomial representations of the Taylor coefficients
agree with the literal coefficients in an open neighborhood of the
smaller chart region, so the same derivative remainder applies.
-/

public section

namespace SigmaModel.SpinSource

open Filter Bg
open scoped Topology

/-- Replacing literal Taylor coefficients by their polynomial representatives
preserves both components of the Taylor remainder. -/
theorem harmonic_polynomial_remainder (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ (C b₀ : ℝ) (d : ℕ), 0 < C ∧ 1 < b₀ ∧
      ∀ (b σ : ℝ), b₀ ≤ b → 1 < σ → σ ≤ 2 * (1 + Real.log b) →
      ∀ {X : Type} [Fintype X] (e : Sph n) (p : X → ℝ),
        (∑ x, p x) = 1 → (∑ x, |p x|) ≤ K →
        ∀ (A : ∀ m : Fin 5, (Fin l → Fin n) → (Fin m.val → X × Fin n) → ℝ),
        (∀ m j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
          spinWickEval (A m j) z = spinHarmonicJet (l := l) e σ p m.val z j) →
        let G := fun z => spinLinear (n := n) l p
          (fun x => spinChartReadAmbient e (spinNoise b) σ z x)
        let err := fun z => G z - ∑ m : Fin 5, spinNoise b ^ m.val • vectorWickEval (A m) z
        ∀ z, (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ σ ^ 18) →
          ‖err z‖ + ‖fderiv ℝ err z‖ ≤ C * spinNoise b ^ 5 * σ ^ d := by
  obtain ⟨C, b₀, d, hC, hb₀, H⟩ := SpinHarmonicExpansion.proof n l hn hl K hK
  refine ⟨C, b₀, d, hC, hb₀, ?_⟩
  intro b σ hb hσ hσ' X _ e p hp hpabs A hA G err z hz
  have hpow : σ ^ 18 < σ ^ 20 := by
    rw [show (20 : ℕ) = 18 + 2 by decide, pow_add]
    exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hσ) _) (one_lt_pow₀ hσ (by decide))
  have hnear : ∀ᶠ w in 𝓝 z,
      ∀ x, ‖(WithLp.toLp 2 fun j : Fin n => w (x,j) : Amb n)‖ < σ ^ 20 :=
    eventually_all.mpr fun x => by
      let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
      have hc : Continuous (fun w : X × Fin n → ℝ =>
          (WithLp.toLp 2 fun j : Fin n => w (x,j) : Amb n)) :=
        L.continuous.comp (continuous_pi fun j => continuous_apply (x,j))
      exact hc.norm.continuousAt.eventually_lt continuousAt_const ((hz x).trans_lt hpow)
  let err₀ := fun w => G w -
    ∑ m ∈ Finset.range 5, spinNoise b ^ m • spinHarmonicJet (l := l) e σ p m w
  have he : err =ᶠ[𝓝 z] err₀ := by
    filter_upwards [hnear] with w hw
    have hc (m : Fin 5) :
        vectorWickEval (A m) w = spinHarmonicJet (l := l) e σ p m.val w := by
      ext j
      exact hA m j w hw
    change G w - (∑ m : Fin 5, spinNoise b ^ m.val • vectorWickEval (A m) w) = _
    simp_rw [hc]
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      spinNoise b ^ m • spinHarmonicJet (l := l) e σ p m w)]
  rw [he.eq_of_nhds, he.fderiv_eq]
  exact H b σ hb hσ.le hσ' e p hp hpabs z hz

end SigmaModel.SpinSource
