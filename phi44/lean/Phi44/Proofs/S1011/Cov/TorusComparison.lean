module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Proofs.S1011.Cov.ReferenceComparison

/-! The reference comparison for the waves of a tuned torus (paper lines 3072–3079). -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

/-- The nonnegative lower integral used by the exports agrees with the Bochner
second moment on square-integrable waves. -/
public theorem covariance_wave_sqNorm_toReal {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {j : TorusSite N} (h : MemLp (wave j) 2 μ) :
    (sqNorm μ (wave j)).toReal = ∫ φ, ‖wave j φ‖ ^ 2 ∂μ := by
  have hi := h.integrable_norm_pow (p := 2) (by decide)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hi.aestronglyMeasurable, sqNorm]
  congr 1
  apply lintegral_congr
  intro φ
  simp only [enorm_eq_nnnorm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Comparison of the squared wave norm with the reference symbol at a tuned depth.
Here `δ` is a uniform positive lower bound for the dispersion of the coarse momenta. -/
public theorem covariance_tuned_torus_comparison
    (ha : GaussianReference.alias.Stmt) (hp : GaussianReference.planeWave.Stmt)
    (hf : TorusFourier.Stmt) {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hb : 3 ≤ D.b) (ho : Odd D.b) (hQ : Even D.Q) (hθ : D.θ ≤ 1) {M m : ℕ}
    (hM : 1 ≤ M) (hm : m ≤ M) (j : TorusSite (D.levSide M m)) {δ E : ℝ}
    (hδ : 0 < δ) (hq : δ ≤ omegaSymbol (torusMomentum j)) (hE : E ≤ (2 * (36 / δ))⁻¹)
    (hLp : MemLp (wave j) 2 (T.law M m)) (hpos : 0 < sqNorm (T.law M m) (wave j))
    (herr : ‖(((sqNorm (T.law M m) (wave j)).toReal)⁻¹ : ℂ) -
        (convSymbol (refCov D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)) j)⁻¹‖ ≤ E) :
    let q := torusMomentum j
    let a := tau D.b m + ∑ k : Fin 4 → Fin (D.b ^ m), aliasF (D.b ^ m) q k ^ 2 /
      aliasA (D.b ^ m) (T.nu M m) (schedAt D.b M D.θ m) q k
    |(∫ φ, ‖wave j φ‖ ^ 2 ∂T.law M m) - a| ≤ 2 * (36 / δ) ^ 2 * E := by
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  have hc := hr m hm (T.lam M) (Set.mem_singleton _)
  have ht : schedAt D.b M D.θ m ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hc.1.1.1, hc.1.1.2.trans hθ⟩
  have hN : Even (D.levSide M m) := hQ.mul_right _
  have hfinite : sqNorm (T.law M m) (wave j) ≠ ∞ := by
    have hh := hLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hLp.aestronglyMeasurable] at hh
    intro ht'
    have hpow : (sqNorm (T.law M m) (wave j)) ^ (1 / (2 : ℝ)) < ∞ := by
      simpa only [eLpNorm', sqNorm, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using hh
    rw [ht', ENNReal.top_rpow_of_pos (by norm_num)] at hpow
    exact (lt_irrefl ∞) hpow
  have hu : 0 < (sqNorm (T.law M m) (wave j)).toReal := ENNReal.toReal_pos hpos.ne' hfinite
  intro q a
  rw [← covariance_wave_sqNorm_toReal hLp]
  have herr' : ‖((((sqNorm (T.law M m) (wave j)).toReal)⁻¹ : ℝ) : ℂ) -
      (convSymbol (refCov D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)) j)⁻¹‖ ≤ E := by
    simpa only [Complex.ofReal_inv] using herr
  exact covariance_ref_symbol_comparison ha hp hf hb ho hN m hc.2.1 ht j hδ hq hu hE herr'

end Phi44.Proofs
