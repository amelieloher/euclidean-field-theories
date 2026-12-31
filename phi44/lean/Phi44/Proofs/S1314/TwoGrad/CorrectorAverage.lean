module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.CenteredCorrector
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The shorter corrector after conditioning

The zero-momentum clause of the response bound implies the
centered corrector estimate used in line 5317.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem sqNorm_level_cast (C : ObservationChain) {e n : ℕ} (h : e = n)
    (F : TorusField (C.extSide e) → ℂ) :
    sqNorm (C.extLaw n) (fun ψ => F (castField (congrArg C.extSide h.symm) ψ)) =
      sqNorm (C.extLaw e) F := by
  subst n
  rfl

/-- At each site the mean-subtracted corrector at level (n) has
a small conditional mean when conditioned at a later level (i). -/
public theorem corrector_average_le (hUp : ResponseUpToWavelength.Stmt)
    (hBridge : CorrectorResponseBridge.Stmt) (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ (n i : ℕ), n ≤ i → ∀ hi : i ≤ M,
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g (D.ell n) N GN →
      ∀ x : TorusSite (D.side M),
        let Ch := depthChain D.b D.Q M (T.lam M) g
        let μ := T.gibbs M
        let u := fun φ => N φ x - ∫ ψ, N ψ x ∂μ
        (sqNorm (T.law M i) (Ch.spinsTo i hi u)).toReal ≤
          (C * T.coup M n * (D.b : ℝ) ^ (-(4 * D.kap * ((i : ℝ) - n)))) ^ 2 := by
  refine MobilityAux.tunedEventually_mono ?_ hUp
  intro D hUp
  obtain ⟨C, hC, hUp⟩ := hUp
  refine ⟨C,hC,?_⟩
  filter_upwards [hUp] with g hUp
  intro hg T M hM n i hni hi A Z G hResp N GN hN x Ch μ u
  let L := D.side M
  let R := D.ell n
  have hr : 0 < R := pow_pos (by exact_mod_cast D.b_pos) _
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  let w (φ : TorusField L) := G R φ x - waveCoeff 0 x
  let p := C * T.coup M n * (D.b : ℝ) ^ (-(4 * D.kap * ((i : ℝ) - n)))
  have hω : omegaSymbol (torusMomentum (0 : TorusSite L)) ≤ (((D.b : ℝ) ^ n) ^ 2)⁻¹ := by
    have hz : torusMomentum (0 : TorusSite L) = 0 := by ext j; simp [torusMomentum]
    rw [hz]
    simp [omegaSymbol]
  have hh := (hUp T M hM n (hni.trans hi) 0 hω A Z G hResp).2.2 rfl i hni hi x
  change sqNorm (T.law M i) (Ch.spinsTo i hi w) ≤ ENNReal.ofReal ((p / (L : ℝ)^2)^2) at hh
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h₁
  obtain ⟨hA, hBr⟩ := hBridge L (T.lam M) g hg R hr (A R) (Z R) (G R) (hResp R hr) N GN hN
  let a := R ^ 2 * A R / (L : ℝ)^2
  have hEq : ∀ᵐ φ ∂μ, (a : ℂ) * N φ x - waveCoeff 0 x = w φ := by
    filter_upwards [(hBr x).1] with φ hφ
    have hLn : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    change ((R ^ 2 * A R / (L : ℝ)^2 : ℝ) : ℂ) * N φ x - waveCoeff 0 x =
      G R φ x - waveCoeff 0 x
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, div_mul_eq_mul_div, mul_comm _ (N φ x)]
    have he : N φ x * ((R ^ 2 * A R : ℝ) : ℂ) = (L : ℂ)^2 * G R φ x := by rw [mul_comm, ← hφ]
    rw [he, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hLn)]
  have hμ : IsProbabilityMeasure μ := (hD D.b D.Q M (T.lam M) g hg).1.isProbabilityMeasure
  have hw : MemLp w 2 μ := ((hResp R hr).2.1.2.1 x).sub (memLp_const _)
  let hj : 0 + (i + 1) ≤ M + 1 := by omega
  have hcolumn := conditional_centered_column_le hD hCons D.b D.Q M (T.lam M) g hg (i + 1) hj
    (fun φ => N φ x) w (a : ℂ) (waveCoeff 0 x) (hN.2.2.1 x).1.1 hw hEq
  have hcast (V : TorusField (D.side M) → ℂ) :
      sqNorm (T.law M i) (Ch.spinsTo i hi V) =
        sqNorm (Ch.extLaw (0 + (i + 1))) (Ch.condExpUp 0 (i + 1) hj V) := by
    exact sqNorm_level_cast Ch (Nat.zero_add (i + 1)) (Ch.condExpUp 0 (i + 1) hj V)
  change ‖(a : ℂ)‖ ^ 2 * (sqNorm (Ch.extLaw (0 + (i + 1))) (Ch.condExpUp 0 (i + 1) hj u)).toReal ≤
    (sqNorm (Ch.extLaw (0 + (i + 1))) (Ch.condExpUp 0 (i + 1) hj w)).toReal at hcolumn
  rw [← hcast u, ← hcast w, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [a]; positivity)] at hcolumn
  have ha : (L : ℝ)^2 * a ≥ 1 := by dsimp only [a]; field_simp; linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ha 2
  have hmul := mul_le_mul_of_nonneg_left (hcolumn.trans h₁) (sq_nonneg ((L : ℝ)^2))
  have hleft (x : ℝ) : ((L : ℝ)^2)^2 * (a ^ 2 * x) = (((L : ℝ)^2) * a)^2 * x := by ring
  have hright : ((L : ℝ)^2)^2 * (p / (L : ℝ)^2)^2 = p^2 := by
    rw [← mul_pow, mul_div_cancel₀ _ (pow_ne_zero _ hL.ne')]
  rw [hleft, hright] at hmul
  exact (le_mul_of_one_le_left ENNReal.toReal_nonneg (by simpa only [one_pow] using hsq)).trans hmul

end Phi44.Proofs.TwoGrad
