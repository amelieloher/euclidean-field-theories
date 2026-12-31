module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.TwoGrad.CorrectorLocalError
import Phi44.Proofs.S1314.TwoGrad.ProfileFluctuation
import Phi44.Proofs.S1314.TwoGrad.ProfileScale
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Resolvents of tapered block profiles

The two corrector estimates give the local form error and
the local pairing error of equation (5203).
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

/-- Step 4 at one length on the tuned torus, with the two
small parameters in (5203) displayed before passing to
the large-scale limit. -/
public theorem tapered_profile_resolvent (hCol : Corrector.Stmt) (hField : CorrectorRandomField.Stmt)
    (hH : HResolventExistsUnique.Stmt) (hOne : OneFormIdentity.Stmt) :
    TunedSetup.Eventually fun D => ∀ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → 3 ≤ D.side M →
        ∀ [IsProbabilityMeasure (T.gibbs M)], ∀ (n j : ℕ), n ≤ j → j ≤ M → 1 ≤ D.ell n →
        D.ell n ≤ D.ell j →
      ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g (D.ell n) N GN →
      ∀ m : ℂ, (∀ x, ∫ φ, N φ x ∂T.gibbs M = m) →
      ∀ (a u : ℝ), 0 ≤ a → 0 < u → u ≤ 1 →
      ∀ (θ : TorusField (D.side M) → ℝ), Differentiable ℝ θ →
        (∀ φ, |θ φ| ≤ a) →
        (∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ (a / D.ell j) ^ 2) →
      ∀ p : TorusSite (D.side M) → ℝ, normSqSites p ≤ 1 →
        gradSqSites p ≤ 192 / (D.ell j * (u ^ 2 * D.ell j)) →
      let μ := T.gibbs M
      let V (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := ((θ φ * p x : ℝ) : ℂ)
      let NV (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := N φ x * V φ x
      let e := (30 * a / u) * (D.ell n / D.ell j)
      let d := C * a ^ 2 * (D.b : ℝ) ^ (-(2 * D.kap * ((j : ℝ) - n)))
      ∃ (P : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GP GD : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsHResolvent μ (T.lam M) g (D.ell n) V P GP ∧ HVecDomain μ (NV - P) GD ∧
        rNormSq μ (T.lam M) g (D.ell n) (NV - P) GD ≤ e ^ 2 ∧
        Real.sqrt (sqNormField μ (NV - P)).toReal ≤ e ∧
        ‖l2InnerField μ V P - m * l2InnerField μ V V‖ ≤ a * e + d := by
  refine MobilityAux.tunedEventually_mono ?_ (corrector_profile_fluctuation hField)
  intro D hD c hc
  obtain ⟨C,hC,hF⟩ := hD c hc
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hF] with g hF
  intro hg T M hM hL _ n j hnj hj hr hrs N GN hN m hm a u ha hu hu₁
    θ hθ haB hGrad p hNorm hp μ V NV e d
  have hprob : IsProbabilityMeasure (torusGibbs (D.side M) (T.lam M) g) := ‹IsProbabilityMeasure (T.gibbs M)›
  have hprob' : IsProbabilityMeasure μ := hprob
  let s := D.ell j
  let r := D.ell n
  have hs : 0 < s := pow_pos (by exact_mod_cast D.b_pos) _
  have ha' : 0 ≤ a / s := div_nonneg ha hs.le
  have hD := hF T M hM n j hnj hj N GN hN θ a (a / s) ha ha' hθ haB hGrad p
  simp_rw [hm] at hD
  have hD' : ‖l2InnerField μ V (fun φ x => (N φ x - m) * V φ x)‖ ≤ d := by
    refine hD.trans ?_
    have he : a ^ 2 + s * (2 * a * (a / s)) = 3 * a ^ 2 := by field_simp; ring
    change C * (a ^ 2 + s * (2 * a * (a / s))) * _ * normSqSites p ≤ d
    rw [he]
    calc
      _ ≤ C * (3 * a ^ 2) * (D.b : ℝ) ^ (-(2 * D.kap * ((j : ℝ) - n))) :=
        mul_le_of_le_one_right (by positivity) hNorm
      _ = d := by dsimp only [d]; ring
  obtain ⟨P,GP,GD,hP,hGD,hErr,hL2,hPair⟩ := corrector_profile_error hCol hH hOne hL
    (T.lam M) g r hg hr N GN hN θ a (a / s) hθ haB ha' hGrad p m d hD'
  let e' := (a + r * (a / s)) * r * Real.sqrt (gradSqSites p) + 2 * r * (a / s) * Real.sqrt (normSqSites p)
  have he' : e' ≤ e := local_profile_error_scale p ha ha' (zero_le_one.trans hr) hs hu hu₁ hrs le_rfl hp hNorm
  have he₀ : 0 ≤ e' := by dsimp only [e']; positivity
  have he₂ := pow_le_pow_left₀ he₀ he' 2
  obtain ⟨_,hVN⟩ := bounded_profile_norm (μ := μ) θ p hθ.continuous.measurable ha haB
  have hVa : Real.sqrt (sqNormField μ V).toReal ≤ a :=
    (Real.sqrt_le_sqrt (hVN.trans (mul_le_of_le_one_right (sq_nonneg _) hNorm))).trans_eq (Real.sqrt_sq ha)
  exact ⟨P,GP,GD,hP,hGD,hErr.trans he₂,hL2.trans he',
    hPair.trans (add_le_add (mul_le_mul hVa he' he₀ ha) le_rfl)⟩

end Phi44.Proofs.TwoGrad
