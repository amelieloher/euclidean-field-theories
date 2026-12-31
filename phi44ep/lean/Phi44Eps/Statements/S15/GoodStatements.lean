module

public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Defs.S7.Constants
public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Good tori: Lemma 15.1, Theorem 15.3, the bounds e.vol.row and e.vol.row4, Lemmas 15.4 and 15.5 (paper, lines 5470–5659)

**Order of the constants.** Theorem 15.3 is `∀ᶠ Cw, ∃ K, ForStaticConstants Cw fun S => ∃ εstar, …`, and every statement about good tori is
`∀ᶠ Cw, ∀ K, ∃ C …, ForStaticConstants Cw fun S => ∃ εstar, …`. In this order the triple `K` of Theorem 15.3 can be put into the later statements. (`∀ K, ∀ᶠ Cw` would not do: `K` is chosen after
`C_w`.) The constants of this file depend on `C_w` and `K`, and not on `δ`, `g_w`, `R_*`: the proofs use Proposition 9.1, Proposition 9.5, Lemma 9.9, and `y_R ≤ 1 + C g_R` with the constant of
Proposition 8.1, which comes from the bounds of the weak region.

**Conditional laws.** "Given `h_r` the field has the law `𝔼_{r,h_r}`" (Lemma 9.7(i)). So `𝔼[cov(F,F' | h_r)]` is written as the mean of the covariance under `𝔼_{r,k}` over the literal law of `k = h_r`
(`meanCondCov`); `MeanConditionalCovariance.Stmt` says that it is the conditional covariance of every chain.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- The order of the constants of the statements on good tori, for a reader that does not need `C_w`, `δ`, `g_w` (Section 16: `ForObsSettings`): such statements read `R_*` only, so one admissible choice of the other
three numbers can be made inside. -/
theorem exists_constant_of_forStaticConstants {A : Type*} {P : GoodTorusConstants → A → ℝ → Prop}
    (h : ∀ᶠ Cw in atTop, ∀ K : GoodTorusConstants, ∃ C : A, ForStaticConstants Cw fun S => P K C S.Rstar) (K : GoodTorusConstants) :
    ∃ C : A, ∀ᶠ Rstar in atTop, P K C Rstar := by
  obtain ⟨Cw, h⟩ := h.exists
  obtain ⟨C, h⟩ := h K
  obtain ⟨δ, h⟩ := Eventually.exists h
  obtain ⟨gw, h⟩ := h.exists
  exact ⟨C, h⟩

/-- **Lemma 15.1, Local limits with a source** (`l.vol.local`, line 5470). Paper: "Let `0 < g ≤ ∞`, let `I ⊂ (0,∞)` be a compact interval, let `Q ⊂ ℤ³` be finite, and let `f` be a polynomial in the spins in `Q`.
In the critical limit `𝔼_{r,h}[f]` and `𝔼_r[e^{X_h}]` converge to their values for the critical field, uniformly in `r ∈ I` and in `h` from any bounded set of functions with support in `Q`."

Form. `I = [r₀,r₁]`, and the bounded set is `{h : |h| ≤ M, h = 0 outside Q}`. The laws on the torus are read as laws on `ℤ³` (`torusFieldLaw`); close to criticality `Q` lies in the cube, and then the source on the
torus is `h`. The existence of the limit laws and the integrability are asserted. Range `0 < ε ≤ 1/5` (Section 5); the paper has `ε < ε_*`. -/
def LocalLimitsWithSource.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → ∀ (r₀ r₁ : ℝ) (Q : Finset Site) (f : MvPolynomial Q ℝ) (M : ℝ), 0 < r₀ → r₀ ≤ r₁ →
    let S : Set Field := {h | (∀ x, |h x| ≤ M) ∧ ∀ x, x ∉ Q → h x = 0}
    let F : Field → ℝ := fun φ => MvPolynomial.eval (restrictTo Q φ) f
    (∀ r ∈ Set.Icc r₀ r₁, ∀ h ∈ S, LatticeLawExists ε g (criticalMass ε g) (cutKernel ε r) h ∧ Integrable F (criticalCutLaw ε g r h) ∧
      Integrable (fun φ => Real.exp (fieldPairing h φ)) (criticalCutLaw ε g r 0)) ∧
    ∀ η > (0 : ℝ), CloseToCriticality ε g fun lam n => (∀ x ∈ Q, InTorusCube n x) ∧ ∀ r ∈ Set.Icc r₀ r₁, ∀ h ∈ S,
      Integrable F (torusFieldLaw n ε g lam (ENNReal.ofReal r) h) ∧
      |∫ φ, F φ ∂torusFieldLaw n ε g lam (ENNReal.ofReal r) h - ∫ φ, F φ ∂criticalCutLaw ε g r h| ≤ η ∧
      Integrable (fun φ => Real.exp (fieldPairing h φ)) (torusFieldLaw n ε g lam (ENNReal.ofReal r) 0) ∧
      |∫ φ, Real.exp (fieldPairing h φ) ∂torusFieldLaw n ε g lam (ENNReal.ofReal r) 0 - ∫ φ, Real.exp (fieldPairing h φ) ∂criticalCutLaw ε g r 0| ≤ η

/-- **Theorem 15.3, Good tori exist** (`t.vol.good`, line 5512). Paper: "Let `0 < ε < ε_*`, `0 < g ≤ ∞` and `R ≥ R_*`. Close to criticality the torus `𝕋_n` is good up to `R`. The constants of Definition 15.2 do not
depend on `ε`, `g`, `R`, `λ` or `n`."

Form. The constants `K` are chosen after `C_w` and before `δ`, `g_w`, `R_*` and `ε_*` (they come from Propositions 9.1 and 9.5 and Lemma 5.12). The mass `λ₁` and the sides `n₀(λ)` depend on `ε`, `g` and `R`
(line 5522). -/
def GoodToriExist.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ K : GoodTorusConstants, ForStaticConstants Cw fun S => ∃ εstar > 0, ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    ∀ R : ℝ, S.Rstar ≤ R → CloseToCriticality ε g fun lam n => IsGoodUpTo K S.Rstar ε g lam n R

/-- **Bounds on a good torus** (e.vol.row, e.vol.row4 and the unnumbered facts of lines 5519–5526). Paper: "on a torus that is good up to `R`, and for `R_* ≤ r ≤ R`, part (i) and Proposition 9.1 give, with a smaller `c`,
`∑_{x ∈ 𝕋_n} e^{c|x|/r} G_r(x) ≤ C r^α`, `∑_{x₂,x₃,x₄ ∈ 𝕋_n} e^{c diam(0,x₂,x₃,x₄)/r} V₂(0,x₂,x₃,x₄) ≤ C g_r r^{3+2α}`. Here the diameter is that on the torus … The susceptibility `χ_r` of the torus differs from that
of the critical field by at most `g_r² r^α`. A cutoff lowers the correlations, so the bound in (iii) holds for every cutoff, and `𝔼_r[φ(0)²] ≤ C`."

Form. Added: `c r^α ≤ χ_r ≤ C r^α` and `|d_r χ_r - 1| ≤ C g_r` for the torus, which the proofs of Lemmas 15.5 and 15.11 obtain from (e.vol.zero) and Theorem A (line 5657); and `0 < g_r ≤ C`. The cutoff `s` in the last
part is any positive real number. -/
def GoodTorusBounds.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∀ K : GoodTorusConstants, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ForStaticConstants Cw fun S => ∃ εstar > 0, ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    ∀ (lam : ℝ) (N : ℕ) [NeZero N] (R : ℝ), IsGoodUpTo K S.Rstar ε g lam N R →
      (∀ r ∈ Set.Icc S.Rstar R,
        let G : TorusSite N → ℝ := twoPoint (torusCutLaw N ε g lam r 0)
        let gr := runningCoupling ε g (criticalMass ε g) r
        0 < gr ∧ gr ≤ C ∧
        ∑ x, Real.exp (c * torusNorm x / r) * G x ≤ C * r ^ alphaExp ε ∧
        ∑ x : PinnedFamily (TorusSite N) 4, Real.exp (c * torusDiam x.1 / r) * signedCumulant (torusCutLaw N ε g lam r 0) x.1 ≤ C * gr * r ^ (3 + 2 * alphaExp ε) ∧
        |∑ x, G x - cutChi ε g (criticalMass ε g) r| ≤ gr ^ 2 * r ^ alphaExp ε ∧
        c * r ^ alphaExp ε ≤ ∑ x, G x ∧
        |cutMass ε r * ∑ x, G x - 1| ≤ C * gr) ∧
      ∀ s : ℝ, 0 < s →
        (∀ ℓ : ℝ, 1 ≤ ℓ → ∑ x : TorusSite N with torusNorm x ≤ ℓ, twoPoint (torusCutLaw N ε g lam s 0) x ≤ C * ℓ ^ alphaExp ε) ∧
        twoPoint (torusCutLaw N ε g lam s 0) 0 ≤ C

/-- `𝔼'[cov(F, F' | h_r)]` for the field and the observation `h_r` that belong to the base `(R,h)` on the torus of side `N`: the mean of the covariance under `𝔼_{r,k}` over the law of `k = h_r`. For `(R,h) = (∞,0)` and
`F = F' = X_v` it is `𝔼[var(X_v | h_r)]` of Lemmas 15.5 and 15.8. -/
noncomputable def meanCondCov (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) (F F' : TorusField N → ℝ) : ℝ :=
  ∫ k, cov[F, F'; torusCutLaw N ε g lam r k] ∂torusObsLaw N ε g lam r R h

/-- **The conditional covariance** (background: Lemma 9.7(i) at one length). For every chain on a torus, `0 < r ≤ R`, and measurable functions `F`, `F'` of the spins in `L²` of the law of the field: under `𝔼_{r,k}` they are in `L²` for almost
every value `k` of `h_r`, and `meanCondCov` is `𝔼[F F'] - 𝔼[𝔼[F | h_r] 𝔼[F' | h_r]]`, where `𝔼[F | h_r]` is the conditional expectation given the σ-algebra of `h_r`. -/
def MeanConditionalCovariance.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam R h φ H P →
    ∀ r ∈ chainLengths R, ∀ F F' : TorusField N → ℝ, Measurable F → Measurable F' → MemLp F 2 (torusCutLawTop N ε g lam R h) → MemLp F' 2 (torusCutLawTop N ε g lam R h) →
      let m : MeasurableSpace Ω := MeasurableSpace.comap (H r) inferInstance
      (∀ᵐ k ∂torusObsLaw N ε g lam r R h, MemLp F 2 (torusCutLaw N ε g lam r k) ∧ MemLp F' 2 (torusCutLaw N ε g lam r k)) ∧
      Integrable (fun k => cov[F, F'; torusCutLaw N ε g lam r k]) (torusObsLaw N ε g lam r R h) ∧
      (P[fun ω => F (φ ω) | m] =ᵐ[P] fun ω => ∫ ψ, F ψ ∂torusCutLaw N ε g lam r (H r ω)) ∧
      meanCondCov N ε g lam r R h F F' = ∫ ω, F (φ ω) * F' (φ ω) ∂P - ∫ ω, (P[fun ω => F (φ ω) | m]) ω * (P[fun ω => F' (φ ω) | m]) ω ∂P

/-- **Lemma 15.4, Fluctuations of the observation** (`l.vol.source`, line 5608). Paper: "Let `𝕋_n` be good up to `R`, and let `R_* ≤ r ≤ s ≤ R`. Let `𝔼'` be the law `𝔼_{s,h}` with an arbitrary source `h`, or the law `𝔼` without
cutoff, and put `w_r ≔ r^{(3+α)/2}(h_r - 𝔼'[h_r])`. For all `t ∈ ℝ` and all neighbours `x` and `x'`, `𝔼'[e^{t w_r(x)}] ≤ e^{Ct²}` and `𝔼'[e^{t(w_r(x)-w_r(x'))}] ≤ e^{Ct²/r²}`."

Form. The base is `(s,h)` with `r ≤ s ≤ R`, or `(∞,0)`. The law of `h_r` is the literal law `torusObsLaw` (every chain has it: `ObservationPairLaw.Stmt`). The neighbours are `x` and `x' = x + e_k`; the other order is
`t ↦ -t`. Integrability is asserted. -/
def ObservationFluctuations.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∀ K : GoodTorusConstants, ∃ C : ℝ, 0 < C ∧ ForStaticConstants Cw fun S => ∃ εstar > 0, ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    ∀ (lam : ℝ) (N : ℕ) [NeZero N] (R : ℝ), IsGoodUpTo K S.Rstar ε g lam N R →
      ∀ (r : ℝ) (s : ℝ≥0∞) (h : TorusField N), S.Rstar ≤ r → r ≤ R → (ENNReal.ofReal r ≤ s ∧ s ≤ ENNReal.ofReal R ∨ s = ⊤ ∧ h = 0) →
        let μ := torusObsLaw N ε g lam r s h
        let w : TorusField N → TorusField N := fun k x => r ^ ((3 + alphaExp ε) / 2) * (k x - ∫ k', k' x ∂μ)
        (∀ x, Integrable (fun k => k x) μ) ∧
        (∀ (t : ℝ) (x : TorusSite N), Integrable (fun k => Real.exp (t * w k x)) μ ∧ ∫ k, Real.exp (t * w k x) ∂μ ≤ Real.exp (C * t ^ 2)) ∧
        ∀ (t : ℝ) (x : TorusSite N) (i : Fin 3), Integrable (fun k => Real.exp (t * (w k x - w k (x + Pi.single i 1)))) μ ∧
          ∫ k, Real.exp (t * (w k x - w k (x + Pi.single i 1))) ∂μ ≤ Real.exp (C * t ^ 2 / r ^ 2)

/-- **Lemma 15.5, Variance given the observation** (`l.vol.zerowave`, line 5629). Paper: "Let `𝕋_n` be good up to `R`, and let `R_* ≤ r ≤ R`. For every `v : 𝕋_n → ℝ`, `|𝔼[var(X_v | h_r)] - ⟨v, G_r v⟩| ≤ C g_r r^α |v|²` and
`0 ≤ 𝔼[X_v²] - 𝔼[var(X_v | h_r)] ≤ C r^{-(3-α)} ‖v‖²_{ℓ¹}`. For the zero wave, `|d_r 𝔼[var(X_{v₀} | h_r)] - 1| ≤ C g_r`."

Form. `𝔼[var(X_v | h_r)]` is `meanCondCov` for the base `(∞,0)`. -/
def VarianceGivenObservation.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∀ K : GoodTorusConstants, ∃ C : ℝ, 0 < C ∧ ForStaticConstants Cw fun S => ∃ εstar > 0, ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    ∀ (lam : ℝ) (N : ℕ) [NeZero N] (R : ℝ), IsGoodUpTo K S.Rstar ε g lam N R → ∀ r ∈ Set.Icc S.Rstar R,
      let gr := runningCoupling ε g (criticalMass ε g) r
      let V : TorusField N → ℝ := fun v => meanCondCov N ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v)
      (∀ v : TorusField N,
        |V v - ∑ x, ∑ y, v x * fieldCov (torusCutLaw N ε g lam r 0) x y * v y| ≤ C * gr * r ^ alphaExp ε * ∑ x, v x ^ 2 ∧
        V v ≤ ∫ φ, fieldPairing v φ ^ 2 ∂torusLaw N ε g lam 0 0 ∧
        ∫ φ, fieldPairing v φ ^ 2 ∂torusLaw N ε g lam 0 0 - V v ≤ C * r ^ (-(3 - alphaExp ε)) * (∑ x, |v x|) ^ 2) ∧
      |cutMass ε r * V (zeroWave N) - 1| ≤ C * gr

end Phi44Eps
