module

public import Phi44Eps.Defs.S16.Response

/-!
# Lemma 16.1: the mobility (paper, `l.obs.mob`, lines 6041–6088)

The lemma is split into the parts that are used separately. `partKernel` and `partForm` contain no constants and hold for all `M.IsAdmissible`; the exact statements 16.3–16.5 use them.
The other parts have constants, in the order of `ForObsSettings`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps

/-- **Lemma 16.1, The mobility, statements before (i) without constants** (`l.obs.mob`, line 6042). Paper: "The multiplier of `Σ_R` lies in `(0,1]` and increases with `R`. The kernel is
nonnegative, with `∑ₓ Σ_R(x) = 1 - (s₀/R)^α`."

Form: for `s₀ < R ≤ ∞`. The matrix is symmetric and commutes with translations, so its multiplier is in `(0,1]` if and only if it is positive definite and at most the identity as a
quadratic form, and "increases" is the order of quadratic forms. For `R = ∞` the sum is `1` (`s₀ / ⊤.toReal = 0`). -/
def ObsMobility.partKernel.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ R : ℝ≥0∞, .ofReal M.s₀ < R →
    (M.mobility R).PosDef ∧ M.mobility R ≤ 1 ∧ (∀ R' : ℝ≥0∞, R ≤ R' → M.mobility R ≤ M.mobility R') ∧
    (∀ x, 0 ≤ M.mobility R x 0) ∧ ∑ x, M.mobility R x 0 = 1 - (M.s₀ / R.toReal) ^ M.α

/-- **Lemma 16.1, bounds of the kernel, and the last bound of (i)** (`l.obs.mob`, lines 6045, 6049). Paper: "`Σ_R(0) ≤ C s₀⁻³`, and if `R < ∞`, it has range `R` and mass `O(1)`", and
"(i) […] If `s ≤ R_max`, then `(K_s Σ_s⁻¹)(0) ≤ C s⁻³`" for `2s₀ ≤ s`.

Form: `HasRange c₁ R C` is "range `R` and mass `O(1)`". The matrix `Σ_s` is invertible by `partKernel`. -/
def ObsMobility.partBounds.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    (∀ R : ℝ≥0∞, .ofReal M.s₀ < R → M.mobility R 0 0 ≤ C * M.s₀ ^ (-3 : ℝ)) ∧
    (∀ R : ℝ, M.s₀ < R → HasRange c₁ R C fun x => M.mobility (.ofReal R) x 0) ∧
    ∀ s : ℝ, 2 * M.s₀ ≤ s → s ≤ Rmax → (smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹) 0 0 ≤ C * s ^ (-3 : ℝ)

/-- **Lemma 16.1(i), quadratic forms** (`l.obs.mob`, line 6049). Paper: "Let `2s₀ ≤ s ≤ R ≤ ∞` […] (i) `K_s ≤ 2Σ_s ≤ 2Σ_R` and `D_{s,R} ≤ 2 d_s Σ_s` as quadratic forms." No constants, so
for all admissible data. -/
def ObsMobility.partForm.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (s : ℝ) (R : ℝ≥0∞), 2 * M.s₀ ≤ s → .ofReal s ≤ R →
    smoothMatrix M.N s ≤ (2 : ℝ) • M.mobility (.ofReal s) ∧ (2 : ℝ) • M.mobility (.ofReal s) ≤ (2 : ℝ) • M.mobility R ∧
    M.window s R ≤ (2 * M.d s) • M.mobility (.ofReal s)

/-- **Lemma 16.1(ii)** (`l.obs.mob`, line 6050). Paper: "Let `2s₀ ≤ s ≤ R ≤ ∞`, and let `f ≥ 0`. (ii) Pointwise, `K_r^{1/2} f ≤ C K_r^{1/2} Σ_R f` for every `r ≥ s₀`." -/
def ObsMobility.partPositive.Stmt : Prop :=
  ForObsSettings fun _ C M _ _ =>
    ∀ (R : ℝ≥0∞) (r : ℝ) (f : M.Fld), .ofReal (2 * M.s₀) ≤ R → M.s₀ ≤ r → 0 ≤ f →
      M.smooth r *ᵥ f ≤ C • (M.smooth r *ᵥ (M.mobility R *ᵥ f))

/-- **Lemma 16.1(iii)** (`l.obs.mob`, line 6051). Paper: "Let `2s₀ ≤ s ≤ R ≤ ∞`, and let `f ≥ 0`. (iii) If `R < ∞`, then pointwise `|K_s^{1/2}(1-Σ_R)f| ≤ C(s₀/s)^α k * K_s^{1/2}f` with a kernel
`k ≥ 0` of range `R` and mass `O(1)`. The multiplier of `K_s^{1/2}(1-Σ_R)` is at most `C(s₀/s)^α`, also for `R = ∞`."

Form: the kernel `k` depends on the model, `s` and `R` and not on `f`, as in the proof (line 6084). The factor `C` in front of `k` is kept. The multiplier is nonnegative; both bounds are stated. -/
def ObsMobility.partDefect.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ _ =>
    (∀ s R : ℝ, 2 * M.s₀ ≤ s → s ≤ R → ∃ k : M.Fld, HasRange c₁ R C k ∧
      ∀ f : M.Fld, 0 ≤ f → ∀ x,
        |(M.smooth s *ᵥ ((1 - M.mobility (.ofReal R)) *ᵥ f)) x| ≤ C * (M.s₀ / s) ^ M.α * (Matrix.circulant k *ᵥ (M.smooth s *ᵥ f)) x) ∧
    ∀ (s : ℝ) (R : ℝ≥0∞), 2 * M.s₀ ≤ s → .ofReal s ≤ R →
      0 ≤ M.smooth s * (1 - M.mobility R) ∧ M.smooth s * (1 - M.mobility R) ≤ (C * (M.s₀ / s) ^ M.α) • (1 : M.Mat)

/-- **Lemma 16.1(iv)** (`l.obs.mob`, line 6052). Paper: "Let `2s₀ ≤ s ≤ R ≤ ∞` […] (iv) If `R ≤ R_max`, then `∑ₓ Ξ_R(x) e^{4c₁|x|/R} ≤ CR^α` and
`(K_R^{1/2} Ξ_R)(x) + (K_R^{1/2} Ξ_R K_R^{1/2})(x) ≤ C R^{α-3} e^{-4c₁|x|/R}`."

Form: the entries of `Ξ_R` are nonnegative (`ObsCovariance.Stmt`), so the bounds are bounds of absolute values; the nonnegativity is asserted here too. -/
def ObsMobility.partCovariance.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    ∀ R : ℝ, 2 * M.s₀ ≤ R → R ≤ Rmax →
      (∀ x, 0 ≤ M.xi (.ofReal R) x 0) ∧
      ∑ x, M.xi (.ofReal R) x 0 * Real.exp (4 * c₁ * torusNorm x / R) ≤ C * R ^ M.α ∧
      ∀ x, (M.smooth R * M.xi (.ofReal R)) x 0 + (M.smooth R * M.xi (.ofReal R) * M.smooth R) x 0 ≤ C * R ^ (M.α - 3) * decayWeight (4 * c₁) R x

end Phi44Eps
