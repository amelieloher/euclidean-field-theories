module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S9.Forms

/-!
# The field under an arbitrary source: Propositions 9.1, 9.3, 9.4, Lemma 9.5, Proposition 9.6, and the norms of `d^ℓ W_R`

Paper `paper/phi44eps.tex`, lines 2733–2950 and 3113.

**Constants** (line 2726): "The constants of this section do not depend on `δ`, `g_w` or `R_*`. So we may suppose that `g_w` is small and `R_*` is large compared with them." So `C, c, C_{n,k}, …` stand after `C_w` and before
`ForStaticConstants` (`S7/Constants`). The condition `δ ≤ 1/400` (line 2726) is contained in "for all small `δ`". Families of constants, as `C_{n,k}`, are functions; `δ, g_w, R_*, ε_*` do not depend on the indices.

**The weak interval.** The paper supposes that the law is weak on `[R_*,R₁]` and takes `R_* ≤ R ≤ R₁`. Here the law is weak on `[R_*,R]`. This is the same (take `R₁ = R`), and it contains the intervals `[R_*,R₁)` with `R₁ ≤ ∞`.

**Laws.** `ε ∈ [0,ε_*)`, `0 < g ≤ ∞`, `λ ∈ ℝ` arbitrary (`b = -λ > 0` for `g = ∞`): "The mass is arbitrary" (line 2724).
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Decay at zero source -/

/-- **Proposition 9.1, Decay at zero source** (`p.src.tree`, line 2733). Paper: "Let the law be weak on `[R_*,R₁]`, and let `R_* ≤ R ≤ R₁`. With an absolute `c > 0`
`∑ₓ e^{c|x|/R} G_R(x) ≤ C R^α`, `∑_{x₂,x₃,x₄} e^{c diam(0,x₂,x₃,x₄)/R} V₂(0,x₂,x₃,x₄) ≤ C g_R R^{3+2α}`. For all `n ≥ 1` and `k ≥ 0`
`∑_{x₂,…,x_{2n}} (1 + diam(0,x₂,…,x_{2n})/R)^k V_n(0,x₂,…,x_{2n}) ≤ C_{n,k} g_R^{n-1} R^{α+(n-1)(3+α)}`."

Form. The convergence of the series is asserted. `V_n` is `signedCumulant` of the law `E_R`. -/
def DecayAtZeroSource.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ (C : ℝ) (Cnk : ℕ → ℕ → ℝ), ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) →
      let μ : Measure Field := cutLaw ε g lam R 0
      ((Summable fun x : Site => Real.exp (c * siteNorm x / R) * twoPoint μ x) ∧
        ∑' x : Site, Real.exp (c * siteNorm x / R) * twoPoint μ x ≤ C * R ^ alphaExp ε) ∧
      ((Summable fun x : PinnedFamily Site 4 => Real.exp (c * siteDiam x.1 / R) * signedCumulant μ x.1) ∧
        ∑' x : PinnedFamily Site 4, Real.exp (c * siteDiam x.1 / R) * signedCumulant μ x.1 ≤ C * runningCoupling ε g lam R * R ^ (3 + 2 * alphaExp ε)) ∧
      ∀ n k : ℕ, 1 ≤ n →
        (Summable fun x : PinnedFamily Site (2 * n) => (1 + siteDiam x.1 / R) ^ k * signedCumulant μ x.1) ∧
        ∑' x : PinnedFamily Site (2 * n), (1 + siteDiam x.1 / R) ^ k * signedCumulant μ x.1 ≤
          Cnk n k * runningCoupling ε g lam R ^ (n - 1) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε))

/-! ### Derivatives at an arbitrary source -/

/-- **Proposition 9.3, Derivatives at an arbitrary source** (`p.src.local`, line 2801). Paper: "Let the law be weak on `[R_*,R₁]`, and let `R_* ≤ R ≤ R₁`. Let `h` be a source, and let `q_i` be a unit probe at `x_i` for `1 ≤ i ≤ ℓ`.
Then `|⟨q₁, m_R(h)⟩| ≤ C |h|_{R,x₁}` and `|cum_{R,h}(⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩)| ≤ C_ℓ exp(-c_ℓ diam(x₁,…,x_ℓ)/R)` (`ℓ ≥ 2`)."

Form. The existence of the law `E_{R,h}` is asserted. The points `x_i` are in `ℝ³`, as in Definition 9.2. A unit probe has finite support, so the pairings are finite sums. -/
def DerivativesAtSource.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ (C : ℝ) (Cl cl : ℕ → ℝ), (∀ l, 0 < cl l) ∧ ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) → ∀ h : Field, IsSource h →
      LatticeLawExists ε g lam (cutKernel ε R) h ∧
      (∀ (x : Space) (q : Field), IsUnitProbe ε R x q → |fieldPairing q (fieldMean (cutLaw ε g lam R h))| ≤ C * sourceAmplitude ε R x h) ∧
      ∀ l : ℕ, 2 ≤ l → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
        |logZDeriv (cutLaw ε g lam R h) q| ≤ Cl l * Real.exp (-(cl l * configDiam x / R))

/-- **Proposition 9.4, Smallness of the higher derivatives** (`p.src.small`, line 2827). Paper: "In the situation of Proposition 9.3 let `3 ≤ ℓ ≤ 9`. For every `N ≥ 0`
`|cum_{R,h}(⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩)| ≤ C_N g_R^{⌈ℓ/2⌉-1} (1 + |h|_{R,x₁})^{40} (1 + diam(x₁,…,x_ℓ)/R)^{-N}`."

Form. `⌈ℓ/2⌉ - 1 = (ℓ+1)/2 - 1` in natural numbers. The amplitude is taken at the first point, `x 0`; `ℓ = k + 1`, so that there is a first point. -/
def HigherDerivativesSmall.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ CN : ℕ → ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) → ∀ h : Field, IsSource h →
      LatticeLawExists ε g lam (cutKernel ε R) h ∧
      ∀ k N : ℕ, 3 ≤ k + 1 → k + 1 ≤ 9 → ∀ (x : Fin (k + 1) → Space) (q : Fin (k + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
        |logZDeriv (cutLaw ε g lam R h) q| ≤
          CN N * runningCoupling ε g lam R ^ ((k + 1 + 1) / 2 - 1) * (1 + sourceAmplitude ε R (x 0) h) ^ 40 / (1 + configDiam x / R) ^ N

/-- **Lemma 9.5, Taylor series at zero source** (`l.src.series`, line 2836). Paper: "Let `χ_R < ∞`, and let `f ≥ 0` have finite support. Let `cum_j(⟨f,φ⟩)` be the cumulants of `⟨f,φ⟩` under `E_R`, and let `-cum₄(⟨f,φ⟩) < 12`. Then
for `n ≥ 2` `∑_{x₁,…,x_{2n}} V_n(x₁,…,x_{2n}) ∏ f(x_i) ≤ ((2n)!/n) (-cum₄(⟨f,φ⟩)/12)^{n/2}`. If `|h| + |q₁| + … + |q_ℓ| ≤ f`, then
`cum_{R,h}(⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩) = ∑_{n ≥ 1, 2n ≥ ℓ} (1/(2n-ℓ)!) cum_R(⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩,⟨h,φ⟩,…,⟨h,φ⟩)`" with `2n - ℓ` entries `⟨h,φ⟩`.

Form. The lemma is exact, so there are no constants; the range `0 ≤ ε ≤ 1/5` is that of Section 5. The first sum has finitely many terms that are not zero. The series is a `HasSum`, so it converges absolutely. `ℓ ≥ 1`. The law with the
source `h`, which has finite support, exists (asserted). -/
def TaylorSeriesAtZero.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    let μ : Measure Field := cutLaw ε g lam R 0
    ∀ f : Field, (∀ x, 0 ≤ f x) → (Function.support f).Finite → -logZDeriv μ (fun _ : Fin 4 => f) < 12 →
      0 ≤ -logZDeriv μ (fun _ : Fin 4 => f) ∧
      (∀ n : ℕ, 2 ≤ n → ∑' x : Fin (2 * n) → Site, signedCumulant μ x * ∏ i, f (x i) ≤
        (2 * n).factorial / n * (-logZDeriv μ (fun _ : Fin 4 => f) / 12) ^ ((n : ℝ) / 2)) ∧
      ∀ (l : ℕ) (h : Field) (q : Fin l → Field), 1 ≤ l → (∀ x, |h x| + ∑ i, |q i x| ≤ f x) →
        LatticeLawExists ε g lam (cutKernel ε R) h ∧
        HasSum (fun n : {n : ℕ // 1 ≤ n ∧ l ≤ 2 * n} =>
            ((2 * n.1 - l).factorial : ℝ)⁻¹ * logZDeriv μ (Sum.elim q fun _ : Fin (2 * n.1 - l) => h))
          (logZDeriv (cutLaw ε g lam R h) q)

/-! ### The covariance at an arbitrary source -/

/-- `½ ∑_{z,w} V₂(x,y,z,w) h(z) h(w)`, the first term of the expansion of `G_R - G_R(h)` in the source (e.src.cov2, line 2901). -/
def covarianceFirstTerm (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h : Field) (x y : Site) : ℝ :=
  (∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * h p.1 * h p.2) / 2

/-- **Proposition 9.6, The covariance at an arbitrary source** (`p.src.cov`, `p.src.cov2`, line 2894). Paper: "Let the law be weak on `[R_*,R₁]`, and let `R_* ≤ R ≤ R₁`. For every source `h`, every `x ∈ ℤ³` and every `k ≥ 0`,
`∑_y (1 + |x-y|/R)^k |G_R - G_R(h)|(x,y) ≤ C_k g_R R^α (1 + |h|_{R,x})^8`,
`∑_y (1 + |x-y|/R)^k |(G_R - G_R(h))(x,y) - ½ ∑_{z,w} V₂(x,y,z,w) h(z) h(w)| ≤ C_k g_R² R^α (1 + |h|_{R,x})^{16}`."

Form. The convergence of all series is asserted, also that of the double series over `z, w`. -/
def CovarianceAtSource.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ Ck : ℕ → ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) → ∀ h : Field, IsSource h →
      LatticeLawExists ε g lam (cutKernel ε R) h ∧ ∀ x : Site,
        let D : Site → ℝ := fun y => twoPoint (cutLaw ε g lam R 0) (x - y) - fieldCov (cutLaw ε g lam R h) x y
        (∀ y, Summable fun p : Site × Site => signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * h p.1 * h p.2) ∧
        ∀ k : ℕ,
          ((Summable fun y => (1 + siteNorm (x - y) / R) ^ k * |D y|) ∧
            ∑' y, (1 + siteNorm (x - y) / R) ^ k * |D y| ≤ Ck k * runningCoupling ε g lam R * R ^ alphaExp ε * (1 + sourceAmplitude ε R (siteToSpace x) h) ^ 8) ∧
          (Summable fun y => (1 + siteNorm (x - y) / R) ^ k * |D y - covarianceFirstTerm ε g lam R h x y|) ∧
            ∑' y, (1 + siteNorm (x - y) / R) ^ k * |D y - covarianceFirstTerm ε g lam R h x y| ≤
              Ck k * runningCoupling ε g lam R ^ 2 * R ^ alphaExp ε * (1 + sourceAmplitude ε R (siteToSpace x) h) ^ 16

/-! ### The norms of the derivatives of `W_R` -/

/-- **The norms of the derivatives of `log Z_R`** (unnumbered fact, line 3113; used at 3099 and 3657 and in Section 14). Paper: "So `‖d^ℓW_R‖ = [log Z_R]_{ℓ,R}`. If the law is weak on `[R_*,R]`, this norm is at most `C` for `ℓ ≤ 2` and
at most `C g_R^{⌈ℓ/2⌉-1}` for `3 ≤ ℓ ≤ 9`, by Propositions 9.3 and 9.4." The orders are `1 ≤ ℓ ≤ 9`. -/
def RunningWNorms.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) →
      (∀ l ∈ Set.Icc 1 2, jetNorm ε R (logZJet ε g lam R) l ≤ ENNReal.ofReal C) ∧
      ∀ l ∈ Set.Icc 3 9, jetNorm ε R (logZJet ε g lam R) l ≤ ENNReal.ofReal (C * runningCoupling ε g lam R ^ ((l + 1) / 2 - 1))

end Phi44Eps
