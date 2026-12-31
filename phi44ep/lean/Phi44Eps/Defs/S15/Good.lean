module

public import Phi44Eps.Statements.S9.Amplitude
public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Defs.Core.Running

/-!
# Good tori: Definition 15.2 (`d.vol.good`, paper, lines 5488–5510)

* `GoodTorusConstants`: the constants `c`, `C`, `C_k` of the definition. Theorem 15.3 (`GoodToriExist.Stmt`) gives one such triple, chosen after `C_w` and before `δ`, `g_w`, `R_*`, `ε_*`.
  "The estimates on good tori have the same constants at every length" (line 5522). Every later statement about good tori is for an arbitrary `K : GoodTorusConstants`, and its own
  constants are chosen after `K`; so all of them hold together for the triple of Theorem 15.3.
* `IsGoodUpTo K Rstar ε g lam N R`: the torus of side `N` with the mass `lam` is good up to `R`.

Conventions. `r` runs through the real numbers in `[R_*, R]`. The torus law at the length `r` as a law of fields on `ℤ³` that vanish outside the cube is `torusFieldLaw` of S5, so
`G_r` and `V₂` "vanish outside the cube" by definition. `V₂` is `signedCumulant` for four spins. The running coupling `g_r` "always belongs to the critical field" (line 5462). The amplitude is
`torusSourceAmplitude` of S9. For `g = ∞` the mass is `lam = -b`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- The diameter of a family of sites of a torus, for the periodic distance (line 5525). -/
def torusDiam {ι : Type*} {N : ℕ} (x : ι → TorusSite N) : ℝ := ⨆ p : ι × ι, torusNorm (x p.1 - x p.2)

/-- The constants of Definition 15.2 (line 5509): "`c` and `C` are absolute constants and `C_k` depends on `k` only". -/
structure GoodTorusConstants where
  /-- The rate `c` of the exponential weights in part (i). -/
  c : ℝ
  /-- The constant `C` of part (iii). -/
  C : ℝ
  /-- The constants `C_k` of part (ii). -/
  Ck : ℕ → ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  Ck_pos : ∀ k, 0 < Ck k

/-- **Definition 15.2, Good tori** (`d.vol.good`, line 5488). Paper: "Let `0 < ε < ε_*`, `0 < g ≤ ∞`, `λ > λ_c` and `n ≥ R ≥ R_*`. The torus `𝕋_n` with the mass `λ` is *good up to `R`* if the following holds for
every `r ∈ [R_*,R]`.
(i) At zero source, where the sums run over `ℤ³`, and `G_r` and `V₂` vanish outside the cube,
`∑_x e^{c|x|/r} |G_r(x) - Ḡ_r(x)| ≤ g_r² r^α` and `∑_{x₂,x₃,x₄} e^{c diam(0,x₂,x₃,x₄)/r} |V₂ - V̄₂|(0,x₂,x₃,x₄) ≤ g_r² r^{3+2α}`.
(ii) For every source `h : 𝕋_n → ℝ`, every `x ∈ 𝕋_n` and every `k ≥ 0`, `∑_y (1+|x-y|/r)^k |G_r - G_r(h)|(x,y) ≤ C_k g_r r^α (1 + |h|_{r,x})⁸` and
`∑_y (1+|x-y|/r)^k |(G_r - G_r(h))(x,y) - ½ ∑_{z,w} V₂(x,y,z,w) h(z) h(w)| ≤ C_k g_r² r^α (1 + |h|_{r,x})¹⁶`.
(iii) Without cutoff, `∑_{|x| ≤ ℓ} 𝔼[φ(0)φ(x)] ≤ C ℓ^α` for every `ℓ ≥ 1`."

Form. The conditions `λ > λ_c` and `R_* ≤ R ≤ n` are fields, with `b = -λ > 0` for `g = ∞`; the range of `ε` is in the statements. The sums over `ℤ³` in (i) are asserted to converge. `k` is a natural
number: the paper's later uses have integer `k`, and for real `k` one takes the next integer. The diameter in (i) is that in `ℤ³`. -/
structure IsGoodUpTo (K : GoodTorusConstants) (Rstar ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (N : ℕ) [NeZero N] (R : ℝ) : Prop where
  ferroParam : IsFerroParam g (-lam)
  criticalMass_lt : criticalMass ε g < lam
  Rstar_le : Rstar ≤ R
  le_side : R ≤ N
  /-- (e.vol.zero), line 5494. -/
  covariance : ∀ r ∈ Set.Icc Rstar R,
    let F : Site → ℝ := fun x => Real.exp (K.c * siteNorm x / r) * |twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x - twoPoint (criticalCutLaw ε g r 0) x|
    Summable F ∧ ∑' x, F x ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε
  /-- (e.vol.zero4), line 5496. -/
  fourthCumulant : ∀ r ∈ Set.Icc Rstar R,
    let F : PinnedFamily Site 4 → ℝ := fun x => Real.exp (K.c * siteDiam x.1 / r) *
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1|
    Summable F ∧ ∑' x, F x ≤ runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ (3 + 2 * alphaExp ε)
  /-- (e.vol.source1), line 5501. -/
  source_first : ∀ r ∈ Set.Icc Rstar R, ∀ (h : TorusField N) (x : TorusSite N) (k : ℕ),
    ∑ y, (1 + torusNorm (x - y) / r) ^ k * |fieldCov (torusCutLaw N ε g lam r 0) x y - fieldCov (torusCutLaw N ε g lam r h) x y| ≤
      K.Ck k * runningCoupling ε g (criticalMass ε g) r * r ^ alphaExp ε * (1 + torusSourceAmplitude N ε r x h) ^ 8
  /-- (e.vol.source2), line 5503. -/
  source_second : ∀ r ∈ Set.Icc Rstar R, ∀ (h : TorusField N) (x : TorusSite N) (k : ℕ),
    ∑ y, (1 + torusNorm (x - y) / r) ^ k * |fieldCov (torusCutLaw N ε g lam r 0) x y - fieldCov (torusCutLaw N ε g lam r h) x y -
        1 / 2 * ∑ z, ∑ w, signedCumulant (torusCutLaw N ε g lam r 0) ![x, y, z, w] * h z * h w| ≤
      K.Ck k * runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε * (1 + torusSourceAmplitude N ε r x h) ^ 16
  /-- Part (iii), line 5507. -/
  infrared : ∀ ℓ : ℝ, 1 ≤ ℓ → ∑ x : TorusSite N with torusNorm x ≤ ℓ, twoPoint (torusLaw N ε g lam 0 0) x ≤ K.C * ℓ ^ alphaExp ε

/-- A torus that is good up to `R` is good up to every length in `[R_*, R]`. -/
theorem IsGoodUpTo.mono {K : GoodTorusConstants} {Rstar ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {N : ℕ} [NeZero N] {R R' : ℝ} (h : IsGoodUpTo K Rstar ε g lam N R)
    (h1 : Rstar ≤ R') (h2 : R' ≤ R) : IsGoodUpTo K Rstar ε g lam N R' := by
  have hs : ∀ r ∈ Set.Icc Rstar R', r ∈ Set.Icc Rstar R := fun r hr => ⟨hr.1, hr.2.trans h2⟩
  exact ⟨h.ferroParam, h.criticalMass_lt, h1, h2.trans h.le_side, fun r hr => h.covariance r (hs r hr), fun r hr => h.fourthCumulant r (hs r hr),
    fun r hr => h.source_first r (hs r hr), fun r hr => h.source_second r (hs r hr), h.infrared⟩

/-- Larger constants `C`, `C_k` and a smaller rate `c` give a weaker condition for (ii) and (iii). -/
theorem IsGoodUpTo.of_le {K K' : GoodTorusConstants} {Rstar ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {N : ℕ} [NeZero N] {R : ℝ} (h : IsGoodUpTo K Rstar ε g lam N R)
    (hc : K'.c = K.c) (hC : K.C ≤ K'.C) (hCk : ∀ k, K.Ck k ≤ K'.Ck k) (hg : ∀ r ∈ Set.Icc Rstar R, 0 ≤ runningCoupling ε g (criticalMass ε g) r) (hR : 0 < Rstar) :
    IsGoodUpTo K' Rstar ε g lam N R := by
  have amp : ∀ r ∈ Set.Icc Rstar R, ∀ (f : TorusField N) x, 0 ≤ 1 + torusSourceAmplitude N ε r x f := fun r hr f x =>
    add_nonneg zero_le_one (amplitudeFrom_nonneg (hR.trans_le hr.1) fun _ => norm_nonneg _)
  refine ⟨h.ferroParam, h.criticalMass_lt, h.Rstar_le, h.le_side, by rw [hc]; exact h.covariance, by rw [hc]; exact h.fourthCumulant,
    fun r hr f x k => (h.source_first r hr f x k).trans ?_, fun r hr f x k => (h.source_second r hr f x k).trans ?_, fun ℓ hℓ => (h.infrared ℓ hℓ).trans ?_⟩
  · have := hg r hr; have := amp r hr f x; have := (hR.trans_le hr.1).le; have := hCk k
    gcongr
  · have := hg r hr; have := amp r hr f x; have := (hR.trans_le hr.1).le; have := hCk k
    gcongr
  · have : (0 : ℝ) ≤ ℓ := zero_le_one.trans hℓ
    gcongr

end Phi44Eps
