module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.StepObjectsZ4
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The kernels of one step: the bounds (e.decrease) and (e.fourth2) (paper lines 1801–1810)

An intermediate statement (rule 1): the displayed bounds after `e.beta` are proved in the text ("By (e.refcov), (e.refgamma)
and (e.profile)…", line 1801) and used without a number by Theorem 8.10 (line 2063: `|𝗉_{m+1}(𝒮_m)| ≤ C`), by
Proposition 8.12 (`p.coef`, lines 2156, 2170) and by Lemma 11.6 (`l.qdiff`, line 3666).

* `StepKernels.Stmt`: on the torus.
* `StepKernels.onZ4.Stmt`: (e.decrease) on `ℤ⁴`, also at mass zero, which Steps 3–5 of the proof of Proposition 8.12 use
  (lines 2148, 2156, 2170: "On `ℤ⁴` at mass zero … By (e.decrease), `|𝒞_j(x,y)| ≤ Cℓ_j⁻²`").
-/

@[expose] public section

open Filter Topology

namespace Phi44

/-- **(e.decrease) and (e.fourth2)** (paper lines 1801–1810).

Paper: *By (e.refcov), (e.refgamma) and (e.profile), `|𝒞_j(x,y)| ≤ Cℓ_j⁻²` for `j ∈ {m, m+1}`, and, first for `k = 1` and then
for `k = 2, 3`, (e.decrease) `|D^{(k)}_m(x,y)| ≤ Cℓ_m^{-2k} e^{-c|x-y|/ℓ_{m+1}}`. So (e.fourth2) `|N_m| + |P_{m+1}| ≤ C⟦1⟧_{2ϱ'}`
and `|𝒮_m| ≤ C⟦1⟧_{2ϱ'}`.*

Lean form.
* The chain at `ν ∈ [1/2, 2]` and the mass `t` at level `m` (side `b N'`) with `t ≤ b⁻²` (so that the mass `b²t` at level
  `m + 1` is at most one, as Proposition 7.1 requires) and `t(L/ℓ_m)² ≥ 1` (for e.refcov); in the paper `t = t_m` of a stop
  with `m < n`, which satisfies both.
* `c` and `C` come after `b`, as Section 8 allows (line 1655: "`c` and `C` may depend on all of these except `g`"). An absolute
  `C` is false for `N_m`: by `e.beta` its total is `-6β_m P̄_{m+1}/ν²`, and `β_m` is near `9 log b/(8π²)`, while
  `|N_m| ≤ C⟦1⟧_{2ϱ'}` bounds the total by `C(ϱ')·C`. The rate `ϱ'` is fixed before `b` and small.
* The kernels `𝒞_j`, `D^{(k)}_m` live on the level zero; `𝒞_m` on its own copy of it (side `b^(m-0) (b N')`). The sum
  `|N_m| + |P_{m+1}|` is read entry by entry.
* The covariances at both levels are positive definite, so the inverses in these kernels are true inverses. -/
def StepKernels.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    ∀ t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹, 1 ≤ t * ((b * N' : ℕ) : ℝ) ^ 2 →
      (refCov b m (b * N') ν t).PosDef ∧ (refCov b (m + 1) N' ν ((b : ℝ) ^ 2 * t)).PosDef ∧
      (∀ x y, |levelZeroCov b m (b * N') ν t x y| ≤ C * (((b : ℝ) ^ m) ^ 2)⁻¹) ∧
      (∀ x y, |levelZeroCov b (m + 1) N' ν ((b : ℝ) ^ 2 * t) x y| ≤ C * (((b : ℝ) ^ (m + 1)) ^ 2)⁻¹) ∧
      (∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ x y, |stepDecrease b m N' ν t k x y| ≤
        C * (((b : ℝ) ^ m) ^ (2 * k))⁻¹ * Real.exp (-c * torusDist x y / (b : ℝ) ^ (m + 1))) ∧
      (∀ xs, |stepN b m N' ν t xs| + |quarticProfile b (m + 1) N' ν ((b : ℝ) ^ 2 * t) xs| ≤
        C * env (2 * ϱ') 1 xs) ∧
      ∀ x y, |stepS b m N' ν t x y| ≤ C * env (2 * ϱ') 1 ![x, y]

/-- **(e.decrease) on `ℤ⁴`** (paper lines 1667, 1801–1805; used at 2082–2104).

Paper: *Propositions 7.1 and 7.2 hold there [on `ℤ⁴`, `t ≥ 0`] too* (line 1667), hence the bounds of line 1801 and (e.decrease),
with the same proof. Line 2104: *On `ℤ⁴` at mass zero, … By (e.decrease), `|𝒞_j(x, y)| ≤ Cℓ_j⁻²`*; line 2130: *By (e.reverse),
`D^{(1)}_m = J_{0,m}Γ_mJ_{0,m}*`*.

Lean form: as `StepKernels.Stmt`, for masses `t ∈ [0, b⁻²]` at level `m`, without the infrared condition (`L = ∞`); the distance
is `siteNorm (x - y)`. The integrability of the symbols at both levels and the summability of every `tsum` read are
conclusions. The first bound at `m + 1` gives `𝒞_{m+1}`; at `m` it gives `𝒞_m`. The identity
`D^{(1)}_m = J_{0,m}Γ_mJ_{0,m}*` is stated here because on `ℤ⁴` it is an identity between Fourier integrals (on the torus it is
matrix algebra from `ReferenceChain.Stmt` and `ReferenceChain.compose.Stmt`). -/
def StepKernels.onZ4.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹,
      ReferenceZ4Integrable b m ν t ∧ ReferenceZ4Integrable b (m + 1) ν ((b : ℝ) ^ 2 * t) ∧
      (∀ x y : Site,
        Summable (fun uv : Site × Site =>
          condMeanZ4 b 0 m ν t x uv.1 * refCovKernelZ4 b m ν t (uv.2 - uv.1) * condMeanZ4 b 0 m ν t y uv.2) ∧
        Summable (fun uv : Site × Site =>
          condMeanZ4 b 0 (m + 1) ν ((b : ℝ) ^ 2 * t) x uv.1 *
            refCovKernelZ4 b (m + 1) ν ((b : ℝ) ^ 2 * t) (uv.2 - uv.1) *
            condMeanZ4 b 0 (m + 1) ν ((b : ℝ) ^ 2 * t) y uv.2) ∧
        |levelZeroCovZ4 b m ν t x y| ≤ C * (((b : ℝ) ^ m) ^ 2)⁻¹ ∧
        |levelZeroCovZ4 b (m + 1) ν ((b : ℝ) ^ 2 * t) x y| ≤ C * (((b : ℝ) ^ (m + 1)) ^ 2)⁻¹) ∧
      (∀ x y : Site, HasSum (fun uv : Site × Site =>
          condMeanZ4 b 0 m ν t x uv.1 * refGammaZ4 b m ν t uv.1 uv.2 * condMeanZ4 b 0 m ν t y uv.2)
        (stepDecreaseZ4 b m ν t 1 x y)) ∧
      ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ x y : Site, |stepDecreaseZ4 b m ν t k x y| ≤
        C * (((b : ℝ) ^ m) ^ (2 * k))⁻¹ * Real.exp (-c * siteNorm (x - y) / (b : ℝ) ^ (m + 1))

end Phi44
