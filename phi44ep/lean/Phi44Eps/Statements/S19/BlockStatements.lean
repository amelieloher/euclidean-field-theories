module

public import Phi44Eps.Defs.S19.Block
public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Mathlib.Probability.HasLaw

/-!
# Section 19: one block and all blocks (paper, lines 8187–8195, 8350–8447, 8537–8577)

* `GaussianReduction.Stmt`: Lemma 19.6 (`l.upper.gauss`).
* `SecondOrderVariance.Stmt`: Lemma 19.7 (`l.upper.chaos`).
* `BlockVariance.Stmt`: Proposition 19.4 (`p.upper.block`).
* `TransportedMoment.Stmt`: Lemma 19.8 (`l.upper.moment`), with the definitions of the chain of blocks, `UpperChain`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps

/-- `(k̃(t))_{t ≥ 0}` is the stationary centred Gaussian process of e.upper.eta (line 8354): "`E[k̃(t')(x) k̃(t)(y)] = (e^{-|t-t'|𝒮} D_{r,R} 𝒮⁻¹)(x-y)`". -/
structure UpperBlock.IsComparisonField (B : UpperBlock) {Ω : Type*} [MeasurableSpace Ω] (kt : ℝ≥0 → Ω → B.Fld) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (kt t)
  gaussian : IsGaussianProcess (fun (p : ℝ≥0 × TorusSite B.N) ω => kt p.1 ω p.2) P
  mean_zero : ∀ t x, ∫ ω, kt t ω x ∂P = 0
  covariance : ∀ (t t' : ℝ≥0) (x y : TorusSite B.N),
    ∫ ω, kt t' ω x * kt t ω y ∂P = (NormedSpace.exp (-|(t : ℝ) - t'| • B.S) * (B.D * B.S⁻¹)) x y

/-- **Lemma 19.6, Reduction to a Gaussian field** (`l.upper.gauss`, line 8350). Paper: "On a suitable probability space there are `h_r`, with its law given `h_R = h`, and a stationary centred Gaussian process `(k̃(t))_{t≥0}` in `ℝ^{𝕋_n}` with
`E[k̃(t')(x) k̃(t)(y)] = (e^{-|t-t'|𝒮} D_{r,R} 𝒮⁻¹)(x-y)`, and there is a vector `ū ∈ ℝ^{𝕋_n}` that is not random, such that `‖u' - ū + Ψ‖₂ ≤ Cε^{21/20} ‖v‖_h` for `Ψ = Y(0) + (1-𝒮) ∫₀^∞ e^{-t𝒮} E[Y(t) | k̃(0)] dt`,
`Y(t) = 𝒬₂(h̄+k̃(t))v̄ - E[𝒬₂(h̄+k̃(t))v̄]`."

Form.
* The setting is that of Proposition 19.4, for every source `h`, every transport `J` for `h` and every `v`. The proof does not use that `n` is large.
* `Ψ` is the function `B.Ψ h v` of `k̃(0)`, in which the conditional mean is the explicit function `B.Ymean h v t` of `k̃(0)`; the last clause says that this is the conditional mean of `Y(t)`, for every `t ≥ 0`. So the integral over `t` does not depend on
  versions of conditional means; it is asserted to converge.
* The bound is for the squares. `‖f‖₂²` is the mean of `|f|²` (line 8324), now on the new probability space, and is asserted to be finite. -/
def GaussianReduction.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ForBlocks T Rstar ε fun B =>
    ∀ (h : B.Fld) (J : B.Fld → B.Mat), B.IsTransport h J → ∀ v : B.Fld,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (hr : Ω → B.Fld) (kt : ℝ≥0 → Ω → B.Fld) (ubar : B.Fld),
        IsProbabilityMeasure P ∧ HasLaw hr (B.obs h) P ∧ B.IsComparisonField kt P ∧
        Integrable (fun ω => sqNorm (B.u' J v (hr ω) - ubar + B.Ψ h v (kt 0 ω))) P ∧
        ∫ ω, sqNorm (B.u' J v (hr ω) - ubar + B.Ψ h v (kt 0 ω)) ∂P ≤ (C * ε ^ (21 / 20 : ℝ)) ^ 2 * B.normSq h v ∧
        (∀ q, IntegrableOn (fun t : ℝ => NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t q) (Set.Ioi 0)) ∧
        ∀ (t : ℝ≥0) (x : TorusSite B.N), Integrable (fun ω => B.Y h v (kt t ω) x) P ∧
          P[fun ω => B.Y h v (kt t ω) x | MeasurableSpace.comap (kt 0) inferInstance] =ᵐ[P] fun ω => B.Ymean h v t (kt 0 ω) x

/-- **Lemma 19.7, The variance to second order** (`l.upper.chaos`, line 8437). Paper: "If `n` is sufficiently large, depending on `ε`, `r` and `R`, then `E[|Ψ|²] ≤ γ₂Kε² |v̄|² + Cε² ‖v‖_h²`."

Form. `Ψ` is a function of `k̃(0)`, which has the law `B.gauss`; so the mean is an integral over this Gaussian law, and the statement does not mention the probability space of Lemma 19.6. The bound on `n` does not depend on `g`, `λ`, `h` and `v`. -/
def SecondOrderVariance.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ForLargeBlocks T Rstar ε fun B => ∀ h v : B.Fld,
    Integrable (fun q => sqNorm (B.Ψ h v q)) B.gauss ∧
    ∫ q, sqNorm (B.Ψ h v q) ∂B.gauss ≤ gammaTwo * B.K * ε ^ 2 * sqNorm (B.vbar v) + C * ε ^ 2 * B.normSq h v

/-- **Proposition 19.4, One block** (`p.upper.block`, line 8187). Paper: "Let `R_g ≤ r < R = re^K ≤ R₀` with `1 ≤ K ≤ (1/16) log(1/ε)`, and let `n` be sufficiently large, depending on `ε`, `r` and `R`. For every source `h` and every `v : 𝕋_n → ℝ` the vectors in
(e.upper.uv) satisfy `E[|u'-u|² | h_R = h] ≤ γ₂Kε² |u|² + Cε² ‖v‖_h²`."

Form. For every transport `J` for the source `h`. The mean is over the law `B.obs h` of `h_r` given `h_R = h`, and is asserted to be finite. The torus has to be good up to `R` only. The bound on `n` does not depend on `g`, `λ`, `h`, `v`. -/
def BlockVariance.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ForLargeBlocks T Rstar ε fun B =>
    ∀ (h : B.Fld) (J : B.Fld → B.Mat), B.IsTransport h J → ∀ v : B.Fld,
      Integrable (fun k => sqNorm (B.u' J v k - B.u h v)) (B.obs h) ∧
      ∫ k, sqNorm (B.u' J v k - B.u h v) ∂B.obs h ≤ gammaTwo * B.K * ε ^ 2 * sqNorm (B.u h v) + C * ε ^ 2 * B.normSq h v

/-! ### All blocks -/

/-- The data of the chain of blocks (lines 8541–8546): `M` blocks between `R₀` and `R_g`, on the torus of side `N`. (The paper writes `N` for the number of blocks and `n` for the side.) -/
structure UpperChain where
  /-- The parameter `ε`. -/
  ε : ℝ
  /-- The coupling. -/
  g : ℝ≥0∞
  /-- The mass `λ`. -/
  lam : ℝ
  /-- The side of the torus. -/
  N : ℕ
  [neZero : NeZero N]
  /-- The length `R_g`, the last one. -/
  Rg : ℝ
  /-- The length `R₀`, the first one. -/
  R₀ : ℝ
  /-- The number of blocks. -/
  M : ℕ

attribute [instance] UpperChain.neZero

namespace UpperChain

variable (X : UpperChain)

/-- `K = M⁻¹ log(R₀/R_g)` (line 8541). -/
def K : ℝ := (X.M : ℝ)⁻¹ * Real.log (X.R₀ / X.Rg)

/-- `R_j = R₀ e^{-jK}` (line 8541). -/
def len (j : ℕ) : ℝ := X.R₀ * Real.exp (-(j * X.K))

/-- The block `[R_{j+1}, R_j]`. -/
def block (j : ℕ) : UpperBlock := { ε := X.ε, g := X.g, lam := X.lam, N := X.N, r := X.len (j + 1), R := X.len j }

/-- The vectors `v₀` = zero wave, `v_{j+1} = ρ 𝒥v_j(h_{R_{j+1}})` (e.upper.chain, line 8543), as functions of the observations `p j = h_{R_j}`. `J j h k` is the transport `𝒥` of the block `[R_{j+1},R_j]` for the source `h`, at `k`. -/
def vec (J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat) (p : ℕ → TorusField X.N) : ℕ → TorusField X.N
  | 0 => zeroWave X.N
  | j + 1 => (X.block j).v' (J j (p j)) (vec J p j) (p (j + 1))

/-- `R_M = R_g`. -/
theorem len_last (hM : X.M ≠ 0) (h0 : 0 < X.R₀) (hg : 0 < X.Rg) : X.len X.M = X.Rg := by
  have : (X.M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [len, K, mul_inv_cancel_left₀ this, Real.exp_neg, Real.exp_log (div_pos h0 hg)]
  field_simp

end UpperChain

/-- "There is an integer `N ≥ 1` for which `K = N⁻¹ log(R₀/R_g)` lies between `(1/32) log(1/ε)` and `(1/16) log(1/ε)`" (line 8541), if `log(R₀/R_g) ≥ (1/16) log(1/ε)`. Here `a = log(R₀/R_g)` and `l = log(1/ε)`. -/
theorem exists_blockCount {a l : ℝ} (hl : 0 < l) (ha : 1 / 16 * l ≤ a) : ∃ M : ℕ, 1 ≤ M ∧ 1 / 32 * l ≤ (M : ℝ)⁻¹ * a ∧ (M : ℝ)⁻¹ * a ≤ 1 / 16 * l := by
  have h1 : 1 ≤ 16 * a / l := by rw [le_div_iff₀ hl]; linarith
  have h2 : 1 ≤ ⌈16 * a / l⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have h3 : (0 : ℝ) < ⌈16 * a / l⌉₊ := by exact_mod_cast h2
  have h4 : (⌈16 * a / l⌉₊ : ℝ) < 16 * a / l + 1 := Nat.ceil_lt_add_one (by linarith)
  have h5 : 16 * a / l ≤ ⌈16 * a / l⌉₊ := Nat.le_ceil _
  have h6 : 16 * a / l * l = 16 * a := div_mul_cancel₀ _ hl.ne'
  refine ⟨_, h2, ?_, ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ h3]
    nlinarith
  · rw [inv_mul_eq_div, div_le_iff₀ h3]
    nlinarith

/-- **Lemma 19.8, Second moment of the transported vector** (`l.upper.moment`, line 8548). Paper: "There is an absolute constant `C` such that, if `𝕋_n` is good up to `R₀` and `n` is sufficiently large, depending on `ε`, `R_g` and `R₀`,
`E[|v_N|²] ≤ C (R₀/R_g)^{γ₊}`, `γ₊ = γ₂ε² + Cε²/log(1/ε)`." Lines 8541–8546: "Let `log(R₀/R_g) ≥ (1/16) log(1/ε)`. There is an integer `N ≥ 1` for which `K = N⁻¹ log(R₀/R_g)` lies between `(1/32) log(1/ε)` and `(1/16) log(1/ε)`. […] Starting from the zero wave `v₀`, let
`v_{j+1} = ρ 𝒥v_j(h_{R_{j+1}})` […], where `𝒥` belongs to the block `[R_{j+1},R_j]` and to the source `h_{R_j}`."

Form.
* The number of blocks is `M`, and the statement holds for every `M` for which `K` lies between the two bounds; `exists_blockCount` gives one.
* `φ`, `H` are the field and the observations of the torus without cutoff (e.obs), on any probability space: a chain with the base `(∞,0)`. The mean is over all observations.
* It holds for every family `J` of transports that are continuous in the source and the observation, as Lemma 19.3 gives them; continuity makes `v_M` measurable. The mean is asserted to be finite.
* `n₀` is chosen after `ε`, `R_g` and `R₀` and does not depend on `g`, except through `R_g`, nor on `λ`. -/
def TransportedMoment.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ∀ Rg R₀ : ℝ, ∃ n₀ : ℕ, ∀ X : UpperChain, X.ε = ε → X.Rg = Rg → X.R₀ = R₀ → n₀ ≤ X.N →
    X.g < ⊤ → Rg = lateLength Rstar ε X.g → IsGoodUpTo T Rstar ε X.g X.lam X.N R₀ →
    1 ≤ X.M → 1 / 32 * Real.log (1 / ε) ≤ X.K → X.K ≤ 1 / 16 * Real.log (1 / ε) →
    ∀ J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat,
      (∀ j < X.M, Continuous (fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) ∧ ∀ h, (X.block j).IsTransport h (J j h)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField X.N) (H : ℝ → Ω → TorusField X.N), IsTorusChain X.N ε X.g X.lam ⊤ 0 φ H P →
        Integrable (fun ω => sqNorm (X.vec J (fun j => H (X.len j) ω) X.M)) P ∧
        ∫ ω, sqNorm (X.vec J (fun j => H (X.len j) ω) X.M) ∂P ≤ C * (R₀ / Rg) ^ (gammaTwo * ε ^ 2 + C * ε ^ 2 / Real.log (1 / ε))

end Phi44Eps
