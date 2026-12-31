module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Defs.S17.Definitions

/-!
# Section 17.4: the sharp lower junction (paper, lines 7170–7273)

`κ/2` is good for `T`, `ℓ = ℓ_T(κ)`, `a = a_T(κ)`, `R = Λ^k ℓ = M.farLength J T κ`, `r' = (ℓR)^{1/2} = M.midLength J T κ` (e.junc.setting). That `R ≤ T` follows from `GoodRateBounds.Stmt`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-- **Convolutions and the weight** (e.junc.conv, line 7190; an auxiliary statement, used by 17.6, 17.7 and 17.8). Paper: "`𝒲_s[𝒦 * f] ≤ CΛ ‖𝒦‖² 𝒲_s[f]` for `ℓ ≤ s ≤ R`,
`𝒲_s[𝒦 * b] ≤ CΛ ‖𝒦‖² |b|_*²` for `4s₀ ≤ s ≤ R` and every fixed function `b`."

Form: for every base `(R,h)` with `ς_{R,x₀}(h) ≤ Λ` and `4s₀ ≤ R ≤ R_max`. In the first bound the paper uses `ℓ ≤ s` only through `log(R/s) ≤ Λ` (line 7188), which is the hypothesis here; with
`R = Λ^k ℓ` it holds for `s ≥ ℓ` if `k log Λ ≤ Λ`. -/
def WeightedConvolution.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (𝒦 : M.Fld), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 ≤ 𝒦 →
      (Real.log (R / s) ≤ J.Λ → ∀ f : M.Fld → M.Fld, M.weightedSq R h x₀ s (fun k => Matrix.circulant 𝒦 *ᵥ f k) ≤
        .ofReal (C * J.Λ * kernelNorm c₁ R 𝒦 ^ 2) * M.weightedSq R h x₀ s f) ∧
      ∀ b : M.Fld, M.weightedSq R h x₀ s (fun _ => Matrix.circulant 𝒦 *ᵥ b) ≤ .ofReal (C * J.Λ * kernelNorm c₁ R 𝒦 ^ 2 * starNormSq (c₁ / 8) R x₀ b)

/-- **Proposition 17.6(i), Sharp lower junction, response** (`p.junc.sharp`, line 7199). Paper: "Let `κ/2` be good for `T`, with the numbers in (e.junc.setting). Let `h` be a function on `𝕋_n` and
`x₀` a site with `ς_{R,x₀}(h) ≤ Λ`, and let `b = K_{r'}^{1/2} b̂` with `b̂ ≥ 0`. Then (i) `Γ_κ^{R,h}[b] ≤ C ℓ^α |b̂|_*²`."

Form: the bound is stated for the rates `κ₁ = κ` and `κ₁ = κ/2`, each with its own length `ℓ₁ = ℓ_T(κ₁)`, while `R`, `r'` are those of `κ`. The paper needs both in Step 4 of the proof of (iii):
"The proof is the same, with `ℓ` and `a` replaced by the length and the inverse mobility of `κ/2`, and with the same `R`, `r'` and `b`" (line 7217). -/
def SharpLowerJunction.partResponse.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T (κ / 2) → ∀ (h b' : M.Fld) (x₀ : TorusSite M.N), M.size (M.farLength J T κ) x₀ h ≤ J.Λ → 0 ≤ b' →
      let R := M.farLength J T κ
      let b := M.smooth (M.midLength J T κ) *ᵥ b'
      ∀ κ₁ ∈ ({κ, κ / 2} : Set ℝ), M.response (.ofReal R) h κ₁ b b ≤ C * M.length (.ofReal T) κ₁ ^ M.α * starNormSq (c₁ / 8) R x₀ b'

/-- **Proposition 17.6(ii), Sharp lower junction, gradient and flux** (`p.junc.sharp`, line 7204, e.junc.sharp). Paper: "(ii) For `ℓ ≤ s ≤ R` and every function `u = u(h_s)` on `𝕋_n`,
`|E_{R,h}[⟨u(h_s), K_s^{1/2}(E_{R,h}[∇U_b | h_s] - b/a)⟩]| ≤ Λ^C (ℓ/s)^{c₃} (|b̂|_*/a) 𝒲_s[u]^{1/2}`, and the same holds with `J_b` in place of `∇U_b`", with `c₃ = 1/400`.

Form: for both rates `κ₁ ∈ {κ, κ/2}`, as in (i); then `ℓ`, `a` are those of `κ₁`, and `R`, `r'` those of `κ`. The exponent `C` depends neither on `k` nor on `Λ`. `u` is measurable, and `𝒲_s[u]` may be
infinite; if it is finite, the pairing is asserted to be integrable. `V` is `∇U_b` or `J_b`. -/
def SharpLowerJunction.partGradient.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T (κ / 2) → ∀ (h b' : M.Fld) (x₀ : TorusSite M.N), M.size (M.farLength J T κ) x₀ h ≤ J.Λ → 0 ≤ b' →
      let R := M.farLength J T κ
      let b := M.smooth (M.midLength J T κ) *ᵥ b'
      ∀ κ₁ ∈ ({κ, κ / 2} : Set ℝ), ∀ s ∈ Set.Icc (M.length (.ofReal T) κ₁) R, ∀ u : M.Fld → M.Fld, Measurable u →
        ∀ V ∈ ({M.slowGrad (.ofReal R) h κ₁ b, M.flux (.ofReal R) h κ₁ b} : Set (M.Fld → M.Fld)),
          let q : M.Fld → ℝ := fun k => u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s V k - (M.invMob (.ofReal T) κ₁)⁻¹ • b))
          (M.weightedSq R h x₀ s u < ⊤ → Integrable q (M.obsLaw s (.ofReal R) h)) ∧
          .ofReal |∫ k, q k ∂M.obsLaw s (.ofReal R) h| ≤
            .ofReal (J.Λ ^ C * (M.length (.ofReal T) κ₁ / s) ^ junctionC₃ * √(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ₁) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ)

/-- **Proposition 17.6(iii), Sharp lower junction, fast part** (`p.junc.sharp`, line 7211). Paper: "(iii) `E_{R,h}[Y_b²] ≤ Λ^{C-c₃k/2} ℓ^α |b̂|_*²`."

Form: the exponent `C` depends neither on `k` nor on `Λ`; the dependence on `k` is written out. The mean is asserted to be finite. -/
def SharpLowerJunction.partFast.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T (κ / 2) → ∀ (h b' : M.Fld) (x₀ : TorusSite M.N), M.size (M.farLength J T κ) x₀ h ≤ J.Λ → 0 ≤ b' →
      let R := M.farLength J T κ
      let Y : M.Fld → ℝ := M.fast (.ofReal R) h κ (M.smooth (M.midLength J T κ) *ᵥ b')
      Integrable (fun η => Y η ^ 2) (M.etaLaw (.ofReal R) h) ∧
      ∫ η, Y η ^ 2 ∂M.etaLaw (.ofReal R) h ≤ J.Λ ^ (C - junctionC₃ * J.k / 2) * M.length (.ofReal T) κ ^ M.α * starNormSq (c₁ / 8) R x₀ b'

end Phi44Eps
