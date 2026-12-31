module

public import Phi44Eps.Statements.S20.DerivativeStatements

/-!
# Section 20.3: Propositions 20.1 and 20.4 (paper, lines 8602–8615, 8754–8783, 9271–9335)

**Proposition 20.4.** `LowerBlockStep.Stmt` is the proposition. The constants are chosen in the order `C₁`, `C₂`, `c_Ξ`, `c`, `ε_*`, and then the side of the torus (line 8785); each one of `C₁`, `C₂`, `1/c_Ξ` may be any sufficiently large number. This is
stronger than "there are constants", and it is used: in the proof of Proposition 20.1 the function `F_0 = 0` is admissible because `C₁` is large (line 8769).

`LowerBlockStep.partEnergy`, `partWeight`, `partSlow`, `partSpread`, `partAdded` are the five bounds, which Steps 2 to 5 of the proof (lines 9281–9335) and its first sentence prove separately, each with the constants that it needs. The proposition
follows from them with `C₁ ≥ 2C`, `C₂ ≥ 2C' + 1`, and from the claim of `BlockIdentity.Stmt` that `F⁺` is in the class of functions that are differentiated twice.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-- The statement `P` holds for every block with the given `c_Ξ` if `ε` is small, the torus is good up to `R` and `R_g ≤ r_{K-1} < r_{-1} ≤ R`, and the side of the torus is sufficiently large, depending on `ε`, `g` and `R` (line 8756). -/
def ForBlocksWith (S : StaticConstants) (G : GoodTorusConstants) (cΞ : ℝ) (P : LowerBlock → Prop) : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (R : ℝ), ∃ n₀ : ℕ, ∀ B : LowerBlock, B.ε = ε → B.g = g → B.cΞ = cΞ → n₀ ≤ B.N → B.Setting S G εstar R → P B

theorem ForBlocksWith.and {S : StaticConstants} {G : GoodTorusConstants} {cΞ : ℝ} {P Q : LowerBlock → Prop} (hP : ForBlocksWith S G cΞ P) (hQ : ForBlocksWith S G cΞ Q) :
    ForBlocksWith S G cΞ fun B => P B ∧ Q B := by
  obtain ⟨e, he, h⟩ := hP
  obtain ⟨e', he', h'⟩ := hQ
  refine ⟨min e e', lt_min he he', fun ε g R => ?_⟩
  obtain ⟨n, h⟩ := h ε g R
  obtain ⟨n', h'⟩ := h' ε g R
  exact ⟨max n n', fun B h1 h2 h3 h4 hS => ⟨h B h1 h2 h3 ((le_max_left _ _).trans h4) (hS.mono (min_le_left _ _)),
    h' B h1 h2 h3 ((le_max_right _ _).trans h4) (hS.mono (min_le_right _ _))⟩⟩

/-- A lemma of the section, applied with one `c_Ξ`. -/
theorem ForLargeLowerBlocks.with {S : StaticConstants} {G : GoodTorusConstants} {P : ℝ → LowerBlock → Prop} (h : ForLargeLowerBlocks S G P) :
    ∃ C : ℝ, 0 < C ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ForBlocksWith S G cΞ (P C) := h

/-! ### Proposition 20.4 -/

/-- **Proposition 20.4, One block** (`p.lower.block`, line 8754). Paper: "There are absolute constants `C₁, C₂, c_Ξ, c > 0` such that the following holds if `ε` is sufficiently small. Let `0 < g < ∞` and `R_g ≤ r_{K-1} < r_{-1} ≤ R`, and consider a
torus that is good up to `R` and whose side is sufficiently large, depending on `ε`, `g` and `R`. If `F` is admissible with the bound `𝒩`, then `F⁺` is admissible with the bound `𝒩⁺ := (1 - γ₂ε²K + ε^{2+c}K) 𝒩`, and the second moment of the function
`∑ₓ w̄(x)(ψ(x) - ψ̄(x))` is at most `ε r_0^α 𝒩`."

Form. The constants: module docstring. `F` is a function of `h_{-1}` (level `-1`), and `F⁺ = B.next F` a function of `h_{K-1}` (level `K-1`). The least side of the torus does not depend on `r_0` or `λ`. The second moment is taken on every chain without
cutoff, and it is finite (asserted). -/
def LowerBlockStep.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ᶠ C₁ in atTop, ∀ᶠ C₂ in atTop, ∀ᶠ cΞ in 𝓝[>] (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ForBlocksWith S G cΞ fun B =>
    ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
      B.IsAdmissible C₁ C₂ B.last (B.next F) (B.nextBound c 𝒩) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
        Integrable (fun ω => B.added F (B.path H ω) ^ 2) P ∧ ∫ ω, B.added F (B.path H ω) ^ 2 ∂P ≤ B.ε * B.r₀ ^ B.α * 𝒩

/-- **Proposition 20.4, the energy** (`p.lower.block`, Step 2, line 9281): the first bound of Definition 20.3 for `F⁺`, "This is the first bound, with `𝒩⁺` as in (e.lower.Nplus)". For all `C₁`, `C₂` and all small `c_Ξ`. -/
def LowerBlockStep.partEnergy.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ C₂ : ℝ, ∀ᶠ cΞ in 𝓝[>] (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ForBlocksWith S G cΞ fun B =>
    ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
      ∫ k, sqNorm (B.tilde B.last (B.next F) k) ∂B.obsLaw B.last ≤ B.nextBound c 𝒩

/-- **Proposition 20.4, the weighted energy** (`p.lower.block`, Step 3, line 9295). Paper: "So `‖𝒲‖_*² ≤ C𝒩 ≤ C₁𝒩⁺`, if `C₁` is large and then `ε` is small. This is the second bound." The constant `C` does not depend on `C₁`; so `C₁` can be chosen after
it. -/
def LowerBlockStep.partWeight.Stmt : Prop :=
  ForLowerConstants fun S G => ∃ C : ℝ, 0 < C ∧ ∀ C₁ C₂ : ℝ, ∀ᶠ cΞ in 𝓝[>] (0 : ℝ), ForBlocksWith S G cΞ fun B =>
    ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
      ∫ k, ∑ x, B.ρ B.last k x * B.tilde B.last (B.next F) k x ^ 2 ∂B.obsLaw B.last ≤ C * 𝒩

/-- **Proposition 20.4, the slow variation** (`p.lower.block`, Step 4, line 9307). Paper: "So `r_K ‖∇𝒲‖ ≤ Ξ^{C'} ε 𝒩^{1/2}`. The exponent `C'` does not depend on `C₂`, because the bounds used here depend on `C₂` only through `Ξ^{C₂}ε² ≤ 1`. With
`C₂ := 2C' + 1` this is the third bound for small `ε`." -/
def LowerBlockStep.partSlow.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ForBlocksWith S G cΞ fun B =>
    ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput C₁ F 𝒩 →
      B.len B.K ^ 2 * ∫ k, B.sqGrad (B.tilde B.last (B.next F) k) ∂B.obsLaw B.last ≤ B.Ξ ^ (2 * C') * B.ε ^ 2 * 𝒩

/-- **Proposition 20.4, the dependence on the field** (`p.lower.block`, Step 5, line 9313). Paper: "For small `ε` this proves `[∂𝒲]_{K-1}² ≤ ½ d_{K-1} 𝒩 ≤ d_{K-1} 𝒩⁺`": the fourth bound of Definition 20.3 for `F⁺`, with the factor `½`. -/
def LowerBlockStep.partSpread.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ C₂ : ℝ, ∀ᶠ cΞ in 𝓝[>] (0 : ℝ), ForBlocksWith S G cΞ fun B =>
    ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
      ∫ k, ∑ x, ∑ y, (1 + torusNorm (x - y) / B.len B.last) * B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x) k y ^ 2 ∂B.obsLaw B.last ≤ 1 / 2 * B.d B.last * 𝒩

/-- **Proposition 20.4, the function that is added** (`p.lower.block`, line 9272). Paper: "The last claim follows from Lemma 20.13 with `a = w̄` and (e.lower.weights)." -/
def LowerBlockStep.partAdded.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ C₂ : ℝ, ∀ᶠ cΞ in 𝓝[>] (0 : ℝ), ForBlocksWith S G cΞ fun B =>
    ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
        Integrable (fun ω => B.added F (B.path H ω) ^ 2) P ∧ ∫ ω, B.added F (B.path H ω) ^ 2 ∂P ≤ B.ε * B.r₀ ^ B.α * 𝒩

/-! ### Proposition 20.1 -/

/-- **Proposition 20.1, Lower bound for the exponent** (`p.lower`, line 8607), the first sentence. Paper: "There are absolute constants `c > 0` and `C < ∞` such that, for `0 < ε < ε_*`, every `0 < g < ∞` and `γ' := γ₂ε² - Cε^{2+c}`,
`log a(κ) ≥ γ' log L(κ) - C_{g,ε}` for all sufficiently small `κ > 0`."

Form. For every solution of the critical dynamics; `C_{g,ε}` does not depend on it. `invMobility φ P κ` is `a(κ)` and `relaxLength ε φ P κ` is `L(κ)`; `HasMobility` says that they are the paper's numbers (Theorem F). `γ₂` is the number of Theorem H. "For
all sufficiently small `κ`" is `∀ᶠ κ in 𝓝[>] 0`, the threshold may depend on everything. `ε₁` stands for `ε_*`. -/
def ExponentLowerBound.partBound.Stmt : Prop :=
  ∃ c C ε₁ : ℝ, 0 < c ∧ 0 < ε₁ ∧ ∀ ε ∈ Set.Ioo 0 ε₁, ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∃ Cgε : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      (∀ κ : ℝ, 0 < κ → HasMobility φ P κ) ∧
      ∀ᶠ κ in 𝓝[>] (0 : ℝ), (gammaTwo * ε ^ 2 - C * ε ^ (2 + c)) * Real.log (relaxLength ε φ P κ) - Cgε ≤ Real.log (invMobility φ P κ)

/-- **Proposition 20.1, Lower bound for the exponent** (`p.lower`, line 8607), the second sentence. Paper: "Hence the exponent of Theorem G satisfies `γ(ε) ≥ γ₂ε² - Cε^{2+c}`."

Form. `γ(ε)` is the number `mobilityExponent ε` of Theorem G, with `MobilityExponentWellDefined ε`. This sentence uses Theorem G, the first one does not. -/
def ExponentLowerBound.partExponent.Stmt : Prop :=
  ∃ c C ε₁ : ℝ, 0 < c ∧ 0 < ε₁ ∧ ∀ ε ∈ Set.Ioo 0 ε₁, MobilityExponentWellDefined ε ∧ gammaTwo * ε ^ 2 - C * ε ^ (2 + c) ≤ mobilityExponent ε

end Phi44Eps
