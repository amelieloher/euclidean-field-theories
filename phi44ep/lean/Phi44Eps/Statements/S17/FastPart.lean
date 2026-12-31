module

public import Phi44Eps.Defs.S17.Definitions

/-!
# Sections 17.5 and 17.6: the fast part at long lengths, and one cell of the upper junction (paper, lines 7275–7478)

The derivative of a mean `E_{s,h'}[F]` in `h'` is `M.meanGrad (.ofReal s) F h'`, a vector of derivatives; the statements assert that the mean is differentiable.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-- **Near sites** (e.junc.near, line 7282; an auxiliary statement, used by 17.7 and 17.8). Paper: "At the sites with `|x-x₀| ≤ l_s R` the weight in `𝒲_s` is at most `C l_s⁹ ς_{s,x₀}(h_s)`. […] Let
`f = f(h_s)` satisfy `|f(h')|² ≤ C s^α E_{s,h'}[F²]` for a random variable `F` and every `h'`. […] these sites contribute to `𝒲_s[f]` at most
`C l_s⁹ s^α (Λ² E_{R,h}[F²] + e^{-Λ} ‖F‖²_{L⁴(R,h)})`", for `4s₀ ≤ s ≤ R` and `ς_{R,x₀}(h) ≤ Λ`. Here `l_s = C(Λ + log(R/s))` (line 7278).

Form: `F` is a function of one observation `h_t`, `s₀ ≤ t ≤ s`. The paper uses `F = Y_b` (`t = s₀`) and `F = f_{s/e}(h_{s/e})` (`t = s/e`). `C₁ > 0` is the constant of `l_s` and `C₂` that of the
hypothesis; `C` depends on them. Means of nonnegative functions are lower integrals. -/
def NearSites.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ (R s t : ℝ) (h : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.s₀ ≤ t → t ≤ s → M.size R x₀ h ≤ J.Λ →
      ∀ (F : M.Fld → ℝ) (f : M.Fld → M.Fld), Measurable F → Measurable f →
        (∀ k, .ofReal (sqNorm (f k)) ≤ .ofReal (C₂ * s ^ M.α) * ∫⁻ k', .ofReal (F k' ^ 2) ∂M.obsLaw t (.ofReal s) k) →
        M.weightedSqOn {x | torusNorm (x - x₀) ≤ cutRadius C₁ J.Λ R s * R} R h x₀ s f ≤
          .ofReal (C * cutRadius C₁ J.Λ R s ^ 9 * s ^ M.α) *
            (.ofReal (J.Λ ^ 2) * ∫⁻ k, .ofReal (F k ^ 2) ∂M.obsLaw t (.ofReal R) h +
              .ofReal (Real.exp (-J.Λ)) * (∫⁻ k, .ofReal (F k ^ 4) ∂M.obsLaw t (.ofReal R) h) ^ (1 / 2 : ℝ))

/-- **Far sites** (e.junc.faraway, line 7290; an auxiliary statement, used by 17.7 and 17.8). Paper: "Let `f = K_s^{1/2} ∂E_{s,h_s}[Y_b]` with `4s₀ ≤ s ≤ R`. […] the sites with `|x-x₀| > l_s R`
contribute to `𝒲_s[f]` at most `[…] e^{-2Λ} (s/R) R^{2α} |b|_*²`", for `b ≥ 0`.

Form: "a large absolute `C`" in `l_s = C(Λ + log(R/s))` is `∀ᶠ C₁`. The rate satisfies `0 < κ ≤ θ`, as in Lemma 16.11, which the proof uses. -/
def FarSites.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∀ᶠ C₁ in atTop, ForJunctionSettings K fun J M Rmax =>
    ∀ (R s κ : ℝ) (h b : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 < κ → κ ≤ M.θ → 0 ≤ b →
      M.weightedSqOn {x | cutRadius C₁ J.Λ R s * R < torusNorm (x - x₀)} R h x₀ s
          (fun k => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) k) ≤
        .ofReal (Real.exp (-2 * J.Λ) * (s / R) * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b)

/-- **Lemma 17.7, The fast part at long lengths** (`l.junc.slow`, line 7304). Paper: "In the setting of Proposition 17.6, for `r_* ≤ s ≤ R` and with `c₄ = c₃²/4`,
`𝒲_s[K_s^{1/2} ∂f_s(h_s)] ≤ Λ^{C-c₄k} ℓ^{2α} |b̂|_*²`", where `f_s(h') = E_{s,h'}[Y_b] - ℓ^α ⟨b, h' - h - D_{s,R} m_s(h')⟩` (line 7296).

Form: the exponent `C` depends neither on `k` nor on `Λ`. `f_s` is asserted to be differentiable, so `∂f_s` is its gradient. -/
def FastPartAtLongLengths.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T (κ / 2) → ∀ (h b' : M.Fld) (x₀ : TorusSite M.N), M.size (M.farLength J T κ) x₀ h ≤ J.Λ → 0 ≤ b' →
      let R := M.farLength J T κ
      let b := M.smooth (M.midLength J T κ) *ᵥ b'
      ∀ s ∈ Set.Icc (M.slowLength J T κ) R,
        Differentiable ℝ (M.fastMinusNoise T R h κ s b) ∧
        M.weightedSq R h x₀ s (fun k => M.smooth s *ᵥ spinGradient (M.fastMinusNoise T R h κ s b) k) ≤
          .ofReal (J.Λ ^ (C - junctionC₄ * J.k) * M.length (.ofReal T) κ ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b')

/-- **The remainder in one cell** (e.junc.cell, line 7422; an intermediate statement of the proof of Proposition 17.8, Steps 3 and 4). Paper: "it is enough to show for one cell that
`𝒲_s[K_s^{1/2} ∂F'_s(h_s)] ≤ Λ⁻⁵ min{1, s/r_*}^{1/2} R^{2α} |u|²`, where `x₀ = x_𝖰` and `u` is supported in `𝖰`", for `4s₀ ≤ s ≤ R` and `F'_s(h') = E_{s,h'}[F']`, `F' = F_u - ℓ^{-α} Y_b`.

Form: a cell of diameter at most `R` with the site `x_𝖰` lies in the ball of radius `R` around `x_𝖰`; the bound is stated for every `u ≥ 0` with support in this ball. `F'_s` is asserted to be
differentiable. -/
def UpperJunctionCell.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T (κ / 2) → ∀ (h u : M.Fld) (x₀ : TorusSite M.N), M.size (M.farLength J T κ) x₀ h ≤ J.Λ → 0 ≤ u →
      (∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ M.farLength J T κ) →
      let R := M.farLength J T κ
      ∀ s ∈ Set.Icc (4 * M.s₀) R,
        Differentiable ℝ (fun k => ∫ η, M.cellRemainder J T κ h u η ∂M.etaLaw (.ofReal s) k) ∧
        M.weightedSq R h x₀ s (fun k => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) k) ≤
          .ofReal (J.Λ ^ (-5 : ℝ) * min 1 (s / M.slowLength J T κ) ^ (1 / 2 : ℝ) * R ^ (2 * M.α) * sqNorm u)

end Phi44Eps
