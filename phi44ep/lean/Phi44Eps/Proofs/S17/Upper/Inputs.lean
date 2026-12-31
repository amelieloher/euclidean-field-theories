module

public import Phi44Eps.Statements.S16.Mobility
public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
public import Phi44Eps.Proofs.S16.MobilityBounds.HeatSums

/-!
# The bounds for all lengths that enter the proof of e.junc.cell

`CellInputs` collects, for one model, the results of Sections 16 and 17 that Steps 3 and 4 of the proof of Proposition 17.8 use (paper, lines 7430–7476), with every absolute
constant replaced by `Λ`. This is e.junc.cond (line 6846): `Λ ≥ C(k)`. `C₁` is the constant of `l_s`, `C₂` that of the hypothesis of e.junc.near, and `E` an exponent
that does not depend on `k` and `Λ`; `k` is large depending on `E`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

structure CellInputs (K : GoodTorusConstants) (c C₁ C₂ E : ℝ) (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ) : Prop where
  setting : ∃ Rs εs : ℝ, ObsSetting K Rs εs J.gbar Rmax M
  adm : M.IsAdmissible
  two_le : 2 ≤ M.s₀
  c_pos : 0 < c
  c_le : c ≤ 1 / 8
  C₁_pos : 0 < C₁
  C₁_le : C₁ ≤ J.Λ
  C₂_nonneg : 0 ≤ C₂
  k_ge : |E| + 200 ≤ junctionC₄ * J.k
  Λ_ge : 2 ^ 60 ≤ J.Λ
  pow_le : J.Λ ^ (10 * J.k) ≤ Real.exp (J.Λ / 2)
  Ck_le : ∀ p ∈ ({0, 1, 17} : Finset ℕ), K.Ck p ≤ J.Λ
  moment_le : momentConst ≤ J.Λ
  weight_le : max 1 (100 / c) ^ 25 ≤ J.Λ
  interp_le : 512 * (6 / c) ^ 3 ≤ J.Λ
  conv : ∀ (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (𝒦 : M.Fld), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 ≤ 𝒦 → Real.log (R / s) ≤ J.Λ → ∀ f : M.Fld → M.Fld,
    M.weightedSq R h x₀ s (fun k => Matrix.circulant 𝒦 *ᵥ f k) ≤ .ofReal (J.Λ * J.Λ * kernelNorm c R 𝒦 ^ 2) * M.weightedSq R h x₀ s f
  conv_const : ∀ (R s : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (𝒦 : M.Fld), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 ≤ 𝒦 → ∀ b : M.Fld,
    M.weightedSq R h x₀ s (fun _ => Matrix.circulant 𝒦 *ᵥ b) ≤ .ofReal (J.Λ * J.Λ * kernelNorm c R 𝒦 ^ 2 * starNormSq (c / 8) R x₀ b)
  cov_nonneg : ∀ s : ℝ, M.s₀ ≤ s → s ≤ Rmax → ∀ x, 0 ≤ M.cov (.ofReal s) x 0
  cov_sum : ∀ s : ℝ, M.s₀ ≤ s → s ≤ Rmax → ∑ x, M.cov (.ofReal s) x 0 * Real.exp (8 * c * torusNorm x / s) ≤ J.Λ * s ^ M.α
  heat : ∀ r : ℝ, M.s₀ ≤ r → r ≤ Rmax → ∀ x, M.smooth r x 0 ≤ J.Λ * r ^ (-3 : ℝ)
  window : ∀ s R a : ℝ, 1 ≤ s → s ≤ R → 0 ≤ a → a * R ≤ 1 → mass a (M.window s (.ofReal R)) ≤ J.Λ * s ^ (-M.α)
  defect : ∀ R r : ℝ, 2 ≤ R → 0 ≤ r → r ≤ R → mass (c / (2 * R)) (fun x y => |((1 - M.smooth r * M.smooth r) * M.smooth R) x y|) ≤ J.Λ * (r / R) ^ 2
  size : ∀ m ∈ ({8, 17, 18} : Finset ℕ), ∀ (R s : ℝ) (h : M.Fld) (x : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax →
    Integrable (fun k => M.size s x k ^ m) (M.obsLaw s (.ofReal R) h) ∧ ∫ k, M.size s x k ^ m ∂M.obsLaw s (.ofReal R) h ≤ J.Λ * (1 + M.size R x h) ^ m
  centred : ∀ (R : ℝ) (h f : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → eLpNorm (M.centred (.ofReal R) h f) 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (J.Λ * R ^ (M.α / 2) * √(sqNorm f))
  variance : ∀ (R : ℝ) (y : TorusSite M.N), 4 * M.s₀ ≤ R → R ≤ Rmax →
    Var[fun φ => (M.smooth R *ᵥ Pi.single y 1) ⬝ᵥ φ; M.spinLaw (.ofReal R) 0] ≤ J.Λ ^ 2 * R ^ (-(3 - M.α))
  grad : ∀ (s : ℝ) (q : M.Fld), 2 * M.s₀ ≤ s → s ≤ Rmax → ∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw (.ofReal s) q) →
    sqNorm (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F q) ≤ C₂ * s ^ M.α * Var[F; M.fieldEtaLaw (.ofReal s) q]
  near : ∀ (R s t : ℝ) (h : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.s₀ ≤ t → t ≤ s → M.size R x₀ h ≤ J.Λ →
    ∀ (F : M.Fld → ℝ) (f : M.Fld → M.Fld), Measurable F → Measurable f →
      (∀ k, .ofReal (sqNorm (f k)) ≤ .ofReal (C₂ * s ^ M.α) * ∫⁻ k', .ofReal (F k' ^ 2) ∂M.obsLaw t (.ofReal s) k) →
      M.weightedSqOn {x | torusNorm (x - x₀) ≤ cutRadius C₁ J.Λ R s * R} R h x₀ s f ≤
        .ofReal (J.Λ * cutRadius C₁ J.Λ R s ^ 9 * s ^ M.α) *
          (.ofReal (J.Λ ^ 2) * ∫⁻ k, .ofReal (F k ^ 2) ∂M.obsLaw t (.ofReal R) h +
            .ofReal (Real.exp (-J.Λ)) * (∫⁻ k, .ofReal (F k ^ 4) ∂M.obsLaw t (.ofReal R) h) ^ (1 / 2 : ℝ))
  far : ∀ (R s κ : ℝ) (h b : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → M.size R x₀ h ≤ J.Λ → 0 < κ → κ ≤ M.θ → 0 ≤ b →
    M.weightedSqOn {x | cutRadius C₁ J.Λ R s * R < torusNorm (x - x₀)} R h x₀ s (fun k => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) k) ≤
      .ofReal (Real.exp (-2 * J.Λ) * (s / R) * R ^ (2 * M.α) * starNormSq (c / 8) R x₀ b)

end Phi44Eps.Proofs.Upper
