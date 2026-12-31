module

public import Phi44Eps.Proofs.S17.Good.Rates
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.Cost.Start
import Phi44Eps.Proofs.S16.Noise.Main
import Phi44Eps.Proofs.S17.TestVectors.Main

/-!
# The inputs of Lemma 17.4

Paper `paper/phi44eps.tex`, lines 7110–7131. `ErrInputs c₁ C J M R_max` collects the estimates that enter the proof of Lemma 17.4 for one model: the bounds at a good rate, the absolute start and the growth of the cost, the noise term
(Lemma 16.6), the test vectors (Lemma 17.2) and the lower junction (Proposition 17.1) with the constant of (e.junc.hyp) that belongs to good rates. The constants are chosen before `k` and `Λ` (`exists_errInputs`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.GoodRate

/-- The constants of the inputs. -/
structure ErrConsts where
  /-- The constant of (e.junc.hyp) at a good rate. -/
  hyp : ℝ
  /-- Proposition 16.8(i). -/
  start : ℝ
  /-- Proposition 16.8(ii). -/
  growth : ℝ
  /-- Lemma 16.6. -/
  noise : ℝ
  /-- Lemma 17.2. -/
  test : ℝ

/-- All constants are positive. -/
structure ErrConsts.Pos (C : ErrConsts) : Prop where
  hyp : 0 < C.hyp
  start : 0 < C.start
  growth : 0 < C.growth
  noise : 0 < C.noise
  test : 0 < C.test

/-- The estimates that enter the proof of Lemma 17.4, for one model. -/
structure ErrInputs (c₁ : ℝ) (C : ErrConsts) (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ) : Prop where
  /-- (e.junc.hyp) at a good rate, for the base length `T`. -/
  hyp : ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) → ∀ R ∈ Set.Icc (M.length (.ofReal T) κ) T, M.LowerJunctionHyp J C.hyp T R κ
  /-- Proposition 16.8(i). -/
  start : M.cost (4 * M.s₀) ≤ .ofReal C.start
  /-- Proposition 16.8(ii). -/
  growth : ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax → M.cost R ≤ .ofReal (C.growth * (R / r) ^ (C.growth * J.gbar)) * M.cost r
  /-- Lemma 16.6. -/
  noise : ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → .ofReal ρ < R → ρ ≤ Rmax → ∀ κ' : ℝ, 0 < κ' → ∀ v : M.Fld → M.Fld, M.IsTestVector ρ R h v →
    ∀ (ψ : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient R h ψ V →
    ∀ i₀ : ℕ, 4 * M.s₀ ≤ layerLength ρ i₀ → ∀ w : ℕ → M.Fld → ℝ, (∀ i ∈ Finset.Icc 1 i₀, Measurable (w i) ∧ ∀ k, 0 < w i k) →
      M.TowerIntegrable ρ R h (M.noiseIntegrand ρ R h κ' v V) ∧
      ENNReal.ofReal |M.noiseTerm ρ R h κ' v V| ≤
        .ofReal (C.noise * √(M.d ρ)) * ∑ i ∈ Finset.Icc 1 i₀, M.layerSigmaSq ρ R h κ' v (w i) i ^ (1 / 2 : ℝ) * M.weightedGradSq (layerLength ρ i) R h (w i) V ^ (1 / 2 : ℝ) +
        (.ofReal (2 * M.d ρ) * M.layerVarMean ρ R h κ' v (fun _ => 1) i₀ * .ofReal (M.energy R h V V)) ^ (1 / 2 : ℝ)
  /-- Lemma 17.2. -/
  test : ∀ (ρ r s R T κ' : ℝ) (h : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ ρ → ρ ≤ r → r ≤ s → s ≤ R → R ≤ T → T ≤ Rmax → ρ < R → 0 < κ' →
    4 * M.s₀ ≤ M.length (.ofReal T) κ' → M.length (.ofReal T) κ' ≤ ρ →
    let ℓ' := M.length (.ofReal T) κ'
    let t := ρ / ℓ'
    let v : (M.Fld → M.Fld) → M.Fld → M.Fld := M.testVector r s ρ R h
    let Msq : (M.Fld → M.Fld) → ℝ≥0∞ := M.testSq R h x₀ ℓ' ρ s
    (∀ u : M.Fld → M.Fld, Measurable u →
      (Msq u < ⊤ → M.IsTestVector ρ (.ofReal R) h (v u)) ∧
      ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ' (v u k) (v u k)) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal (C.test * ℓ' ^ M.α) * Msq u) ∧
    ((∀ s' ∈ Set.Icc (4 * M.s₀) ℓ', M.cost s' ≤ .ofReal (Real.exp J.Λ * M.invMob (.ofReal T) κ')) →
      ∃ i₁ : ℕ, i₁ ≤ C.test * (J.Λ + Real.log t) ∧ ∀ u : M.Fld → M.Fld, Measurable u → ∀ i : ℕ, 4 * M.s₀ ≤ layerLength ρ i →
        (1 ≤ i → (.ofReal (M.d ρ) * M.layerSigmaSq ρ (.ofReal R) h κ' (v u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i) ^ (1 / 2 : ℝ) ≤
          .ofReal (C.test * t ^ (-(M.α / 8)) * Real.exp (-(M.α * max ((i : ℝ) - i₁) 0 / 16))) * Msq u ^ (1 / 2 : ℝ)) ∧
        .ofReal (M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ' (v u) (fun _ => 1) i ≤
          .ofReal (C.test * min (t ^ (-M.α)) (Real.exp (J.Λ / 2) * t ^ C.test * (layerLength ρ i / ℓ') ^ (M.α / 4))) * Msq u)
  /-- Proposition 17.1. -/
  lower : ∀ T R κ : ℝ, 4 * M.s₀ ≤ R → R ≤ T → T ≤ Rmax → M.LowerJunctionHyp J C.hyp T R κ →
    ∀ (h b : M.Fld) (x₀ : TorusSite M.N) (s : ℝ), 0 ≤ b → 4 * M.s₀ ≤ s → s ≤ R →
      let s' := min s (M.length (.ofReal T) κ)
      ∫⁻ k, .ofReal (M.size s x₀ k ^ (-(1 / 2) : ℝ) * sqNorm (M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k)) ∂M.obsLaw s (.ofReal R) h ≤
        .ofReal ((J.Λ ^ 2 + Real.log (R / s')) ^ 12 * M.rateNormSq c₁ T R h κ x₀ b / (M.invMob (.ofReal T) κ * M.slopeEnv J.slope T s'))

/-- **The inputs hold**, with constants that depend on `K` and `c₁` only. -/
theorem exists_errInputs (h : LowerJunction.Stmt) (K : GoodTorusConstants) : ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), 0 < c₁ ∧ ∃ C : ErrConsts, C.Pos ∧ ForJunctionSettings K (ErrInputs c₁ C) := by
  obtain ⟨Cv, hCv, hv⟩ := testVectors K
  obtain ⟨C₀, hC₀, hg⟩ := goodRateBounds_of h K
  filter_upwards [costStart K, costGrowth K, noiseTermBound K, h K, self_mem_nhdsWithin] with c₁ ⟨C₂, h₂, g₂, hg₂, H₂⟩ ⟨C₃, h₃, g₃, hg₃, H₃⟩ ⟨C₅, h₅, g₅, hg₅, H₅⟩ HL hc
  refine ⟨hc, ⟨C₀, C₂, C₃, C₅, Cv⟩, ⟨hC₀, h₂, h₃, h₅, hCv⟩, ?_⟩
  refine ((toJunction hg₂ H₂).and ((toJunction hg₃ H₃).and ((toJunction hg₅ H₅).and (hg.and (hv.and (HL C₀)))))).mono ?_
  rintro J M Rmax ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨fun T κ hT hG => (a4 T κ hT hG).2.2.1, a1.2, fun r R hr hrR hR => (a2 r R hr hrR hR).2.1, a3, a5, a6⟩

end Phi44Eps.Proofs.GoodRate
