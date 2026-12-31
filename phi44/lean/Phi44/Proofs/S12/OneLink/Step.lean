module

public import Phi44.Proofs.S12.OneLink.Core
public import Phi44.Proofs.S12.OneLink.Param
public import Phi44.Proofs.S12.OneLink.Conditional
public import Phi44.Proofs.S12.OneLink.Bounded
import Mathlib.Tactic.Linarith

/-!
# One step of the proof of Lemma 12.1: from the background statements to the ingredients

For a potential `V` with bounded higher derivatives and the coercivity `V'' + T*T ≥ c₉(-Δ + b⁻²)` (`MixtureCoercivity.Stmt` with the
multiplier `1`), the solution operator `ℋ⁻¹` of classical solutions is bounded as in (e.inverse) (`HSInverse.OfClassical.Stmt` turns a
classical solution into `IsHSInverse`), and the link is jointly smooth (`TransferMatrix.SmoothInParameters.Stmt`). With these,
`oneLink_core` gives the four bounds.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs

/-- **The four bounds at one level, from the background statements.** -/
public theorem oneLink_step (h2 : Phi44.HSInverse.OfClassical.Stmt) (h8 : Phi44.TransferMatrix.SmoothInParameters.Stmt)
    (b : ℕ) [NeZero b] {s C₁ C₀ CJ c9 : ℝ} (hs : 0 < s) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hCJ : 0 ≤ CJ) (hc9 : 0 < c9) :
    ∃ CE Cx Cy : ℝ, 0 < CE ∧ 0 < Cx ∧ 0 < Cy ∧
    ∀ {N' : ℕ} [NeZero N'] (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
      (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
      {c₀ ρ' cJ A B : ℝ} (Cinv : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
      (Jr : Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      s ≤ c₀ → s ≤ ρ' → s ≤ cJ → 0 ≤ A → 0 ≤ B → HasBoundedHigherDerivs V → IsLink b V Jl →
      (∀ ψ' : TorusField N', HasGibbsDensity (conditionalPotential b V ψ')) →
      (∀ φ f : TorusField (b * N'), c9 * (f ⬝ᵥ ((-laplacian (b * N') +
            ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)) *ᵥ f)) ≤
        f ⬝ᵥ ((hessian V φ + (blockAvg b N')ᵀ * blockAvg b N') *ᵥ f)) →
      IsProbabilityMeasure (conditionalLaw b V φ') →
      (∀ a : ℝ, Integrable (fun φ : TorusField (b * N') => Real.exp (a * ‖φ‖)) (conditionalLaw b V φ')) →
      (∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ F u : TorusField (b * N') → (Fin k → TorusSite (b * N')) → ℝ,
          (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V φ')) →
          (∀ I, MemLp (fun φ => F φ I) p (conditionalLaw b V φ')) →
          IsHSInverse (conditionalPotential b V φ') F u → ∀ I : Fin k → TorusSite (b * N'),
            eLpNorm (fun φ => u φ I) p (conditionalLaw b V φ') ≤
              ENNReal.ofReal (C₁ * (b : ℝ) ^ 2) * ∑ I' : Fin k → TorusSite (b * N'),
                ENNReal.ofReal (Real.exp (-(c₀ / b) * ∑ j, torusDist (I j) (I' j))) *
                  eLpNorm (fun φ => F φ I') p (conditionalLaw b V φ')) →
      (∀ u y, ∑ z, (Cinv u z + ((blockAvg b N')ᵀ * blockAvg b N') u z) * Jr z y = (blockAvg b N')ᵀ u y) →
      (∀ φ x y, |hessian V φ x y - Cinv x y| ≤ A * envGrowth ρ' (fun _ => 1) ![x, y] φ) →
      (∀ (φ : TorusField (b * N')) (xs : Fin 3 → TorusSite (b * N')),
        |derivEntry 3 V φ xs| ≤ B * envGrowth ρ' (fun _ => 1) xs φ) →
      (∀ y x, |Jr x y| ≤ CJ * Real.exp (-(cJ / b) * torusDist x (scaleSite b y))) →
      (∀ w : TorusSite (b * N'), eLpNorm (fun φ : TorusField (b * N') => Real.exp |φ w|) 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist w (scaleSite b z)) *
          Real.exp (|φ' z| / 4))) →
      ∀ y : TorusSite N',
      (∀ (u : TorusSite (b * N')) (φ : TorusField (b * N')),
        |Jl φ' φ u y| ≤ oneLinkFirstConst b C₁ c₀ * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y))) ∧
      (∀ u : TorusSite (b * N'),
        eLpNorm (fun φ => Jl φ' φ u y - Jr u y) 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (CE * A * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4))) ∧
      (∀ x u : TorusSite (b * N'),
        eLpNorm (fun φ => sitePartial x (fun χ => Jl φ' χ u y) φ) 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (Cx * B * oneLinkFirstConst b C₁ c₀ * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
            Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4))) ∧
      (∀ (y' : TorusSite N') (u : TorusSite (b * N')),
        eLpNorm (fun φ => sitePartial y' (fun ψ' => Jl ψ' φ u y) φ') 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (Cy * (Cx * B * oneLinkFirstConst b C₁ c₀) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) *
            Real.exp (-(((s / 64) / 2) / b) * torusDist u (scaleSite b y)) *
            Real.exp (-((s / 64) / 2) * torusDist y y'))) := by
  obtain ⟨CE, Cx, Cy, hCE, hCx, hCy, hcore⟩ := oneLink_core b hs hC₁ hC₀ hCJ
  refine ⟨CE, Cx, Cy, hCE, hCx, hCy, ?_⟩
  intro N' _ V φ' Jl c₀ ρ' cJ A B Cinv Jr hc₀ hρ hcJ hA hB hbd hJ hD hco hprob hexp hinvB href hHB hS2 hJr hGr y
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hcpos : 0 < c9 * ((b : ℝ) ^ 2)⁻¹ := by positivity
  have hH : ∀ ψ' : TorusField N', HessianGE (c9 * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b V ψ') := fun ψ' =>
    oneLink_hessianGE_cond hbd.contDiff c9 le_rfl hc9.le hco ψ'
  have hInv : OneLinkInv V φ' C₁ c₀ := by
    intro k hk p hp F u hu hu2 hF2 hFp heq I
    have hW : HasPolyHigherDerivs (conditionalPotential b V φ') := (oneLink_cond_bounded hbd φ').hasPolyHigherDerivs
    have hIS : IsHSInverse (conditionalPotential b V φ') F u :=
      ((h2 (TorusSite (b * N')) (conditionalPotential b V φ') _ hcpos hW (hH φ')).2 k F u hu hu2 hF2 heq)
    exact hinvB k hk p hp F u hF2 hFp hIS I
  have hsm : ∀ (u : TorusSite (b * N')) (y : TorusSite N'),
      ContDiff ℝ ∞ (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y) ∧
      ∀ s₀ : TorusField N', ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
        ‖fderiv ℝ (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y) (s₀, φ)‖ ≤
          K * Real.exp (a * ‖φ‖) := fun u y => oneLink_joint_smooth h8 hbd hcpos hH hD hJ u y
  exact hcore V φ' Jl Cinv Jr hc₀ hρ hcJ hA hB hbd.contDiff hJ (hD φ') hprob hexp hInv hsm href hHB hS2 hJr hGr y

end Phi44.Proofs
