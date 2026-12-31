module

public import Phi44.Proofs.S12.OneLink.Step
public import Phi44.Proofs.S12.OneLink.Final
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Positivity

/-!
# One level of Lemma 12.1: the statement's four bounds from the background statements

`oneLink_step` followed by `oneLink_final`: the constants `CE`, `Cx`, `Cy` depend on `b` only, and the constant `C` of the statement
is any number above `1 + CF + CE·CE' + Cx·Bc·CF + Cy·(Cx·Bc·CF)`, where the Hessian of the energy is within `CE' g_j` and its third
derivative within `Bc g_j` of what the bounds of Section 7 give.
-/

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

/-- The first constant is nonnegative. -/
public theorem oneLink_firstConst_nonneg (b : ℕ) [NeZero b] (C₁ c₀ : ℝ) (hC₁ : 0 ≤ C₁) : 0 ≤ oneLinkFirstConst b C₁ c₀ := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  unfold oneLinkFirstConst
  have h1 := coerciveExpMass_pos (show 0 < 1 / (b : ℝ) by positivity)
  positivity

/-- The growth envelope with weight one is nonnegative. -/
public theorem oneLink_envGrowth_nonneg {N k : ℕ} [NeZero N] (r : ℝ) (xs : Fin k → TorusSite N) (z : TorusField N) :
    0 ≤ envGrowth r (fun _ => 1) xs z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _))
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- **The four bounds at one level, in the form of Lemma 12.1.** -/
public theorem oneLink_stepfinal (h2 : Phi44.HSInverse.OfClassical.Stmt) (h8 : Phi44.TransferMatrix.SmoothInParameters.Stmt)
    (b : ℕ) [NeZero b] {s C₁ C₀ CJ c9 : ℝ} (hs : 0 < s) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hCJ : 0 ≤ CJ) (hc9 : 0 < c9) :
    ∃ CE Cx Cy : ℝ, 0 < CE ∧ 0 < Cx ∧ 0 < Cy ∧
    ∀ {N' : ℕ} [NeZero N'] (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
      (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
      {c₀ ρ' cJ CE' Bc gj C : ℝ} (Cinv : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
      (Jr : Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      s ≤ c₀ → s ≤ ρ' → s ≤ cJ → 0 ≤ CE' → 0 ≤ Bc → 0 ≤ gj →
      1 + oneLinkFirstConst b C₁ c₀ + CE * CE' + Cx * Bc * oneLinkFirstConst b C₁ c₀ +
        Cy * (Cx * Bc * oneLinkFirstConst b C₁ c₀) ≤ C →
      HasBoundedHigherDerivs V → IsLink b V Jl →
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
      (∀ φ x y, |hessian V φ x y - Cinv x y| ≤ (CE' * gj) * envGrowth ρ' (fun _ => 1) ![x, y] φ) →
      (∀ (φ : TorusField (b * N')) (xs : Fin 3 → TorusSite (b * N')),
        |derivEntry 3 V φ xs| ≤ (Bc * gj) * envGrowth ρ' (fun _ => 1) xs φ) →
      (∀ y x, |Jr x y| ≤ CJ * Real.exp (-(cJ / b) * torusDist x (scaleSite b y))) →
      (∀ w : TorusSite (b * N'), eLpNorm (fun φ : TorusField (b * N') => Real.exp |φ w|) 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist w (scaleSite b z)) *
          Real.exp (|φ' z| / 4))) →
      ∀ (y : TorusSite N') (u x : TorusSite (b * N')) (y' : TorusSite N'),
      (∀ φ, |Jl φ' φ u y| ≤ C * Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b)) ∧
      eLpNorm (fun φ => Jl φ' φ u y - Jr u y) 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C * gj * Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b) *
          envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4)) ∧
      eLpNorm (fun φ => sitePartial x (fun ψ => Jl φ' ψ u y) φ) 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C * gj * Real.exp (-(s / 128) * (torusDist u (scaleSite b y) + torusDist x (scaleSite b y)) / b) *
          envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4)) ∧
      eLpNorm (fun φ => sitePartial y' (fun ψ' => Jl ψ' φ u y) φ') 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C * gj * Real.exp (-(s / 128) * torusDist u (scaleSite b y) / b - (s / 128) * torusDist y y') *
          envGrowth (s / 128) (fun _ => 1) ![y] (fun z => φ' z / 4)) := by
  obtain ⟨CE, Cx, Cy, hCE, hCx, hCy, hstep⟩ := oneLink_step h2 h8 b hs hC₁ hC₀ hCJ hc9
  refine ⟨CE, Cx, Cy, hCE, hCx, hCy, ?_⟩
  intro N' _ V φ' Jl c₀ ρ' cJ CE' Bc gj C Cinv Jr hc₀ hρ hcJ hCE' hBc hgj hC hbd hJ hD hco hprob hexp hinvB href hHB hS2 hJr hGr y u x y'
  have hCF : 0 ≤ oneLinkFirstConst b C₁ c₀ := oneLink_firstConst_nonneg b C₁ c₀ hC₁
  obtain ⟨A1, A2, A3, A4⟩ := hstep V φ' Jl Cinv Jr hc₀ hρ hcJ (mul_nonneg hCE' hgj) (mul_nonneg hBc hgj) hbd hJ hD hco hprob
    hexp hinvB href hHB hS2 hJr hGr y
  exact oneLink_final (law := conditionalLaw b V φ') hs hc₀ hCF hCE.le hCx.le hCy.le hCE' hBc hgj hC φ' Jl Jr y
    A1 A2 A3 A4 u x y'
