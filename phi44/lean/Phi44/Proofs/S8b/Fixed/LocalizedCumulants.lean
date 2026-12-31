module

public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8a.Cumbd.Differentiation
import Phi44.Proofs.S8a.Cumbd.Factors
import Phi44.Proofs.S7b.Ord5.Setup

/-! Localized conditional cumulants for the bare-mass derivatives in
Proposition 8.17, paper lines 2413–2417. -/

open Finset MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.Fixed

/-- Apply the large-base estimate to scalar observables and the block
observables inserted by the coarse derivatives. The scalar observables
only need the first two localized field derivatives. -/
public theorem localized_conditional_cumulant
    {b N l k : ℕ} [NeZero b] [NeZero N] {m : ℕ}
    {V : TorusField (b * N) → ℝ} {cst : AdmConstants} {ε c c₀ ρ L : ℝ}
    (hb : 3 ≤ b) (hc₀ : c₀ ≤ 1) (hρ : 0 ≤ ρ)
    (hl : 1 ≤ l) (hL : 0 ≤ L) (hrate : ρ ≤ cumulantRate c₀ (l + k) k)
    (hV : HasBoundedHigherDerivs V) (hc : 0 < c)
    (hH : ∀ p : TorusField N, HessianGE c (conditionalPotential b V p))
    (hMix : IsMixture cst b m (b * N) ε V) (hV₀ : fderiv ℝ V 0 = 0)
    (hLarge :
      IsMixture cst b m (b * N) ε V → fderiv ℝ V 0 = 0 →
      ∀ (n : Fin (l + k) → ℕ) (e : (Σ j, Fin (n j)) ≃ Fin k) (s : Fin (l + k) → ℝ)
        (F : (j : Fin (l + k)) → TorusField (b * N) → (Fin (n j) → TorusSite (b * N)) → ℝ)
        (A : Fin k → Matrix (TorusSite (b * N)) (TorusSite N) ℝ),
        (∀ j, IsLocalFactor ρ 1 (s j) 1 (F j)) →
        (∀ i x y, |A i x y| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) →
        ∀ (p : TorusField N) (ys : Fin k → TorusSite N),
          HasGibbsDensity (conditionalPotential b V p) ∧
          HasJointMoments (conditionalLaw b V p) (contractedFactor e A ys F) ∧
          |jointCumulant (conditionalLaw b V p) (contractedFactor e A ys F)| ≤
            L * (∏ j, s j) * envGrowth (cumulantRate c₀ (l + k) k) 1 ys p)
    (hDeriv : JointCumulant.DerivCoarse.Stmt)
    (F : Fin l → TorusField (b * N) → ℝ) (B : Fin l → ℝ)
    (hF : ∀ j, Differentiable ℝ (F j) ∧ Differentiable ℝ (fderiv ℝ (F j)))
    (h₁ : ∀ j, DerivBound ρ 1 (F j) (B j))
    (h₂ : ∀ j, DerivBound ρ 2 (F j) (B j)) :
    ContDiff ℝ ∞ (fun p => jointCumulant (conditionalLaw b V p) F) ∧
      DerivBound ρ k (fun p => jointCumulant (conditionalLaw b V p) F) (L * ∏ j, B j) := by
  have hexp j := Cumbd.exp_growth_of_first hρ (hF j).1 (h₁ j)
  have hs := hDeriv b N V c hc hV hH l hl F hexp
  obtain ⟨n, e, G, hlocal, hcontract⟩ := Cumbd.local_family (k := k) F B hF h₁ h₂
  have hB (j : Fin l) : 0 ≤ B j := by
    simpa only [Fin.append_left] using (hlocal (Fin.castAdd k j)).nonneg
  refine ⟨hs.2.1, fun p ys => ?_⟩
  have hbound := (hLarge hMix hV₀ n e (Fin.append B (fun _ : Fin k => 1))
    G (fun _ => (blockAvg b N)ᵀ) hlocal (fun _ x y => ordFive_block_bound hb hc₀ x y) p ys).2.2
  rw [hcontract, Fin.prod_univ_add] at hbound
  simp only [Fin.append_left, Fin.append_right, prod_const_one, mul_one] at hbound
  change |derivEntry k (fun q => jointCumulant (conditionalLaw b V q) F) p ys| ≤ _
  rw [Cumbd.iterated_insert hDeriv hc hV hH hl F hexp k p ys]
  exact hbound.trans (mul_le_mul_of_nonneg_left (Cumbd.envelope_rate hrate ys p)
    (mul_nonneg hL (prod_nonneg fun j _ => hB j)))

end Phi44.Proofs.Fixed
