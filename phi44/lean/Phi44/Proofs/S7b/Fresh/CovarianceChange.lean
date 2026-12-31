module

public import Phi44.Proofs.S7b.Fresh.LocalKernel
public import Phi44.Proofs.S7b.Fresh.Gradient
import Phi44.Proofs.S7b.Fresh.Covariance
import Phi44.Proofs.S7b.Fresh.TerminalKernel

/-!
# Localized covariance of the transported observable

Apply the one-index inverse estimate and sum the two gradient sites.
This is the covariance contribution to the fresh difference.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The factor left by the two site sums in the covariance estimate. -/
@[expose] public noncomputable def covarianceCost (a r : ℝ) :=
  observableCost a r * (coerciveExpMass (r - a) * coerciveExpMass (a - (a / 24 + a / 24 + a / 24)))

public theorem covarianceCost_nonneg {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r) :
    0 ≤ covarianceCost a r := by
  unfold covarianceCost
  have := observableCost_nonneg ha hr
  have := (coerciveExpMass_pos (show 0 < r - a by linarith)).le
  have := (coerciveExpMass_pos (show 0 < a - (a / 24 + a / 24 + a / 24) by linarith)).le
  positivity

/-- Uniform local covariance estimate in the conditional law. The
transfer observable may be taken from either endpoint. -/
public theorem covariance_local (hExist : HSInverse.ExistsUnique.Stmt)
    (hCov : HelfferSjostrand.Covariance.Stmt)
    {V : TorusField (b * n) → ℝ} {p : TorusField n} {c C a r U Cbar : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < a) (hr : 2 * a < r) (hU : 0 ≤ U) (hCbar : 0 ≤ Cbar)
    (hV : HasPolyHigherDerivs (conditionalPotential b V p))
    (hconv : HessianGE c (conditionalPotential b V p))
    (hInv : ∀ F u : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V p)) →
      IsHSInverse (conditionalPotential b V p) F u → ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun φ => u φ I) 2 (conditionalLaw b V p) ≤
          ENNReal.ofReal (C * (b : ℝ) ^ 2) * ∑ I' : Fin 1 → TorusSite (b * n),
            ENNReal.ofReal (kernel a (I 0) (I' 0)) * eLpNorm (fun φ => F φ I') 2 (conditionalLaw b V p))
    (M W : TorusSite (b * n) → ℝ) (hM : ∀ i, 0 ≤ M i) (hW : ∀ i, 0 ≤ W i)
    (hmove : ∀ e h, M e ≤ Real.exp ((a / 24) * torusDist h e) * M h)
    {G : TorusField (b * n) → ℝ}
    {Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ}
    {J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    (hG : HasExpGradient G)
    (hQ : ∀ x u, ContDiff ℝ 1 fun φ => Q φ x u)
    (hJ : ∀ x y, ContDiff ℝ ∞ fun φ => J φ x y)
    (hQa : ∀ x u, eLpNorm (fun φ => Q φ x u) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (Cbar * U * localTwo r M x u))
    (hQa' : ∀ i x u, eLpNorm (sitePartial i fun φ => Q φ x u) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (Cbar * U * localThree r M i x u))
    (hJb : ∀ φ x y, |J φ x y| ≤ U * kernel a x (scaleSite b y))
    (hJb' : ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤
      U * (kernel (a / 2) i (scaleSite b y) * kernel (a / 2) x (scaleSite b y)))
    (hGrad : ∀ j, eLpNorm (sitePartial j G) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (U * localOne r W j))
    (y z : TorusSite n)
    (hΨ : HasExpGradient (fun φ => ((J φ)ᵀ * Q φ * J φ) y z)) :
    |covariance G (fun φ => ((J φ)ᵀ * Q φ * J φ) y z) (conditionalLaw b V p)| ≤
      Cbar * (C * (b : ℝ) ^ 2 * U ^ 4 * covarianceCost a r) *
        localTwo (a / 24) (fun h => W h * M h) (scaleSite b y) (scaleSite b z) := by
  let L (i : TorusSite (b * n)) := localOne r W i
  let R (i : TorusSite (b * n)) := M i * kernel (a / 8) i (scaleSite b y) * kernel (a / 8) i (scaleSite b z)
  have hL (i : TorusSite (b * n)) : 0 ≤ L i := localOne_nonneg _ hW _
  have hR (i : TorusSite (b * n)) : 0 ≤ R i :=
    mul_nonneg (mul_nonneg (hM i) (kernel_nonneg _ _ _)) (kernel_nonneg _ _ _)
  let A := Cbar * U ^ 3 * observableCost a r
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hCbar (pow_nonneg hU _)) (observableCost_nonneg ha hr)
  have hd := transported_partial_local ha hr hU hCbar M hM hmove hQ hJ hQa hQa' hJb hJb'
  have hb := covariance_bound hExist hCov hc hC hV hconv hInv hG hΨ
    (fun i => U * L i) (fun i => A * R i) (fun i => mul_nonneg hU (hL i))
    (fun i => mul_nonneg hA (hR i)) hGrad (fun i => hd i y z)
  have h := covariance_terminal ha hr M W hM hW hmove (scaleSite b y) (scaleSite b z)
  refine hb.trans ?_
  calc
    _ = (C * (b : ℝ) ^ 2 * U * A) * ∑ x, ∑ i, L x * kernel a x i * R i := by
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (show 0 ≤ C * (b : ℝ) ^ 2 * U * A by positivity)).trans_eq (by
      unfold A covarianceCost
      ring)

end Phi44.Proofs.Fresh
