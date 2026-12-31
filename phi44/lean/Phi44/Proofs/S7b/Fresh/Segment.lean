module

public import Phi44.Proofs.S7b.Fresh.CovarianceChange
public import Phi44.Proofs.S7b.Fresh.ResponseChange
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S7b.Fresh.Mean

/-!
# One segment of the fresh difference

Keep the initial matrix observable fixed while changing the law. Then
change the matrix observable under the final law using the finite
difference of the transfer equation.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Moment and inverse data at a point of the interpolation. -/
public structure SegmentData (V : TorusField (b * n) → ℝ) (p : TorusField n)
    (Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (G : TorusField (b * n) → ℝ) (c C c₀ r U Cbar : ℝ)
    (M W : TorusSite (b * n) → ℝ) : Prop where
  bounded : HasBoundedHigherDerivs (conditionalPotential b V p)
  hessianGE : HessianGE c (conditionalPotential b V p)
  density : HasGibbsDensity (conditionalPotential b V p)
  expMoments : ∀ a : ℝ, Integrable (fun φ => Real.exp (a * ‖φ‖)) (conditionalLaw b V p)
  classicalInv : OneLinkInv V p C c₀
  weakInv : ∀ F u : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V p)) →
      IsHSInverse (conditionalPotential b V p) F u → ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun φ => u φ I) 2 (conditionalLaw b V p) ≤
          ENNReal.ofReal (C * (b : ℝ) ^ 2) * ∑ I' : Fin 1 → TorusSite (b * n),
            ENNReal.ofReal (kernel (c₀ / b) (I 0) (I' 0)) * eLpNorm (fun φ => F φ I') 2 (conditionalLaw b V p)
  form : ∀ x u, eLpNorm (fun φ => Q φ x u) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (Cbar * U * localTwo r M x u)
  formDerivative : ∀ i x u, eLpNorm (sitePartial i fun φ => Q φ x u) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (Cbar * U * localThree r M i x u)
  gradient : ∀ j, eLpNorm (sitePartial j G) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (U * localOne r W j)
  hessian : ∀ i j, eLpNorm (sitePartial i (sitePartial j G)) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (U * localTwo r W i j)

/-- Add the contributions of changing the law and changing the
transfer. -/
public theorem segment_bound (hExist : HSInverse.ExistsUnique.Stmt)
    (hCov : HelfferSjostrand.Covariance.Stmt)
    (hMean : TiltedMean.hasDerivWithinAt_family.Stmt)
    {V : ℝ → TorusField (b * n) → ℝ} {G : TorusField (b * n) → ℝ} {p : TorusField n}
    (hV : ∀ t, V t = fun φ => V 0 φ + t * G φ) (hG : ContDiff ℝ ∞ G)
    (hGexp : HasExpGrowth G) (hGgrad : HasExpGradient G)
    {Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ}
    {J₀ J₁ : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    (hQ : ∀ x u, ContDiff ℝ 1 fun φ => Q φ x u)
    (hJ₀ : IsTransfer b (V 0) p J₀) (hJ₁ : IsTransfer b (V 1) p J₁)
    {c C c₀ r U Cbar : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < c₀ / (b : ℝ)) (hr : 2 * (c₀ / (b : ℝ)) < r)
    (hU : 0 ≤ U) (hCbar : 0 ≤ Cbar)
    (M W : TorusSite (b * n) → ℝ) (hM : ∀ i, 0 ≤ M i) (hW : ∀ i, 0 ≤ W i)
    (hmove : ∀ e h, M e ≤ Real.exp ((c₀ / (b : ℝ) / 24) * torusDist h e) * M h)
    (hData : ∀ t ∈ Icc (0 : ℝ) 1, SegmentData (V t) p Q G c C c₀ r U Cbar M W)
    (hJb₀ : ∀ φ x y, |J₀ φ x y| ≤ U * kernel (c₀ / b) x (scaleSite b y))
    (hJb₁ : ∀ φ x y, |J₁ φ x y| ≤ U * kernel (c₀ / b) x (scaleSite b y))
    (hJb' : ∀ φ i x y, |sitePartial i (fun ψ => J₀ ψ x y) φ| ≤
      U * (kernel ((c₀ / b) / 2) i (scaleSite b y) * kernel ((c₀ / b) / 2) x (scaleSite b y)))
    (y z : TorusSite n)
    (hΨexp : HasExpGrowth (fun φ => ((J₀ φ)ᵀ * Q φ * J₀ φ) y z))
    (hΨgrad : HasExpGradient (fun φ => ((J₀ φ)ᵀ * Q φ * J₀ φ) y z))
    (hΨ₀ : Integrable (fun φ => ((J₀ φ)ᵀ * Q φ * J₀ φ) y z) (conditionalLaw b (V 1) p))
    (hΨ₁ : Integrable (fun φ => ((J₁ φ)ᵀ * Q φ * J₁ φ) y z) (conditionalLaw b (V 1) p)) :
    let a := c₀ / (b : ℝ)
    |(∫ φ, ((J₁ φ)ᵀ * Q φ * J₁ φ) y z ∂conditionalLaw b (V 1) p) -
      ∫ φ, ((J₀ φ)ᵀ * Q φ * J₀ φ) y z ∂conditionalLaw b (V 0) p| ≤
      Cbar * (C * (b : ℝ) ^ 2 * U ^ 4 *
        (covarianceCost a r + 2 * responseCost a r * responseContractCost a r)) *
        localTwo (a / 24) (fun h => W h * M h) (scaleSite b y) (scaleSite b z) := by
  let a := c₀ / (b : ℝ)
  let Φ := conditionalPotential b (V 0) p
  let E := localTwo (a / 24) (fun h => W h * M h) (scaleSite b y) (scaleSite b z)
  let F₀ (φ : TorusField (b * n)) := ((J₀ φ)ᵀ * Q φ * J₀ φ) y z
  let F₁ (φ : TorusField (b * n)) := ((J₁ φ)ᵀ * Q φ * J₁ φ) y z
  have he (t : ℝ) : conditionalPotential b (V t) p = fun φ => Φ φ + t * G φ := by
    funext φ
    simp only [Φ, conditionalPotential]
    rw [hV t]
    ring
  have h₀ := hData 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hData 1 (right_mem_Icc.mpr zero_le_one)
  have hlaw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasGibbsDensity (fun φ => Φ φ + t * G φ) ∧
        ∀ s, Integrable (fun φ => Real.exp (s * ‖φ‖)) (gibbsLaw fun φ => Φ φ + t * G φ) := by
    rw [← he t]
    exact ⟨(hData t ht).density, (hData t ht).expMoments⟩
  have hcov (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |covariance G F₀ (gibbsLaw fun φ => Φ φ + t * G φ)| ≤
        Cbar * (C * (b : ℝ) ^ 2 * U ^ 4 * covarianceCost a r) * E := by
    rw [← he t]
    have hd := hData t ht
    exact covariance_local hExist hCov hc hC ha hr hU hCbar hd.bounded.hasPolyHigherDerivs hd.hessianGE
      hd.weakInv M W hM hW hmove hGgrad hQ hJ₀.contDiff hd.form hd.formDerivative hJb₀ hJb' hd.gradient y z hΨgrad
  have hf := fixedMean_change hMean h₀.bounded.contDiff.continuous hGexp hΨexp hlaw hcov
  have he₁ : conditionalPotential b (V 1) p = fun φ => Φ φ + G φ := by simpa only [one_mul] using he 1
  rw [← he₁] at hf
  have hv : V 1 = fun φ => V 0 φ + G φ := by simpa only [one_mul] using hV 1
  have ht := transfer_change_local hG h₀.bounded.contDiff hv hJ₀ hJ₁ h₁.density.isProbabilityMeasure
    hC ha hr hU hCbar h₁.classicalInv M W hM hW hmove h₁.form h₁.gradient h₁.hessian hJb₀ hJb₁ hJb' y z
  rw [integral_sub hΨ₁ hΨ₀] at ht
  change |(∫ φ, F₁ φ ∂conditionalLaw b (V 1) p) - ∫ φ, F₀ φ ∂conditionalLaw b (V 0) p| ≤ _
  rw [← sub_add_sub_cancel (∫ φ, F₁ φ ∂conditionalLaw b (V 1) p)
    (∫ φ, F₀ φ ∂conditionalLaw b (V 1) p) (∫ φ, F₀ φ ∂conditionalLaw b (V 0) p)]
  exact ((abs_add_le ..).trans (add_le_add ht hf)).trans_eq (by dsimp only [E, a]; ring)

end Phi44.Proofs.Fresh
