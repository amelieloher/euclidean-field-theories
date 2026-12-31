module

public import Phi44.Proofs.P1.Couple.ApplyLink
public import Phi44.Defs.Fnd.Defs
public import Phi44.Defs.S7.FirstEnergy
public import Phi44.Proofs.P1.Couple.FirstRegression
import Phi44.Proofs.P1.Couple.FirstLinkEnergy
import Phi44.Proofs.P1.Couple.LinkEnergy
import Phi44.Proofs.P1.Couple.ObservationKernel
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Covariance
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.S7.Bg.Posterior

/-! The two backward observation links of the tuned torus, paper lines
3287–3297. The spin link has noise covariance (B/64); the block links
have standard Gaussian noise. -/

namespace Phi44.Proofs

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ContDiff

private theorem linobs_hasDensity {X Y : Type} [Fintype X] [Fintype Y]
    (H : (X → ℝ) → ℝ) (hH : Measurable H) (hμ : HasGibbsDensity H)
    (T : Matrix Y X ℝ) (y : Y → ℝ) :
    HasGibbsDensity (fun x => H x + 1 / 2 * ∑ j, ((T *ᵥ x) j - y j) ^ 2) := by
  apply (hasGibbsDensity_iff_integrable _).mpr
  refine hμ.1.mono' ?_ (Eventually.of_forall fun x => ?_)
  · unfold Matrix.mulVec dotProduct
    fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hq : 0 ≤ ∑ j : Y, ((T *ᵥ x) j - y j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    exact Real.exp_le_exp.mpr (by linarith only [hq])

/-- Apply the backward coupling step to a usual block observation. -/
public theorem coupling_apply_block_observation {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hOne : OneLink.Stmt) (T : Matrix Y X ℝ) (C : Matrix X X ℝ) (hC : C.PosDef)
    (H : (X → ℝ) → ℝ) (hH : Measurable H) (hDens : HasGibbsDensity H)
    (P : Measure ((Y → ℝ) × (Y → ℝ))) [IsProbabilityMeasure P]
    (hP : P.map Prod.fst = ((gibbsLaw H).prod (stdGaussianField Y)).map (fun p => T *ᵥ p.1 + p.2))
    (hG : P.map Prod.snd = centredGaussian (T * C * Tᵀ + 1))
    (k smax ε B : ℝ) :
    let V := fun x => H x - 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
    let S := (C⁻¹ + Tᵀ * T)⁻¹
    let A := S * Tᵀ
    ContDiff ℝ ∞ V →
    (∀ φ f : X → ℝ, -k * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ x', f x * sitePartial x (sitePartial x' V) φ * f x') →
    0 < smax → FormLE S (smax • (1 : Matrix X X ℝ)) → 0 < ε →
    (∀ x : X, MemLp (fun z => z x) 2 (gibbsLaw H)) →
    (∀ y : Y, MemLp (fun p => p.1 y) 2 P) →
    (∀ x : X, MemLp (sitePartial x V) 2 (gibbsLaw H)) →
    (∀ u : X → ℝ, ∑ x, u x ^ 2 = 1 →
      (∫⁻ z, ENNReal.ofReal ((∑ x, u x * sitePartial x V z) ^ 2) ∂gibbsLaw H) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal B) →
    ∃ Q : Measure ((X → ℝ) × (X → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = gibbsLaw H ∧ Q.map Prod.snd = centredGaussian C ∧
      ∀ v, eLpNorm (fun p => v ⬝ᵥ (p.1 - p.2)) 2 Q ≤
        (ENNReal.ofReal ε + ENNReal.ofReal smax * ENNReal.ofReal B) *
          ENNReal.ofReal (Real.sqrt (∑ z, v z ^ 2)) +
        eLpNorm (fun p => (Aᵀ *ᵥ v) ⬝ᵥ (p.1 - p.2)) 2 P := by
  intro V S A hV hcurv hs hform hε hL hU hgrad hscore
  let D := T * C * Tᵀ + 1
  obtain ⟨hPpos, hDpos, hCeq, _⟩ := gaussianObservationCovariance X Y C T hC
  have hSpos : S.PosDef := hPpos.inv
  obtain ⟨κ, hκ, hκlaw, hκmixture⟩ := coupling_standard_observation_kernel H hH hDens T
  have hMixture : κ ∘ₘ (P.map Prod.fst) = gibbsLaw H := by rw [hP]; exact hκmixture
  have hprec : S⁻¹ = C⁻¹ + Tᵀ * T :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPpos.isUnit)
  have he (y : Y → ℝ) : S⁻¹ *ᵥ (A *ᵥ y) = Tᵀ *ᵥ y := by
    change S⁻¹ *ᵥ ((S * Tᵀ) *ᵥ y) = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_left S Tᵀ
      ((Matrix.isUnit_iff_isUnit_det S).mp hSpos.isUnit)]
  have hlink (y : Y → ℝ) := coupling_block_link_energy C S T
    hSpos.inv.isHermitian.isSymm.eq hprec H y (A *ᵥ y) (he y)
  have hk (y : Y → ℝ) : κ y = linkLaw S V (A *ᵥ y) := (hκlaw y).trans (hlink y).1.symm
  have hden (y : Y → ℝ) : HasGibbsDensity (fun x =>
      1 / 2 * ((x - A *ᵥ y) ⬝ᵥ (S⁻¹ *ᵥ (x - A *ᵥ y))) + V x) :=
    (hlink y).2.mpr (linobs_hasDensity H hH hDens T y)
  exact coupling_apply_backward_link hOne P A D S C V hDpos.posSemidef hSpos hC.posSemidef
    hCeq hG κ _ hMixture hk hden hV hcurv hs hform hε hL hU hgrad hscore

/-- The first backward step uses the separately normalized spin posterior. -/
public theorem coupling_apply_first_observation {N : ℕ} [NeZero N] (hOne : OneLink.Stmt)
    (mass g : ℝ) (hg : 0 < g) (C : Matrix (TorusSite N) (TorusSite N) ℝ) (hC : C.PosDef)
    (P : Measure (TorusField N × TorusField N)) [IsProbabilityMeasure P]
    (hP : P.map Prod.fst = firstObservationLaw N mass g)
    (hG : P.map Prod.snd = centredGaussian
      (smoothing N * C * smoothing N + (64 : ℝ)⁻¹ • smoothing N))
    (k smax ε B : ℝ) :
    let V := fun x => gibbsEnergy N mass g x - 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
    let S := (C⁻¹ + (64 : ℝ) • smoothing N)⁻¹
    let A := (64 : ℝ) • S
    ContDiff ℝ ∞ V →
    (∀ φ f : TorusField N, -k * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ x', f x * sitePartial x (sitePartial x' V) φ * f x') →
    0 < smax → FormLE S (smax • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) → 0 < ε →
    (∀ x, MemLp (fun z : TorusField N => z x) 2 (torusGibbs N mass g)) →
    (∀ y, MemLp (fun p : TorusField N × TorusField N => p.1 y) 2 P) →
    (∀ x, MemLp (sitePartial x V) 2 (torusGibbs N mass g)) →
    (∀ u : TorusField N, ∑ x, u x ^ 2 = 1 →
      (∫⁻ z, ENNReal.ofReal ((∑ x, u x * sitePartial x V z) ^ 2) ∂torusGibbs N mass g) ^
        (1 / 2 : ℝ) ≤ ENNReal.ofReal B) →
    ∃ Q : Measure (TorusField N × TorusField N), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = torusGibbs N mass g ∧ Q.map Prod.snd = centredGaussian C ∧
      ∀ v, eLpNorm (fun p => v ⬝ᵥ (p.1 - p.2)) 2 Q ≤
        (ENNReal.ofReal ε + ENNReal.ofReal smax * ENNReal.ofReal B) *
          ENNReal.ofReal (Real.sqrt (∑ z, v z ^ 2)) +
        eLpNorm (fun p => (Aᵀ *ᵥ v) ⬝ᵥ (p.1 - p.2)) 2 P := by
  intro V S A hV hcurv hs hform hε hL hU hgrad hscore
  let D := smoothing N * C * smoothing N + (64 : ℝ)⁻¹ • smoothing N
  obtain ⟨hDpos, hPpos, hSpos, hCeq⟩ :=
    coupling_first_regression_covariance C (smoothing N) hC (referenceMatricesPosDef N).1
  obtain ⟨κ, hκ, hκlaw, hκmixture⟩ := coupling_first_observation_kernel N mass g hg
  have hMixture : κ ∘ₘ (P.map Prod.fst) = torusGibbs N mass g := by rw [hP]; exact hκmixture
  have hprec : S⁻¹ = C⁻¹ + (64 : ℝ) • smoothing N :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPpos.isUnit)
  have he (y : TorusField N) : S⁻¹ *ᵥ (A *ᵥ y) = (64 : ℝ) • y := by
    change S⁻¹ *ᵥ (((64 : ℝ) • S) *ᵥ y) = _
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hSpos.isUnit), Matrix.one_mulVec]
  have hlink (y : TorusField N) := coupling_first_link_energy mass g C S
    hSpos.inv.isHermitian.isSymm.eq hprec y (A *ᵥ y) (he y)
  have hk (y : TorusField N) : κ y = linkLaw S V (A *ᵥ y) := (hκlaw y).trans (hlink y).1.symm
  have hden (y : TorusField N) : HasGibbsDensity (fun x =>
      1 / 2 * ((x - A *ᵥ y) ⬝ᵥ (S⁻¹ *ᵥ (x - A *ᵥ y))) + V x) := by
    apply (hlink y).2.mpr
    apply (hasGibbsDensity_iff_integrable _).mpr
    have hi := (firstObservationPosterior N mass g hg).2.1 y
    convert hi using 1
    funext x
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact coupling_apply_backward_link hOne P A D S C V hDpos.posSemidef hSpos hC.posSemidef
    hCeq hG κ _ hMixture hk hden hV hcurv hs hform hε hL hU hgrad hscore

end Phi44.Proofs
