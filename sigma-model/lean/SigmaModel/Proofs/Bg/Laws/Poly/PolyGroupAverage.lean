module

public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging local polynomials

Coefficient integration keeps the same finite sites, and right invariance gives
pointwise invariance. The averaging in Paper 1, L6582 and L6623, contracts the
approximation error in L².
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

private theorem integratePolynomial {σ G 𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (haar : Measure G) [IsFiniteMeasure haar] (P : MvPolynomial σ C(G, 𝕜)) :
    ∃ p : MvPolynomial σ 𝕜, ∀ x : σ → 𝕜,
      p.eval x = ∫ g, P.eval₂ (ContinuousMap.evalAlgHom 𝕜 𝕜 g).toRingHom x ∂haar := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d (∫ g, P.coeff d g ∂haar), fun x => ?_⟩
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial, MvPolynomial.eval₂_eq,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ContinuousMap.evalAlgHom_apply]
  change (∑ d ∈ P.support, (∫ g, P.coeff d g ∂haar) * ∏ i ∈ d.support, x i ^ d i) =
    ∫ g, ∑ d ∈ P.support, P.coeff d g * ∏ i ∈ d.support, x i ^ d i ∂haar
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun d _ => (integral_mul_const _ _).symm
  · intro d _
    exact ((P.coeff d).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem apply_coordinate_eq_sum {n : ℕ} (U : Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : Amb n) (i : Fin n) :
    U v i = ∑ j : Fin n, v j * U (EuclideanSpace.basisFun (Fin n) ℝ j) i := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let L := (EuclideanSpace.projₗ i).comp U.toLinearEquiv.toLinearMap
  have h := congrArg L (b.sum_repr v)
  change L v = _
  rw [← h, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

private noncomputable def rotationCoeff {G 𝕜 : Type*} [TopologicalSpace G] [RCLike 𝕜] {n : ℕ}
    (ρ : G → Amb n ≃ₗᵢ[ℝ] Amb n) (hρ : ∀ v, Continuous fun g => ρ g v)
    (i j : Fin n) : C(G, 𝕜) :=
  ⟨fun g => RCLike.ofReal (ρ g (EuclideanSpace.basisFun (Fin n) ℝ j) i),
    RCLike.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp (hρ _))⟩

private noncomputable def substituteRotation {ι G 𝕜 : Type*}
    [TopologicalSpace G] [RCLike 𝕜] {n : ℕ}
    (ρ : G → Amb n ≃ₗᵢ[ℝ] Amb n) (hρ : ∀ v, Continuous fun g => ρ g v)
    (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜) : MvPolynomial (I × Fin n) C(G, 𝕜) :=
  p.eval₂ (MvPolynomial.C.comp (algebraMap 𝕜 C(G, 𝕜))) fun i =>
    ∑ j : Fin n, MvPolynomial.X (i.1, j) * MvPolynomial.C (rotationCoeff ρ hρ i.2 j)

private theorem substituteRotation_apply {ι G 𝕜 : Type*}
    [TopologicalSpace G] [RCLike 𝕜] {n : ℕ}
    (ρ : G → Amb n ≃ₗᵢ[ℝ] Amb n) (hρ : ∀ v, Continuous fun g => ρ g v)
    (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜) (g : G) (q : Config ι n) :
    (substituteRotation ρ hρ I p).eval₂ (ContinuousMap.evalAlgHom 𝕜 𝕜 g).toRingHom
      (fun i => RCLike.ofReal ((q i.1 : Amb n) i.2)) =
      spinPolynomial I p (rotConfig (ρ g) q) := by
  let E := MvPolynomial.eval₂Hom (ContinuousMap.evalAlgHom 𝕜 𝕜 g).toRingHom
    (fun i : I × Fin n => RCLike.ofReal ((q i.1 : Amb n) i.2))
  let Cg : 𝕜 →+* MvPolynomial (I × Fin n) C(G, 𝕜) :=
    MvPolynomial.C.comp (algebraMap 𝕜 C(G, 𝕜))
  have hc : E.comp Cg = RingHom.id 𝕜 := by
    ext c
    simp [E, Cg]
  change E (p.eval₂ Cg _) = _
  rw [MvPolynomial.hom_eval₂, hc]
  unfold spinPolynomial
  congr 1
  funext i
  simp only [E, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
  change (∑ j : Fin n, (RCLike.ofReal ((q i.1 : Amb n) j) : 𝕜) *
      RCLike.ofReal (ρ g (EuclideanSpace.basisFun (Fin n) ℝ j) i.2)) =
    RCLike.ofReal (ρ g (q i.1) i.2)
  simp_rw [← RCLike.ofReal_mul, ← RCLike.ofReal_sum, ← apply_coordinate_eq_sum]

private theorem continuous_evalWithCoefficients {σ G X 𝕜 : Type*} [RCLike 𝕜]
    [TopologicalSpace G] [TopologicalSpace X] (P : MvPolynomial σ C(G, 𝕜))
    (x : σ → C(X, 𝕜)) :
    Continuous (fun z : G × X =>
      P.eval₂ (ContinuousMap.evalAlgHom 𝕜 𝕜 z.1).toRingHom (fun i => x i z.2)) := by
  simp only [MvPolynomial.eval₂_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    ContinuousMap.evalAlgHom_apply]
  refine continuous_finsetSum P.support fun d _ =>
    ((P.coeff d).continuous.comp continuous_fst).mul ?_
  exact continuous_finsetProd d.support fun i _ =>
    ((x i).continuous.comp continuous_snd).pow (d i)

private theorem continuous_rotatedPolynomial {ι G 𝕜 : Type*}
    [TopologicalSpace G] [RCLike 𝕜] {n : ℕ}
    (ρ : G → Amb n ≃ₗᵢ[ℝ] Amb n) (hρ : ∀ v, Continuous fun g => ρ g v)
    (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜) :
    Continuous (fun z : G × Config ι n => spinPolynomial I p (rotConfig (ρ z.1) z.2)) := by
  let x (i : I × Fin n) : C(Config ι n, 𝕜) :=
    ⟨fun q => RCLike.ofReal ((q i.1 : Amb n) i.2),
      RCLike.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i.2).comp
        (continuous_subtype_val.comp (continuous_apply (i.1 : ι))))⟩
  have heq (z : G × Config ι n) :
      (substituteRotation ρ hρ I p).eval₂ (ContinuousMap.evalAlgHom 𝕜 𝕜 z.1).toRingHom
        (fun i => x i z.2) = spinPolynomial I p (rotConfig (ρ z.1) z.2) :=
    substituteRotation_apply ρ hρ I p z.1 z.2
  rw [← funext heq]
  exact continuous_evalWithCoefficients (substituteRotation ρ hρ I p) x

private theorem integral_norm_sq_le {G 𝕜 : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [RCLike 𝕜]
    (haar : Measure G) [IsProbabilityMeasure haar] {f : G → 𝕜} (hf : Continuous f) :
    ‖∫ g, f g ∂haar‖ₑ ^ (2 : ℝ) ≤ ∫⁻ g, ‖f g‖ₑ ^ (2 : ℝ) ∂haar := by
  have hconv : ConvexOn ℝ Set.univ (fun x : 𝕜 => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hint : Integrable (fun g => ‖f g‖ ^ 2) haar :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := hconv.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hint
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at h'
  simpa only [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)] using h'

private theorem average_sub_eLpNorm_le {X G 𝕜 : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (haar : Measure G) [IsProbabilityMeasure haar] (μ : Measure X) [IsFiniteMeasure μ]
    (act : G → X → X) (hμ : ∀ g, MeasurePreserving (act g) μ μ)
    (A B : X → 𝕜) (hA : Continuous A) (hB : Continuous B)
    (K : G × X → 𝕜) (hK : Continuous K) (hKA : ∀ g x, K (g, x) = A (act g x))
    (hKB : ∀ x, B x = ∫ g, K (g, x) ∂haar)
    (F : X → 𝕜) (hF : MemLp F 2 μ) (hinv : ∀ g, (fun x => F (act g x)) =ᵐ[μ] F) :
    eLpNorm (fun x => B x - F x) 2 μ ≤ eLpNorm (fun x => A x - F x) 2 μ := by
  let f := hF.aestronglyMeasurable.mk F
  have hf : StronglyMeasurable f := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have he : F =ᵐ[μ] f := hF.aestronglyMeasurable.ae_eq_mk
  have hfe (g : G) : (fun x => f (act g x)) =ᵐ[μ] f :=
    ((hμ g).quasiMeasurePreserving.ae_eq_comp he).symm.trans ((hinv g).trans he)
  rw [eLpNorm_congr_ae (he.mono fun x hx => congrArg (B x - ·) hx),
    eLpNorm_congr_ae (he.mono fun x hx => congrArg (A x - ·) hx)]
  change eLpNorm (B - f) 2 μ ≤ eLpNorm (A - f) 2 μ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      (hB.aestronglyMeasurable.sub hf.aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      (hA.aestronglyMeasurable.sub hf.aestronglyMeasurable)]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hj : Measurable (fun z : X × G => ‖K (z.2, z.1) - f z.1‖ₑ ^ (2 : ℝ)) :=
    ((hK.measurable.comp measurable_swap).sub (hf.measurable.comp measurable_fst)).enorm.pow_const _
  calc
    ∫⁻ x, ‖B x - f x‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, ∫⁻ g, ‖K (g, x) - f x‖ₑ ^ (2 : ℝ) ∂haar ∂μ := by
        refine lintegral_mono fun x => ?_
        have hc : Continuous (fun g => K (g, x)) :=
          hK.comp (continuous_id.prodMk continuous_const)
        have hiK := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          (μ := haar)
        have hi : B x - f x = ∫ g, K (g, x) - f x ∂haar := by
          rw [integral_sub hiK (integrable_const _), ← hKB x]
          simp
        rw [hi]
        exact integral_norm_sq_le haar (hc.sub continuous_const)
    _ = ∫⁻ g, ∫⁻ x, ‖K (g, x) - f x‖ₑ ^ (2 : ℝ) ∂μ ∂haar :=
      lintegral_lintegral_swap hj.aemeasurable
    _ = ∫⁻ x, ‖A x - f x‖ₑ ^ (2 : ℝ) ∂μ := by
      have hs (g : G) :
          ∫⁻ x, ‖K (g, x) - f x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ‖A x - f x‖ₑ ^ (2 : ℝ) ∂μ := by
        calc
          _ = ∫⁻ x, ‖A (act g x) - f (act g x)‖ₑ ^ (2 : ℝ) ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [hfe g] with x hx
            rw [hKA, hx]
          _ = _ := (hμ g).lintegral_comp
            ((hA.measurable.sub hf.measurable).enorm.pow_const _)
      simp_rw [hs, lintegral_const, measure_univ, mul_one]

theorem PolyGroupAverage.proof : PolyGroupAverage.Stmt := by
  intro ι 𝕜 G _ _ _ _ _ _ _ _ _ _ haar _ _ n ρ hmul hρ I p
  obtain ⟨p', hp'⟩ := integratePolynomial haar (substituteRotation ρ hρ I p)
  have heval (q : Config ι n) :
      spinPolynomial I p' q = ∫ g, spinPolynomial I p (rotConfig (ρ g) q) ∂haar := by
    change p'.eval (fun i => RCLike.ofReal ((q i.1 : Amb n) i.2)) =
      ∫ g, spinPolynomial I p (rotConfig (ρ g) q) ∂haar
    simpa only [substituteRotation_apply] using
      hp' (fun i => RCLike.ofReal ((q i.1 : Amb n) i.2))
  refine ⟨p', heval, ?_, ?_⟩
  · intro h q
    have hrot (g : G) : rotConfig (ρ g) (rotConfig (ρ h) q) = rotConfig (ρ (g * h)) q := by
      funext x
      exact Subtype.ext (hmul g h (q x)).symm
    rw [heval, heval]
    simp_rw [hrot]
    exact integral_mul_right_eq_self (fun g => spinPolynomial I p (rotConfig (ρ g) q)) h
  · intro μ _ F hF hμ hinv
    exact average_sub_eLpNorm_le haar μ (fun g => rotConfig (ρ g)) hμ
      (spinPolynomial I p) (spinPolynomial I p')
      (PolyDense.continuous_spinPolynomial I p) (PolyDense.continuous_spinPolynomial I p')
      _ (continuous_rotatedPolynomial ρ hρ I p) (fun _ _ => rfl) heval F hF hinv

end SigmaModel.Bg
