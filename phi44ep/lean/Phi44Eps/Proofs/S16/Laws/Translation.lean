module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Laws.Response
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Translations of the torus

Paper `paper/phi44eps.tex`, lines 6262, 7146, 7158, 7258, 7552 and 7892. The target is `responseTranslation`. The interaction and the windows are convolution operators, so the law of the
field and that of the noise are invariant under translations, up to the translation of the source; hence so is the law of an observation. The mobility `Σ_R` is a convolution operator, and
the response follows with `Response.lean`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder InnerProductSpace

namespace Phi44Eps.Proofs

namespace ObsLaws

/-- A centred Gaussian law is invariant under the permutations of the sites that preserve its covariance. -/
private theorem centredGaussian_perm {X : Type} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (e : X ≃ X) (he : ∀ x y, S (e x) (e y) = S x y) :
    (centredGaussian S).map (fun ζ x => ζ (e x)) = centredGaussian S := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  refine map_eq_centredGaussian (by fun_prop) ⟨fun I => ?_⟩ (fun x => ?_) hS fun x y => ?_
  · let L : (X → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) (e x)
    have h1 : HasGaussianLaw (fun ζ : X → ℝ => ζ) (centredGaussian S) := ⟨measurable_id.aemeasurable, by rwa [Measure.map_id']⟩
    exact h1.map L
  · have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := WithLp.measurable_ofLp 2 _
    rw [centredGaussian, integral_map hm.aemeasurable (measurable_pi_apply (e x)).aestronglyMeasurable]
    have h2 : Integrable (fun ζ : EuclideanSpace ℝ X => ζ) (multivariateGaussian 0 S) := (IsGaussian.memLp_id (multivariateGaussian 0 S) 1 (by simp)).integrable le_rfl
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (e x)).integral_comp_comm h2
    rw [integral_id_multivariateGaussian] at h3
    exact h3
  · rw [centredGaussian_cov hS, he]

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The law of the field at the translated source. -/
private theorem cutLawTop_translate (R : ℝ≥0∞) (h : TorusField N) (a : TorusSite N) :
    (torusCutLawTop N ε g lam R h).map (fun φ x => φ (x + a)) = torusCutLawTop N ε g lam R fun x => h (x + a) := by
  refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) g (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h).trans ?_
  have e : (torusMatrix N ε lam (torusCutKernelTop N ε R)).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam (torusCutKernelTop N ε R) := by
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
  rw [e]
  rfl

theorem window_translate (s : ℝ) (R : ℝ≥0∞) (a x y : TorusSite N) : torusWindowMatrix N ε s R (x + a) (y + a) = torusWindowMatrix N ε s R x y := by
  simp only [torusWindowMatrix, add_sub_add_right_eq_sub]

/-- The law of an observation at the translated source. -/
theorem obsLaw_translate (hg : 0 < g) {s : ℝ} {R : ℝ≥0∞} (hS : (torusWindowMatrix N ε s R).PosSemidef) (h : TorusField N) (a : TorusSite N) :
    (torusObsLaw N ε g lam s R h).map (fun k x => k (x + a)) = torusObsLaw N ε g lam s R fun x => h (x + a) := by
  set S := torusWindowMatrix N ε s R with hSdef
  have hμ := isProbabilityMeasure_cutLawTop (N := N) (ε := ε) (lam := lam) hg R h
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have hτ : Measurable fun (k : TorusField N) x => k (x + a) := by fun_prop
  have hF (h : TorusField N) : Measurable fun p : TorusField N × TorusField N => h + S *ᵥ p.1 + p.2 :=
    (by fun_prop : Continuous fun p : TorusField N × TorusField N => h + S *ᵥ p.1 + p.2).measurable
  have h1 : (centredGaussian S).map (fun (ζ : TorusField N) x => ζ (x + a)) = centredGaussian S :=
    centredGaussian_perm hS (Equiv.addRight a) fun x y => window_translate s R a x y
  rw [ObsEnergy.torusObsLaw_eq_map, ObsEnergy.torusObsLaw_eq_map, Measure.map_map hτ (hF h), ← cutLawTop_translate, ← hSdef]
  conv_rhs => rw [← h1]
  rw [Measure.map_prod_map _ _ hτ hτ, Measure.map_map (hF _) (hτ.prodMap hτ)]
  congr 1
  funext p x
  simp only [Function.comp_apply, Prod.map, Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 2
  refine (Equiv.sum_comp (Equiv.addRight a) fun y => S (x + a) y * p.1 y).symm.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Equiv.coe_addRight, hSdef, window_translate]

/-! ### The response as a form in `L²` -/

private theorem toL2_coe {E : Type*} [MeasurableSpace E] {μ : Measure E} {F : E → ℝ} (hF : MemLp F 2 μ) : toL2 μ F =ᵐ[μ] F := by
  rw [toL2, dite_eq_left hF]
  exact hF.coeFn_toLp

private theorem response_eq_inner {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld} {κ : ℝ} {b b' : M.Fld} (hb : MemLp (M.centred R h b) 2 (M.etaLaw R h))
    (hb' : MemLp (M.centred R h b') 2 (M.etaLaw R h)) :
    M.response R h κ b b' = ⟪toL2 (M.etaLaw R h) (M.centred R h b),
      toL2 (M.etaLaw R h) (M.centred R h b') - diffusionResolvent (M.energyRoot R) (M.etaLaw R h) κ (toL2 (M.etaLaw R h) (M.centred R h b'))⟫_ℝ := by
  rw [ObsModel.response, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2_coe hb, toL2_coe hb', Lp.coeFn_sub (toL2 (M.etaLaw R h) (M.centred R h b')) (diffusionResolvent (M.energyRoot R) (M.etaLaw R h) κ (toL2 (M.etaLaw R h) (M.centred R h b')))]
    with η h1 h2 h3
  rw [h1, h3, Pi.sub_apply, h2, ObsModel.fast, ObsModel.slow_eq_resolvent]
  exact mul_comm _ _

end ObsLaws

/-- **Translation** (`Phi44Eps.ResponseTranslation.Stmt`). -/
theorem responseTranslation : Phi44Eps.ResponseTranslation.Stmt := by
  intro M hM R h hb a
  have hg := hM.param
  have hlaw (s : ℝ) (hs : 0 < s) (hsR : .ofReal s ≤ R) : (M.obsLaw s R h).map (fun k x => k (x + a)) = M.obsLaw s R fun x => h (x + a) :=
    ObsLaws.obsLaw_translate hg.1 (ObsLaws.posSemidef_window hM.ε_nonneg hM.ε_le hs hsR) h a
  refine ⟨hlaw, fun κ hκ x y => ?_⟩
  have hb' : M.IsBase R fun z => h (z + a) := ⟨⟨hb.chain.pos, fun hR => funext fun z => by rw [hb.chain.source_eq_zero hR]; rfl⟩, hb.lt⟩
  have hprob (k : M.Fld) : IsProbabilityMeasure (M.etaLaw R k) := ObsLaws.isProbabilityMeasure_obsLaw hg.1 M.s₀ R k
  have hc {k : M.Fld} (hk : M.IsBase R k) (b : M.Fld) : MemLp (M.centred R k b) 2 (M.etaLaw R k) :=
    ((obsCovariance M hM R k hk).1 b 2 (by simp)).sub (memLp_const _)
  let e : TorusSite M.N ≃ TorusSite M.N := Equiv.addRight a
  have hμ : (M.etaLaw R fun z => h (z + a)) = (M.etaLaw R h).map (ObsLaws.permField e) := (hlaw M.s₀ hM.s₀_pos hb.lt.le).symm
  have hθ := ObsLaws.θ_pos hM
  have hS : (M.mobility R).PosSemidef :=
    (ObsLaws.posSemidef_window hM.ε_nonneg hM.ε_le hM.s₀_pos hb.lt.le).smul (inv_nonneg.2 hθ.le)
  have hB : (M.energyRoot R)ᵀ * M.energyRoot R = (M.θ * M.θ) • M.mobility R := by
    have h1 : (M.mobilityRoot R)ᵀ = M.mobilityRoot R :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M.mobility R))).isHermitian
    rw [ObsModel.energyRoot, Matrix.transpose_smul, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    exact congrArg _ (CFC.sqrt_mul_sqrt_self _ hS.nonneg)
  have hinv (x y : TorusSite M.N) : ((M.energyRoot R)ᵀ * M.energyRoot R) (e x) (e y) = ((M.energyRoot R)ᵀ * M.energyRoot R) x y := by
    rw [hB]
    exact congrArg (fun t => M.θ * M.θ * (M.θ⁻¹ * t)) (ObsLaws.window_translate M.s₀ R a x y)
  -- the observables
  have hobs (z : TorusSite M.N) (η : M.Fld) : M.obs (Pi.single z 1) (ObsLaws.permField e η) = M.obs (Pi.single (z + a) 1) η := by
    rw [ObsModel.obs, ObsModel.obs, single_one_dotProduct, single_one_dotProduct]
    rfl
  have hcen (z : TorusSite M.N) (η : M.Fld) : M.centred R (fun z => h (z + a)) (Pi.single z 1) (ObsLaws.permField e η) = M.centred R h (Pi.single (z + a) 1) η := by
    rw [ObsModel.centred, ObsModel.centred, hobs, hμ,
      integral_map (ObsLaws.permField e).continuous.measurable.aemeasurable (hμ ▸ ((obsCovariance M hM R _ hb').1 (Pi.single z 1) 2 (by simp)).aestronglyMeasurable)]
    simp only [hobs]
  have hrep (z : TorusSite M.N) : (fun η => toL2 (M.etaLaw R fun z => h (z + a)) (M.centred R (fun z => h (z + a)) (Pi.single z 1)) (ObsLaws.permField e η)) =ᵐ[M.etaLaw R h]
      toL2 (M.etaLaw R h) (M.centred R h (Pi.single (z + a) 1)) := by
    have h1 := ObsLaws.toL2_coe (hc hb' (Pi.single z 1))
    have h2 : ∀ᵐ η ∂(M.etaLaw R h).map (ObsLaws.permField e), toL2 (M.etaLaw R fun z => h (z + a)) (M.centred R (fun z => h (z + a)) (Pi.single z 1)) η =
        M.centred R (fun z => h (z + a)) (Pi.single z 1) η := hμ ▸ h1
    filter_upwards [ae_of_ae_map (ObsLaws.permField e).continuous.measurable.aemeasurable h2, ObsLaws.toL2_coe (hc hb (Pi.single (z + a) 1))] with η h3 h4
    rw [h3, h4, hcen]
  rw [ObsModel.responseMat, ObsModel.responseMat, ObsLaws.response_eq_inner (hc hb' _) (hc hb' _), ObsLaws.response_eq_inner (hc hb _) (hc hb _)]
  exact ObsLaws.inner_response_perm e hinv hμ hκ (hrep x) (hrep y)

end Phi44Eps.Proofs
