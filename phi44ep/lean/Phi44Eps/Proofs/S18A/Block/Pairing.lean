module

public import Phi44Eps.Defs.S16.Response
public import Phi44Eps.Defs.S18A.StaticCorrelation
public import Phi44Eps.Statements.S16.Noise
import Phi44Eps.Proofs.Foundations.GaussianParts.Transition
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Laws.Tower
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S18A.Block.Cutoff
import Phi44Eps.Proofs.S18A.Diffusion.Prediction
import Phi44Eps.Proofs.S18A.ToSpins.Transfer
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The pairing of the fast part with a function of the observation

Paper `paper/phi44eps.tex`, lines 7672–7690 (Step 3 of the proof of Proposition 18.1). Let `Y = Y_b` be the fast part of `X_b` under `E_R` at the rate `κ`, with the slow gradient `∇U`. For `u` in the form domain of the
law of `h_r`, with the gradient `V`,
`κ E_R[Y u(h_r)] = E_R[⟨V(h_r), D_{r,R} E_{r,h_r}[∇U]⟩]` (`pairing`).
Proof: `h_r = A η + ζ` with `A = D_{r,R} D_{s₀,R}⁻¹` and an independent Gaussian `ζ` (e.obs.backward). The function `F(η) = E[u(h_r) | η]` is in the form domain of the law of `η` with the gradient `Aᵀ E[V(h_r) | η]`; one
tests the equation of the slow part with `F`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {M : ObsModel} {r R : ℝ}

section Pair

variable {X : Type} [Fintype X] [DecidableEq X] {μ O : Measure (X → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure O] {K : Kernel (X → ℝ) (X → ℝ)} [IsMarkovKernel K] {A S : Matrix X X ℝ}

/-- **The two ways to integrate over a pair `(A η + ζ, η)`.** -/
private theorem integral_pair (e : O ⊗ₘ K = (μ.prod (centredGaussian S)).map fun p => (0 + A *ᵥ p.1 + p.2, p.1)) {u Y : (X → ℝ) → ℝ} (hu : MemLp u 2 O) (hY : MemLp Y 2 μ) :
    Integrable (fun k => u k * ∫ η, Y η ∂K k) O ∧ Integrable (fun η => Y η * ∫ z, u (0 + A *ᵥ η + z) ∂centredGaussian S) μ ∧
      ∫ k, u k * (∫ η, Y η ∂K k) ∂O = ∫ η, Y η * (∫ z, u (0 + A *ᵥ η + z) ∂centredGaussian S) ∂μ := by
  have hN := ObsEnergy.isGaussian_centredGaussian S
  have hm : Measurable fun p : (X → ℝ) × (X → ℝ) => (0 + A *ᵥ p.1 + p.2, p.1) := by fun_prop
  have hf1 : MeasurePreserving Prod.fst (O ⊗ₘ K) O := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hf2 : MeasurePreserving Prod.snd (O ⊗ₘ K) μ := by
    refine ⟨measurable_snd, ?_⟩
    rw [e, Measure.map_map measurable_snd hm]
    exact Measure.fst_prod
  have hi : Integrable (fun p : (X → ℝ) × (X → ℝ) => u p.1 * Y p.2) (O ⊗ₘ K) := (hu.comp_measurePreserving hf1).integrable_mul (hY.comp_measurePreserving hf2)
  have h1 := Integrable.integral_compProd hi
  have h2 := Measure.integral_compProd hi
  rw [e] at hi
  have h3 := hi.comp_measurable hm
  have h4 := h3.integral_prod_left
  rw [e, integral_map hm.aemeasurable hi.aestronglyMeasurable] at h2
  have h5 := h2.symm.trans (integral_prod _ h3)
  simp only [Function.comp_apply, integral_const_mul, integral_mul_const] at h1 h4 h5
  refine ⟨h1, h4.congr (.of_forall fun η => mul_comm _ _), h5.trans (integral_congr_ae (.of_forall fun η => mul_comm _ _))⟩

/-- The same for a bilinear form of two vectors. -/
private theorem integral_pair_form (e : O ⊗ₘ K = (μ.prod (centredGaussian S)).map fun p => (0 + A *ᵥ p.1 + p.2, p.1)) {V W : (X → ℝ) → X → ℝ} (hV : ∀ x, MemLp (fun k => V k x) 2 O)
    (hW : ∀ x, MemLp (fun η => W η x) 2 μ) (D : Matrix X X ℝ) :
    ∫ k, V k ⬝ᵥ (D *ᵥ fun y => ∫ η, W η y ∂K k) ∂O = ∫ η, (fun x => ∫ z, V (0 + A *ᵥ η + z) x ∂centredGaussian S) ⬝ᵥ (D *ᵥ W η) ∂μ := by
  have h (x y : X) := integral_pair e (hV x) (hW y)
  obtain ⟨c, hc⟩ : ∃ c : X → X → ℝ, ∀ x y, D x y = c x y := ⟨fun x y => D x y, fun _ _ => rfl⟩
  have e1 (a b : X → ℝ) : a ⬝ᵥ (D *ᵥ b) = ∑ x, ∑ y, c x y * (a x * b y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hc]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [e1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (h x y).1.const_mul _,
    integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ((h x y).2.1.congr (.of_forall fun η => mul_comm _ _)).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (h x y).1.const_mul _, integral_finsetSum _ fun y _ => ((h x y).2.1.congr (.of_forall fun η => mul_comm _ _)).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_const_mul, (h x y).2.2]
  exact congrArg _ (integral_congr_ae (.of_forall fun η => mul_comm _ _))

end Pair

/-- The coordinates of the slow gradient are square integrable. -/
theorem memLp_slowGrad (M : ObsModel) (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) (x : TorusSite M.N) : MemLp (fun η => M.slowGrad R h κ b η x) 2 (M.etaLaw R h) := by
  have e : (fun η => M.slowGrad R h κ b η x) = fun η => ∑ y, √κ * (M.mobilityRoot R)⁻¹ x y * ((M.slowPair R h κ b).snd η).ofLp y := by
    funext η
    simp only [ObsModel.slowGrad, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [e]
  exact memLp_finsetSum _ fun y _ => (memLp_coord (M.slowPair R h κ b).snd y).const_mul _

/-- **The pairing identity** (lines 7672–7690). -/
theorem pairing (hM : M.IsAdmissible) (hr : M.s₀ < r) (hrR : r < R) (κ : ℝ) (b : M.Fld) {u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)}
    {V : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)} (h : InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u V) :
    κ * ∫ k, u k * (∫ η, M.fast (.ofReal R) 0 κ b η ∂M.etaLaw (.ofReal r) k) ∂blockObsLaw M.N M.ε M.g M.lam r R =
      ∫ k, (V k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ M.condGrad r (M.slowGrad (.ofReal R) 0 κ b) k) ∂blockObsLaw M.N M.ε M.g M.lam r R := by
  have hr0 := hM.s₀_pos.trans hr
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (hr.trans hrR) (0 : M.Fld)
  have hK := NoiseLayer.isMarkovKernel_obsKernel hM M.s₀ hr0
  have hPo : IsProbabilityMeasure (blockObsLaw M.N M.ε M.g M.lam r R) := ObsVariance.isProbabilityMeasure_obsLaw hM r (.ofReal R) 0
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) 0
  have hθ := (ObsForm.θ_pos hM).ne'
  obtain ⟨D₀, eD₀⟩ : ∃ D₀, D₀ = M.window M.s₀ (.ofReal R) := ⟨_, rfl⟩
  obtain ⟨D, eD⟩ : ∃ D, D = M.window r (.ofReal R) := ⟨_, rfl⟩
  obtain ⟨S, eS⟩ : ∃ S, S = NoiseLayer.backCov M M.s₀ r (.ofReal R) := ⟨_, rfl⟩
  have hD₀ : D₀.PosDef := eD₀ ▸ ((backwardObservation M hM (.ofReal R) 0 hb.chain).1 M.s₀ r hM.s₀_pos hr hle).1
  have hS : S.PosSemidef := eS ▸ NoiseLayer.backCov_posSemidef hM hb.chain hM.s₀_pos hr hle
  have hDp : D.PosSemidef := eD ▸ ObsLaws.posSemidef_window (N := M.N) hM.ε_nonneg hM.ε_le hr0 hle
  have hDs : Dᵀ = D := by simpa using hDp.isHermitian.eq
  have hDA : D₀ * (D * D₀⁻¹)ᵀ = D := by
    have h1 : D₀ᵀ = D₀ := by simpa using hD₀.isHermitian.eq
    have h2 : IsUnit D₀.det := (Matrix.isUnit_iff_isUnit_det _).1 hD₀.isUnit
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h1, hDs, ← mul_assoc, Matrix.mul_nonsing_inv _ h2, one_mul]
  have hN := ObsEnergy.isGaussian_centredGaussian S
  have e : blockObsLaw M.N M.ε M.g M.lam r R ⊗ₘ NoiseLayer.obsKernel M M.s₀ r = ((M.etaLaw (.ofReal R) 0).prod (centredGaussian S)).map fun p => (0 + (D * D₀⁻¹) *ᵥ p.1 + p.2, p.1) := by
    have h1 := NoiseLayer.compProd_backward hM hb.chain hM.s₀_pos hr hle
    simp only [sub_zero, ← eD, ← eD₀, ← eS] at h1
    exact h1
  have hlaw : ((M.etaLaw (.ofReal R) 0).prod (centredGaussian S)).map (fun p => 0 + (D * D₀⁻¹) *ᵥ p.1 + p.2) = blockObsLaw M.N M.ε M.g M.lam r R := by
    have h1 := congrArg (Measure.map Prod.fst) e
    rw [Measure.map_map measurable_fst (by fun_prop)] at h1
    exact h1.symm.trans (Measure.fst_compProd _ _)
  have hY : MemLp (M.fast (.ofReal R) 0 κ b) 2 (M.etaLaw (.ofReal R) 0) := ObsResponse.memLp_fast hM hb κ b
  obtain ⟨U, hU, eU⟩ := ObsForm.exists_etaLaw_eq_gibbsMeasure hM hb
  obtain ⟨-, hU', e', -⟩ := BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR
  obtain ⟨F, V', hF, eF, eV⟩ := ToSpins.exists_transition hU hU'.contDiff eU e' hP hS hlaw h
  -- the equation of the slow part, tested with `F`
  have hG : M.HasGradient (.ofReal R) 0 F fun η => M.θ • (V' η).ofLp := by
    refine ⟨F, V', .rfl, .of_forall fun η => ?_, hF⟩
    simp only [smul_smul, inv_mul_cancel₀ hθ, one_smul, WithLp.toLp_ofLp]
  have key := ObsForm.energy_slowGrad hM hb κ b hG
  have h1 := (integral_pair e (Lp.memLp u) hY).2.2
  have h2 := integral_pair_form e (memLp_coord V) (memLp_slowGrad M (.ofReal R) 0 κ b) D
  simp only [NoiseLayer.obsKernel_apply hM M.s₀ hr0] at h1 h2
  have h3 : ∫ η, M.fast (.ofReal R) 0 κ b η * (∫ z, u (0 + (D * D₀⁻¹) *ᵥ η + z) ∂centredGaussian S) ∂M.etaLaw (.ofReal R) 0 = ∫ η, M.fast (.ofReal R) 0 κ b η * F η ∂M.etaLaw (.ofReal R) 0 := by
    refine integral_congr_ae ?_
    filter_upwards [eF] with η h4
    rw [h4]
  have h4 : ∫ η, (fun x => ∫ z, (V (0 + (D * D₀⁻¹) *ᵥ η + z)).ofLp x ∂centredGaussian S) ⬝ᵥ (D *ᵥ M.slowGrad (.ofReal R) 0 κ b η) ∂M.etaLaw (.ofReal R) 0 =
      M.energy (.ofReal R) 0 (M.slowGrad (.ofReal R) 0 κ b) fun η => M.θ • (V' η).ofLp := by
    refine integral_congr_ae ?_
    filter_upwards [eV] with η h5
    rw [h5, Matrix.mulVec_smul, ← Matrix.smul_mulVec, M.θ_smul_mobility hθ, ← eD₀, Matrix.mulVec_mulVec, hDA, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDs, dotProduct_comm]
  have h5 : blockWindow M.N M.ε r R = D := eD.symm
  rw [h5]
  exact ((congrArg (κ * ·) (h1.trans h3)).trans key.symm).trans (h4.symm.trans h2.symm)

end Phi44Eps.Proofs.BlockCostProof
