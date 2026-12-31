module

public import Phi44.Proofs.S12.Testing.Pairing
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.S1314.Source.GaussianMean
import Phi44.Proofs.S1314.Source.ObservedMoment
import Phi44.Proofs.S1314.Source.SpinShift
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.OneForm.L2Calculus

/-! The second term in the translated lift at paper lines 4611–4617. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Phi44.Proofs.Source

private theorem average_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype Y] [DecidableEq Y] {μ : Measure X} {η : Measure (Y → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {f : X × (Y → ℝ) → ℂ} (hf : MemLp f 2 (μ.prod η)) :
    let F x := ∫ ξ, f (x, ξ) ∂η
    MemLp F 2 μ ∧ ∫ x, ‖F x‖ ^ 2 ∂μ ≤ ∫ p, ‖f p‖ ^ 2 ∂μ.prod η := by
  intro F
  have hm := hf.aestronglyMeasurable.integral_prod_right'
  have hInt := OneForm.integrableNormSq hf
  have hpt : ∀ᵐ x ∂μ, ‖F x‖ ^ 2 ≤ ∫ ξ, ‖f (x, ξ)‖ ^ 2 ∂η := by
    filter_upwards [hInt.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with x hx hxm
    have hL : MemLp (fun ξ => f (x, ξ)) 2 η :=
      (memLp_two_iff_integrable_sq_norm hxm).mpr hx
    have hh := TwoGrad.complex_variance_eq_sub hL
    have hNon : 0 ≤ ∫ ξ, ‖f (x, ξ) - F x‖ ^ 2 ∂η := integral_nonneg fun _ => sq_nonneg _
    linarith only [hh, hNon]
  have hi : Integrable (fun x => ‖F x‖ ^ 2) μ :=
    hInt.integral_prod_left.mono' (hm.norm.pow _) (hpt.mono fun _ h => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hi, ?_⟩
  rw [integral_prod _ hInt]
  exact integral_mono_ae hi hInt.integral_prod_left hpt

/-- The expected gradients at the two translated means differ in each
coordinate by the displacement scale times the third-derivative size. -/
public theorem lifted_gradient_change (hL : LiftLaw.Stmt) (hD : FlowDomain.Stmt)
    (hCons : ChainConsistency.Stmt) (hDom : TorusGaussianDomination.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g C : ℝ} (hg : 0 < g) (ho : Odd b)
    (hEven : Even (levelSide Q b M 0)) (hSide : 4 ≤ levelSide Q b M 0)
    (hC : 0 < C) (hS : SubGaussianMoments b Q M C mass g M)
    (j : ℕ) (hj : j ≤ M) (hN : 1 < levelSide Q b M j)
    (m : ℕ) (hm : 0 < m) (hm' : m ≤ b ^ j) (l : Fin 4)
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (H : TorusField (levelSide Q b M j) → ℂ)
    (hH : ContDiff ℝ 3 H) (hOdd : ∀ ψ, H (-ψ) = -H ψ)
    (hThird : ∀ ψ xs, ‖derivEntryC 3 H ψ xs‖ ≤ A * envGrowth r 1 xs ψ)
    (hGrad : ∀ y, MemLp (partialAt H y) 2 (levelLaw b Q M mass g j)) :
    let Ch := depthChain b Q M mass g
    let a : TorusSite (Ch.side 0) := m • unitSite l
    let σ := (m : ℝ) / (b : ℝ) ^ j
    let γ y := S12Testing.forwardFromLevel Ch j hj (partialAt H y)
    let K := (80640 * Real.exp (1 / 2) +
      256 * ((C * Real.sqrt 8) ^ 8 + 80640 * Real.exp (1 / 2)) +
      2 * Real.exp (8 ^ 2 * C ^ 2 * Real.exp 1) + 2 * Real.exp 32) *
        ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 8
    ∀ y, let diff φ := γ y (torusShiftField a φ) - γ y φ
      MemLp (γ y) 2 (Ch.extLaw 0) ∧
        (sqNorm (Ch.extLaw 0) (γ y)).toReal ≤ (sqNorm (Ch.extLaw (j + 1)) (partialAt H y)).toReal ∧
        MemLp diff 2 (Ch.extLaw 0) ∧ (sqNorm (Ch.extLaw 0) diff).toReal ≤ (A * σ) ^ 2 * K := by
  intro Ch a σ γ K y diff
  let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
  let ν : Measure (TorusField (Ch.side j)) := Ch.extLaw (j + 1)
  have hDomains := hD b Q M mass g hg
  let : IsProbabilityMeasure μ := hDomains.1.isProbabilityMeasure
  let : IsProbabilityMeasure (levelLaw b Q M mass g j) := (hDomains.2.2.1 j hj).isProbabilityMeasure
  obtain ⟨η, hη, hLaw, hObs⟩ := spin_gaussian_mean hL hD hCons (b := b) (Q := Q) hg j hj
  let B := Ch.spinBlockSum j hj
  let ℓ := (b : ℝ) ^ j
  let P (p : TorusField (Ch.side 0) × TorusField (Ch.side j)) :=
    (fun z => (B *ᵥ p.1) z / ℓ) + p.2
  let S (p : TorusField (Ch.side 0) × TorusField (Ch.side j)) := (torusShiftField a p.1, p.2)
  have hP : MeasurePreserving P (μ.prod η) ν := hObs
  have hT : MeasurePreserving (torusShiftField a) μ μ := spin_shift_preserving mass g a
  have hS' : MeasurePreserving S (μ.prod η) (μ.prod η) := by
    refine ⟨hT.measurable.comp measurable_fst |>.prodMk measurable_snd, ?_⟩
    change (μ.prod η).map (Prod.map (torusShiftField a) id) = μ.prod η
    rw [← Measure.map_prod_map μ η hT.measurable measurable_id, hT.map_eq, Measure.map_id]
  let δ (p : TorusField (Ch.side 0) × TorusField (Ch.side j)) :=
    fun z => ((B *ᵥ torusShiftField a p.1) z - (B *ᵥ p.1) z) / ℓ
  have hδ : Measurable δ := by
    unfold δ a torusShiftField Matrix.mulVec dotProduct
    fun_prop
  have hσ : 0 < σ := div_pos (Nat.cast_pos.mpr hm) (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _)
  have hσ₁ : σ ≤ 1 := (div_le_one (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _)).mpr (by exact_mod_cast hm')
  have hδG (z : TorusSite (Ch.side j)) :
      HasSubgaussianMGF (fun p => δ p z) ⟨σ ^ 2, sq_nonneg σ⟩ (μ.prod η) := by
    have hp : MeasurePreserving Prod.fst (μ.prod η) μ := measurePreserving_fst
    have hs : HasSubgaussianMGF (fun φ => ((B *ᵥ torusShiftField a φ) z - (B *ᵥ φ) z) / ℓ)
        ⟨σ ^ 2, sq_nonneg σ⟩ μ :=
      spinBlock_mean_difference_subGaussian hDom Ch ho hg hEven hSide j hj hN m l z
    exact HasSubgaussianMGF.of_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hs)
  have hpδ (p : TorusField (Ch.side 0) × TorusField (Ch.side j)) : P p + δ p = P (S p) := by
    funext z
    simp only [P, S, δ, Pi.add_apply]
    ring
  have hMoment := observed_gradient_change hC hS j hj hσ hσ₁ hr A hA H hH hOdd hThird
    P δ hP hδ hδG y
  let v : TorusField (Ch.side j) → ℂ := partialAt H y
  let f (p : TorusField (Ch.side 0) × TorusField (Ch.side j)) := v (P (S p)) - v (P p)
  have hf₀ : MemLp (fun p => v (P p)) 2 (μ.prod η) :=
    (hGrad y).comp_measurePreserving hP
  have hf : MemLp f 2 (μ.prod η) := (hf₀.comp_measurePreserving hS').sub hf₀
  have hAvg := average_sq hf
  have hEq (φ : TorusField (Ch.side 0)) :
      γ y φ = ∫ ξ, v (P (φ, ξ)) ∂η := by
    have hgMeas : Measurable (v) :=
      measurable_fderiv_apply_const ℝ H (Pi.single y 1)
    have hcast : Measurable (castField (Ch.extSide_spins j)) := by
      have hc {U V : ℕ} (e : U = V) : Measurable (castField e) := by
        subst V
        exact measurable_id
      exact hc _
    have hM : Measurable (fun ξ => P (φ, ξ)) := hP.measurable.comp (by fun_prop)
    change (∫ ψ, v (castField (Ch.extSide_spins j) ψ) ∂Ch.forwardLaw 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) φ) = _
    rw [← integral_map hcast.aemeasurable hgMeas.aestronglyMeasurable, hLaw φ,
      integral_map hM.aemeasurable hgMeas.aestronglyMeasurable]
  have hAE : (fun φ => ∫ ξ, f (φ, ξ) ∂η) =ᵐ[μ] diff := by
    filter_upwards [(hf₀.integrable (by norm_num)).prod_right_ae, ((hf₀.comp_measurePreserving hS').integrable (by norm_num)).prod_right_ae]
      with φ hφ hshift
    change (∫ ξ, v (P (torusShiftField a φ, ξ)) - v (P (φ, ξ)) ∂η) =
      γ y (torusShiftField a φ) - γ y φ
    change Integrable (fun ξ => v (P (torusShiftField a φ, ξ))) η at hshift
    rw [integral_sub hshift hφ, hEq (torusShiftField a φ), hEq φ]
  have hMem := hAvg.1.ae_eq hAE
  have hAvg₀ := average_sq hf₀
  have hγ : MemLp (γ y) 2 μ := hAvg₀.1.ae_eq (Filter.Eventually.of_forall fun φ => (hEq φ).symm)
  refine ⟨hγ, ?_, hMem, ?_⟩
  · have hJ : (∫ φ, ‖γ y φ‖ ^ 2 ∂μ) ≤ ∫ p, ‖v (P p)‖ ^ 2 ∂μ.prod η := by
      exact (integral_congr_ae (Filter.Eventually.of_forall fun φ =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) (hEq φ))).trans_le hAvg₀.2
    have hv : MemLp v 2 ν := hGrad y
    have hmap : (∫ p, ‖v (P p)‖ ^ 2 ∂μ.prod η) = ∫ z, ‖v z‖ ^ 2 ∂ν := by
      have hvm : AEStronglyMeasurable (fun z => ‖v z‖ ^ 2) ((μ.prod η).map P) := by
        rw [hP.map_eq]
        exact (OneForm.integrableNormSq hv).aestronglyMeasurable
      exact (integral_map hP.measurable.aemeasurable hvm).symm.trans (by rw [hP.map_eq])
    change (∫⁻ φ, ‖γ y φ‖ₑ ^ 2 ∂μ).toReal ≤ (∫⁻ ψ, ‖v ψ‖ₑ ^ 2 ∂ν).toReal
    rw [OneForm.sqNormReal hγ, OneForm.sqNormReal hv]
    exact hJ.trans_eq hmap
  · change (∫⁻ φ, ‖diff φ‖ₑ ^ 2 ∂μ).toReal ≤ _
    rw [OneForm.sqNormReal hMem]
    have hBd : (∫ p, ‖f p‖ ^ 2 ∂μ.prod η) ≤ (A * σ) ^ 2 * K := by
      rw [← mul_assoc]
      calc
        _ = ∫ p, ‖v (P p + δ p) - v (P p)‖ ^ 2 ∂μ.prod η := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun p =>
            congrArg (fun z => ‖v z - v (P p)‖ ^ 2) (hpδ p).symm
        _ ≤ _ := hMoment.2
    exact ((integral_congr_ae (hAE.mono fun _ h => (congrArg (fun z : ℂ => ‖z‖ ^ 2) h).symm)).trans_le hAvg.2).trans hBd

end Phi44.Proofs.Source
