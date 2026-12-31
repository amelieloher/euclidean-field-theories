module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.ChangeOfLaw
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.FormDomain.Multiplier
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Score
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S9.Chain.Coarse

/-!
# Integration by parts under the law given `h_ρ`

Paper `paper/phi44eps.tex`, e.obs.score and e.obs.byparts (lines 6330–6345). Given `h_ρ = k` the law of `η` has with respect to its law under `E_{R,h}` the density `q = e^{U-U'}` with the two energies `U`, `U'`; the
partition function cancels, and `∂ log q = θ⁻¹ Σ_ρ⁻¹ ζ`. Both `q` and `q |∂ log q|²` are bounded, so for `F` in the form domain of `(ρ,k)` the product `F q` is a test function for `U_b`, and the weak equation of
`U_b` gives e.obs.byparts for `ψ = U_b` (`integral_byParts`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.TwoScale

open ObsForm

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- The integral for the law `e^{-U'}` is the integral for the law `e^{-U}` with the density `e^{U-U'}`. -/
private theorem integral_density {X : Type} [Fintype X] {U U' : (X → ℝ) → ℝ} (hU : Continuous U) (hU' : Continuous U') (F : (X → ℝ) → ℝ) :
    ∫ φ, F φ ∂gibbsMeasure U' = ∫ φ, Real.exp (U φ - U' φ) * F φ ∂gibbsMeasure U := by
  have e (W : (X → ℝ) → ℝ) (hW : Continuous W) (u : (X → ℝ) → ℝ) : ∫ k, u k ∂gibbsMeasure W = ∫ k, Real.exp (-W k) * u k := by
    rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [e U' hU', e U hU]
  refine integral_congr_ae (.of_forall fun φ => ?_)
  simp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `Σ_ρ⁻¹ ζ = θ ∂ log q`, and `⟨∇, Σ_R Σ_ρ⁻¹ ζ⟩ = ⟨ζ̂, ∇⟩`. -/
theorem hatNoise_eq (R : ℝ≥0∞) (h k η : M.Fld) (ρ : ℝ) : M.hatNoise ρ R h k η = M.mobility R *ᵥ ((M.mobility (.ofReal ρ))⁻¹ *ᵥ M.noise ρ R h k η) := (Matrix.mulVec_mulVec _ _ _).symm

/-- The two energies: `q = e^{U-U'}` is bounded with `q |∂ log q|²`, and `θ ∂ log q = Σ_ρ⁻¹ ζ`. -/
private theorem exists_energies (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : M.s₀ < ρ) (hρR : .ofReal ρ < R) (k : M.Fld) :
    ∃ (U U' : M.Fld → ℝ) (C : ℝ), ContDiff ℝ 2 U ∧ ContDiff ℝ 2 U' ∧ M.etaLaw R h = gibbsMeasure U ∧ M.etaLaw (.ofReal ρ) k = gibbsMeasure U' ∧ (∀ η, Real.exp (U η - U' η) ≤ C) ∧
      (∀ η, Real.exp (U η - U' η) * normSq (spinGradient U η - spinGradient U' η) ≤ C) ∧
      ∀ η, M.θ • (spinGradient U η - spinGradient U' η) = (M.mobility (.ofReal ρ))⁻¹ *ᵥ M.noise ρ R h k η := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := h0.trans hρ
  have hθ := θ_pos hM
  have hε1 : M.ε < 1 := by linarith [hM.ε_le]
  have hlt : ENNReal.ofReal M.s₀ < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).2 hρ
  have hbk : IsChainBase (.ofReal ρ) k := ⟨ENNReal.ofReal_pos.2 hρ0, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩
  obtain ⟨-, -, -, hU, e, hg⟩ := observationEnergy M.N M.ε M.g M.lam R h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain h0 hb.lt
  obtain ⟨-, -, -, hU', e', hg'⟩ := observationEnergy M.N M.ε M.g M.lam (.ofReal ρ) k M.s₀ hM.ε_nonneg hM.ε_le hM.param hbk h0 hlt
  have hP : (M.window M.s₀ (.ofReal ρ)).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 h0 hlt
  have hT : (M.window M.s₀ R).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 h0 hb.lt
  have hQ : (M.window ρ R).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 hρ0 hρR
  have hadd : M.window M.s₀ R = M.window M.s₀ (.ofReal ρ) + M.window ρ R := Chain.window_add M.ε M.s₀ hρ0 R
  have hPQ : Commute (M.window M.s₀ (.ofReal ρ)) (M.window ρ R) := ObsLaws.commute_window _ _ _ _
  set U := Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h with hUd
  set U' := Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ (.ofReal ρ) k with hUd'
  have hs (η : M.Fld) : spinGradient U η - spinGradient U' η = (M.window M.s₀ R)⁻¹ *ᵥ (η - h) - (M.window M.s₀ (.ofReal ρ))⁻¹ *ᵥ (η - k) := by
    rw [(hg η).1, (hg' η).1]
    exact sub_sub_sub_cancel_right _ _ _
  -- the quotient of the densities
  have hq : ∃ c₀ : ℝ, ∀ η, Real.exp (U η - U' η) =
      Real.exp (c₀ + 1 / 2 * ((η - h) ⬝ᵥ ((M.window M.s₀ R)⁻¹ *ᵥ (η - h))) - 1 / 2 * ((η - k) ⬝ᵥ ((M.window M.s₀ (.ofReal ρ))⁻¹ *ᵥ (η - k)))) := by
    have hlog {S : M.Mat} (hS : S.PosDef) (R' : ℝ≥0∞) (m : M.Fld) (hS' : torusWindowMatrix M.N M.ε M.s₀ R' = S) : ∃ c : ℝ, ∀ η,
        Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R' m η = c - Real.log (torusZ M.N M.ε M.g M.lam M.s₀ η) + 1 / 2 * ((η - m) ⬝ᵥ (S⁻¹ *ᵥ (η - m))) := by
      have hd : 0 < (√((2 * Real.pi) • S).det)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (hS.smul (by positivity : (0 : ℝ) < 2 * Real.pi)).det_pos)
      refine ⟨Real.log (torusZTop M.N M.ε M.g M.lam R' m) - Real.log (√((2 * Real.pi) • S).det)⁻¹, fun η => ?_⟩
      have z1 := ObsEnergy.torusZ_pos hM.param.1 M.ε M.lam M.s₀ η
      have z2 := ObsEnergy.torusZTop_pos hM.param.1 M.ε M.lam R' m
      rw [Phi44Eps.observationEnergy, hS', gaussianDensity, Real.log_mul (div_pos z1 z2).ne' (mul_pos hd (Real.exp_pos _)).ne', Real.log_div z1.ne' z2.ne', Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    obtain ⟨c, hc⟩ := hlog hT R h rfl
    obtain ⟨c', hc'⟩ := hlog hP (.ofReal ρ) k rfl
    refine ⟨c - c', fun η => ?_⟩
    rw [hUd, hUd', hc, hc']
    congr 1
    ring
  obtain ⟨c₀, hq⟩ := hq
  obtain ⟨C, hC⟩ := exists_bound_quotient hP hQ hT hadd hPQ h k c₀
  have hn (v : M.Fld) : 0 ≤ normSq v := Finset.sum_nonneg fun x _ => sq_nonneg _
  refine ⟨U, U', C, hU.of_le (by simp), hU'.of_le (by simp), e, e', fun η => ?_, fun η => ?_, fun η => ?_⟩
  · refine le_trans ?_ (hC η)
    rw [hq]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (le_add_of_nonneg_right (hn _))
  · refine le_trans ?_ (hC η)
    rw [hq, hs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
  · rw [hs, ObsModel.mobility, ObsLaws.inv_smul_smul (ObsLaws.isUnit_det hP) hθ.ne', Matrix.smul_mulVec, ObsModel.noise, score_eq (ObsLaws.isUnit_det hP) (ObsLaws.isUnit_det hT) hadd]

/-- **Integration by parts under the law given `h_ρ = k`** (e.obs.byparts, line 6343) for `ψ = U_b`. The two terms on the left are not split here, since their integrability holds only for almost every `k`. -/
theorem integral_byParts (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : M.s₀ < ρ) (hρR : .ofReal ρ < R) (κ : ℝ) (b k : M.Fld) {F : M.Fld → ℝ} {V : M.Fld → M.Fld}
    (hF : M.HasGradient (.ofReal ρ) k F V) :
    ∫ η, (M.slowGrad R h κ b η ⬝ᵥ (M.mobility R *ᵥ V η) + F η * (M.hatNoise ρ R h k η ⬝ᵥ M.slowGrad R h κ b η)) ∂M.etaLaw (.ofReal ρ) k =
      κ * ∫ η, M.fast R h κ b η * F η ∂M.etaLaw (.ofReal ρ) k := by
  have hθ := θ_pos hM
  obtain ⟨U, U', C, hU, hU', e, e', hC, hC', hs⟩ := exists_energies hM hb hρ hρR k
  have hP : IsProbabilityMeasure (gibbsMeasure U) := e ▸ isProbabilityMeasure_etaLaw hM R h
  have hP' : IsProbabilityMeasure (gibbsMeasure U') := e' ▸ isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  -- the product with the density
  have hprod : M.HasGradient R h (fun η => Real.exp (U η - U' η) * F η) fun η => Real.exp (U η - U' η) • (V η + F η • ((M.mobility (.ofReal ρ))⁻¹ *ᵥ M.noise ρ R h k η)) := by
    have h1 := hasGradient_iff.1 hF
    rw [e'] at h1
    obtain ⟨m1, m2, hin⟩ := h1
    obtain ⟨f', V', hin', h2, h3⟩ := (formDomainChangeOfLaw _ U U' C hU hU' hP hP' hC).2 hC' _ _ hin
    have hac : gibbsMeasure U ≪ gibbsMeasure U' := (FormDomain.gibbsMeasure_ac U).trans (FormDomain.ac_gibbsMeasure hU'.continuous)
    rw [hasGradient_iff, e]
    refine (FormDomain.hasFormGradient_coe hin').congr ?_ ?_
    · filter_upwards [h2, hac.ae_le m1.coeFn_toLp] with η a1 a2
      rw [a1, a2]
    · filter_upwards [h3, hac.ae_le m1.coeFn_toLp, hac.ae_le m2.coeFn_toLp] with η a1 a2 a3
      refine (WithLp.ofLp_injective 2) ?_
      rw [a1, a2, a3, ← hs]
      change _ = M.θ⁻¹ • Real.exp (U η - U' η) • (V η + F η • M.θ • (spinGradient U η - spinGradient U' η))
      have h4 : M.θ⁻¹ • F η • M.θ • (spinGradient U η - spinGradient U' η) = F η • (spinGradient U η - spinGradient U' η) := by
        rw [smul_comm M.θ⁻¹ (F η), smul_smul M.θ⁻¹, inv_mul_cancel₀ hθ.ne', one_smul]
      rw [smul_comm M.θ⁻¹, smul_add M.θ⁻¹, h4]
  have h1 := energy_slowGrad hM hb κ b hprod
  rw [e', integral_density hU.continuous hU'.continuous, integral_density hU.continuous hU'.continuous, ← e]
  refine Eq.trans ?_ (h1.trans ?_)
  · refine integral_congr_ae (.of_forall fun η => ?_)
    simp only [Matrix.mulVec_smul, dotProduct_smul, Matrix.mulVec_add, dotProduct_add, smul_eq_mul, hatNoise_eq, dotProduct_comm (M.mobility R *ᵥ ((M.mobility (.ofReal ρ))⁻¹ *ᵥ M.noise ρ R h k η))]
  · congr 1
    refine integral_congr_ae (.of_forall fun η => ?_)
    ring

end Phi44Eps.Proofs.TwoScale
