module

public import Phi44Eps.Proofs.S17.Lower.Gradient
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Order.Rate
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing

/-!
# The first two terms of the two-scale identity, by the inequality of Cauchy and Schwarz

Paper `paper/phi44eps.tex`, Step 3, lines 7018–7022. For a test vector `v` with `E_{R,h}[Γ_{κ'}^{ρ,h_ρ}[v]] ≤ G₀` the terms `E[Γ_{κ'}^{ρ,h_ρ}(v,b)]` and `E[𝒟_{ρ,h_ρ}(U'_v,U_b)]` are at most
`G₀^{1/2} Γ_κ^{R,h}[b]^{1/2}` and `(κ'G₀)^{1/2} 𝒟_{R,h}(U_b)^{1/2}`, and `E[𝒟_{ρ,h_ρ}(U'_v)] ≤ κ'G₀` (`terms_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {M : ObsModel}

private theorem abs_le_of_quad {a b c : ℝ} (ha : 0 ≤ a) (h : ∀ t : ℝ, 0 ≤ t * t * a + 2 * t * c + b) : |c| ≤ √a * √b := by
  have h1 := discrim_le_zero (a := a) (b := 2 * c) (c := b) fun t => by linarith [h t]
  rw [discrim] at h1
  rw [← Real.sqrt_mul ha]
  exact Real.abs_le_sqrt (by linarith only [h1])

/-- The inequality of Cauchy and Schwarz for a mean of forms. -/
theorem abs_integral_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f A B : Ω → ℝ} (hA0 : ∀ᵐ x ∂μ, 0 ≤ A x) (hB0 : ∀ᵐ x ∂μ, 0 ≤ B x) (hA : Integrable A μ) (hB : Integrable B μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ √(A x) * √(B x)) : |∫ x, f x ∂μ| ≤ √(∫ x, A x ∂μ) * √(∫ x, B x ∂μ) := by
  have hroot {A : Ω → ℝ} (h0 : ∀ᵐ x ∂μ, 0 ≤ A x) (hA : Integrable A μ) : MemLp (fun x => √(A x)) 2 μ ∧ ∫ x, √(A x) ^ 2 ∂μ = ∫ x, A x ∂μ := by
    have e : (fun x => √(A x) ^ 2) =ᵐ[μ] A := h0.mono fun x hx => Real.sq_sqrt hx
    exact ⟨(memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable)).2 (hA.congr e.symm), integral_congr_ae e⟩
  obtain ⟨a1, a2⟩ := hroot hA0 hA
  obtain ⟨b1, b2⟩ := hroot hB0 hB
  have h1 := (le_abs_self _).trans (TwoScale.abs_integral_mul_le a1 b1)
  rw [a2, b2] at h1
  exact (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) (a1.integrable_mul b1) h).trans h1)

section Pointwise

variable {R : ℝ≥0∞} {h : M.Fld}

theorem abs_response_le (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (v b : M.Fld) : |M.response R h κ v b| ≤ √(M.response R h κ v v) * √(M.response R h κ b b) := by
  obtain ⟨h1, h2, -⟩ := responseBilinear M hM R h hb κ hκ
  refine abs_le_of_quad (ObsForm.response_nonneg hM hb hκ v) fun t => ?_
  have h3 := h2.dotProduct_mulVec_nonneg (t • v + b)
  have h4 : b ⬝ᵥ (M.responseMat R h κ *ᵥ v) = v ⬝ᵥ (M.responseMat R h κ *ᵥ b) := by rw [← h1, ← h1, ObsForm.response_symm hM hb hκ]
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, h4] at h3
  rw [h1, h1, h1]
  linarith

theorem energy_nonneg (hM : M.IsAdmissible) (hb : M.IsBase R h) (V : M.Fld → M.Fld) : 0 ≤ M.energy R h V V := by
  refine integral_nonneg fun η => ?_
  have h1 := (ObsForm.mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg (V η)
  rwa [star_trivial] at h1

theorem abs_energy_le (hM : M.IsAdmissible) (hb : M.IsBase R h) {F F' : M.Fld → ℝ} {V V' : M.Fld → M.Fld} (hF : M.HasGradient R h F V) (hF' : M.HasGradient R h F' V') :
    |M.energy R h V V'| ≤ √(M.energy R h V V) * √(M.energy R h V' V') := by
  have i1 := (gradientUnique M hM R h hb _ _ _ _ hF hF).2.2.1
  have i2 := (gradientUnique M hM R h hb _ _ _ _ hF hF').2.2.1
  have i3 := (gradientUnique M hM R h hb _ _ _ _ hF' hF').2.2.1
  refine abs_le_of_quad (energy_nonneg hM hb V) fun t => ?_
  have h1 := energy_nonneg hM hb fun η => t • V η + V' η
  have e : M.energy R h (fun η => t • V η + V' η) (fun η => t • V η + V' η) = t * t * M.energy R h V V + 2 * t * M.energy R h V V' + M.energy R h V' V' := by
    simp only [ObsModel.energy]
    have j1 := i1.const_mul (t * t)
    have j2 := i2.const_mul (2 * t)
    have j3 : Integrable (fun η => t * t * V η ⬝ᵥ (M.mobility R *ᵥ V η) + 2 * t * V η ⬝ᵥ (M.mobility R *ᵥ V' η)) (M.etaLaw R h) := j1.add j2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2, ← integral_add j3 i3]
    refine integral_congr_ae (.of_forall fun η => ?_)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [ObsForm.mobility_symm hM hb (V' η) (V η)]
    ring
  rwa [e] at h1

/-- The response decreases in the rate (e.obs.rate). -/
theorem response_antitone (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) {κ κ' : ℝ} (hκ : 0 < κ) (h' : κ ≤ κ') : M.response R h κ' b b ≤ M.response R h κ b b := by
  have hd := (responseRate M hM R h hb b).1
  have h1 : AntitoneOn (fun κ => M.response R h κ b b) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioi] at hx
      exact (hd x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hx
      rw [(hd x hx).1.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_nonneg.2 (sq_nonneg _))) (energy_nonneg hM hb _)
  exact h1 hκ (hκ.trans_le h') h'

end Pointwise

section Means

variable {R ρ κ κ' G₀ : ℝ} {h b : M.Fld} {v : M.Fld → M.Fld}

/-- `Γ_{κ'}^{ρ,h_ρ}[v]` is integrable for a test vector `v`. -/
theorem integrable_response (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρR : ρ < R) (hκ' : 0 < κ') (hv : M.IsTestVector ρ (.ofReal R) h v) :
    Integrable (fun k => M.response (.ofReal ρ) k κ' (v k) (v k)) (M.obsLaw ρ (.ofReal R) h) := by
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hbase := FastPart.isLongBase hM (hρ.trans hρR.le) h
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR
  obtain ⟨hP, ν, hνM, hν, hmix⟩ := TwoScale.exists_kernel hM hbase.base hρ hlt
  obtain ⟨Y, W, hY, hW, eY, eW⟩ := TwoScale.exists_joint hM hρ hκ' hv.measurable hν hv.integrable
  obtain ⟨t1, -⟩ := TwoScale.tower_of hν hP (f := fun k η => M.fast (.ofReal ρ) k κ' (v k) η ^ 2) hY.integrable_sq fun k => by
    filter_upwards [eY k] with η h1
    rw [h1]
  obtain ⟨-, -, -, h4, -⟩ := twoScaleIdentity M hM (.ofReal R) h hbase ρ hρ hlt κ' κ' hκ' hκ' 0 v hv
  refine (t1.2.add (h4.const_mul κ'⁻¹)).congr (.of_forall fun k => ?_)
  exact ((slowPartForm M hM _ k (ObsResponse.isBase_ofReal hM (by linarith) k) κ' hκ' (v k)).2.2.2.2.1).symm

/-- **The first two terms of the identity, and the energy in the mobility term** (lines 7018–7022). -/
theorem terms_le (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρR : ρ < R) (hκ : 0 < κ) (hκκ : κ ≤ κ') (hv : M.IsTestVector ρ (.ofReal R) h v) (hG₀ : 0 ≤ G₀)
    (hG : ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ' (v k) (v k)) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal G₀) :
    |∫ k, M.response (.ofReal ρ) k κ' (v k) b ∂M.obsLaw ρ (.ofReal R) h| ≤ √G₀ * √(M.response (.ofReal R) h κ b b) ∧
    ∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad (.ofReal ρ) k κ' (v k)) ∂M.obsLaw ρ (.ofReal R) h ≤ κ' * G₀ ∧
    |∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad (.ofReal R) h κ b) ∂M.obsLaw ρ (.ofReal R) h| ≤ √(κ' * G₀) * √(slowEnergy M R h κ b) := by
  have h0 := hM.s₀_pos
  have hκ' := hκ.trans_le hκκ
  have hR0 : 0 < R := by linarith
  have hbase := FastPart.isLongBase hM (hρ.trans hρR.le) h
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR
  have hbk (k : M.Fld) := ObsResponse.isBase_ofReal hM (by linarith : M.s₀ < ρ) k
  have hi := integrable_response hM hρ hρR hκ' hv
  have hn (k : M.Fld) : 0 ≤ M.response (.ofReal ρ) k κ' (v k) (v k) := ObsForm.response_nonneg hM (hbk k) hκ' _
  have hG' : ∫ k, M.response (.ofReal ρ) k κ' (v k) (v k) ∂M.obsLaw ρ (.ofReal R) h ≤ G₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)] at hG
    exact (ENNReal.ofReal_le_ofReal_iff hG₀).1 hG
  obtain ⟨f1, f2⟩ := obsOrderFreezing M hM (.ofReal R) h hbase ρ hρ hlt.le
  obtain ⟨g1, g2⟩ := f1 κ' hκ' b
  have hU := ObsForm.slow_hasGradient hM hbase.base hκ b
  obtain ⟨e1, e2, e3⟩ := f2 _ _ hU
  obtain ⟨-, -, -, h4, -⟩ := twoScaleIdentity M hM (.ofReal R) h hbase ρ hρ hlt κ κ' hκ hκ' b v hv
  have hE : ∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad (.ofReal ρ) k κ' (v k)) ∂M.obsLaw ρ (.ofReal R) h ≤ κ' * G₀ := by
    refine (integral_mono h4 (hi.const_mul κ') fun k => ?_).trans ?_
    · exact (slowPartForm M hM _ k (hbk k) κ' hκ' (v k)).2.2.2.2.2.2.2.2
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hG' hκ'.le
  refine ⟨?_, hE, ?_⟩
  · refine (abs_integral_le_sqrt (.of_forall hn) (.of_forall fun k => ObsForm.response_nonneg hM (hbk k) hκ' b) hi g1 (.of_forall fun k => abs_response_le hM (hbk k) hκ' _ _)).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hG') (Real.sqrt_le_sqrt (g2.trans (response_antitone hM hbase.base b hκ hκκ))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · refine (abs_integral_le_sqrt (.of_forall fun k => energy_nonneg hM (hbk k) _) (.of_forall fun k => energy_nonneg hM (hbk k) _) h4 e2 ?_).trans ?_
    · filter_upwards [e1] with k hk
      exact abs_energy_le hM (hbk k) (ObsForm.slow_hasGradient hM (hbk k) hκ' _) hk
    · exact mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt e3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Means

end Phi44Eps.Proofs.Lower
