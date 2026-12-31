module

public import Phi44Eps.Statements.S16.Identity
public import Phi44Eps.Proofs.S16.FirstMoment.SpinMean
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Order.Monotone
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower

/-!
# The first moment of the gradient of a conditional mean

Paper `paper/phi44eps.tex`, lines 6626–6635. For an increasing function `F` of the form domain of `(R,h)` the gradient `∂E_{s,h_s}[F]` is nonnegative, and its mean under `E_{R,h}` is at most
`cov_{R,h}(m_{s₀}(η), F) + θ⁻¹ E_{R,h}[∇F]` (`meanGrad_first`). For `F = U_b` the mean of `Σ_R ∇U_b` is `κ Γ_κ^{R,h} b ≤ κ Ξ_R b` (`mobility_mean_slowGrad_le`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FirstMoment

open ObsForm ObsResponse

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- The gradient of a function of the form domain is integrable. -/
theorem integrable_gradient (hM : M.IsAdmissible) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) (x : TorusSite M.N) :
    Integrable (fun η => V η x) (M.etaLaw R h) := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  obtain ⟨f, W, -, hW, -⟩ := hF
  have h1 : Integrable (fun η => M.θ * (W η).ofLp x) (M.etaLaw R h) := by
    have h2 : MemLp (fun η => (W η).ofLp x) 2 (M.etaLaw R h) := (Lp.memLp W).eval_piLp x
    exact (h2.integrable one_le_two).const_mul _
  refine h1.congr ?_
  filter_upwards [hW] with η h2
  rw [h2]
  change M.θ * (M.θ⁻¹ * V η x) = V η x
  rw [← mul_assoc, mul_inv_cancel₀ (θ_pos hM).ne', one_mul]

/-- **The mean of the gradient of a conditional mean** (lines 6628–6632). -/
theorem meanGrad_first (hM : M.IsAdmissible) (hR : M.IsLongBase R h) {s : ℝ} (hs : M.s₀ < s) (hsR : .ofReal s ≤ R) {F : M.Fld → ℝ} {V : M.Fld → M.Fld}
    (hF : M.HasGradient R h F V) (hFm : AEMonotone (M.etaLaw R h) F) :
    (∀ᵐ k ∂M.obsLaw s R h, 0 ≤ M.meanGrad (.ofReal s) F k) ∧ ∀ x, Integrable (fun k => M.meanGrad (.ofReal s) F k x) (M.obsLaw s R h) ∧
      ∫ k, M.meanGrad (.ofReal s) F k x ∂M.obsLaw s R h ≤ cov[spinMean M x, F; M.etaLaw R h] + M.θ⁻¹ * ∫ η, V η x ∂M.etaLaw R h := by
  have hb := hR.base
  have hbs := isBase_ofReal hM hs
  have hθ := θ_pos hM
  obtain ⟨κ, hκ, hκe, hmix⟩ := exists_etaKernel hM hs.le
  have hmix := hmix R h hb.chain hsR
  have hL := (gradientUnique M hM R h hb _ _ _ _ hF hF).2.1
  have hac (k : M.Fld) : M.etaLaw (.ofReal s) k ≪ M.etaLaw R h := etaLaw_ac hM (hbs k) hb
  have hm (x : TorusSite M.N) := memLp_spinMean hM hb x
  have hL' : MemLp F 2 (κ ∘ₘ M.obsLaw s R h) := hmix ▸ hL
  -- the formula for almost every observation
  have key : ∀ᵐ k ∂M.obsLaw s R h, MemLp F 2 (M.etaLaw (.ofReal s) k) ∧ M.HasGradient (.ofReal s) k F V ∧
      ∀ x, M.meanGrad (.ofReal s) F k x = cov[spinMean M x, F; M.etaLaw (.ofReal s) k] + M.θ⁻¹ * ∫ η, V η x ∂M.etaLaw (.ofReal s) k := by
    filter_upwards [ae_memLp hL', (energy_freezing hM hb hs hsR hF).1] with k h1 h2
    rw [hκe] at h1
    refine ⟨h1, h2, fun x => ?_⟩
    rw [((meanDerivative M hM s k hs).2.1 F h1).2.2.2 V h2 x, covariance_spinMean hM (hbs k) x h1]
  refine ⟨?_, fun x => ?_⟩
  · filter_upwards [key] with k ⟨h1, h2, h3⟩ x
    obtain ⟨G, hG, e⟩ := hFm
    have hFk : AEMonotone (M.etaLaw (.ofReal s) k) F := ⟨G, hG, (hac k).ae_eq e⟩
    rw [h3 x]
    refine add_nonneg (obsAssociation M hM _ k (hbs k) M.s₀ le_rfl (hbs k).lt _ F (memLp_spinMean hM (hbs k) x) h1 ⟨_, spinMean_mono hM x, EventuallyEq.rfl⟩ hFk) ?_
    refine mul_nonneg (inv_nonneg.2 hθ.le) (integral_nonneg_of_ae ?_)
    filter_upwards [gradient_nonneg hM (hbs k) h2 hFk] with η hη using hη x
  · obtain ⟨c1, c2⟩ := obsOrderConditional M hM R h hR s hs hsR _ F (hm x) hL ⟨_, spinMean_mono hM x, EventuallyEq.rfl⟩ hFm
    have hV : Integrable (fun η => V η x) (κ ∘ₘ M.obsLaw s R h) := hmix ▸ integrable_gradient hM hF x
    have d1 := integrable_mean hV
    have d2 := integral_mean hV
    simp only [hκe, ← hmix] at d1 d2
    have e : (fun k => M.meanGrad (.ofReal s) F k x) =ᵐ[M.obsLaw s R h] fun k => cov[spinMean M x, F; M.etaLaw (.ofReal s) k] + M.θ⁻¹ * ∫ η, V η x ∂M.etaLaw (.ofReal s) k := by
      filter_upwards [key] with k h1 using h1.2.2 x
    refine ⟨(c1.add (d1.const_mul _)).congr e.symm, ?_⟩
    rw [integral_congr_ae e, integral_add c1 (d1.const_mul _), integral_const_mul, d2]
    linarith [c2.2]

/-- **The mean of the flux** (line 6633): `Σ_R E_{R,h}[∇U_b] = E_{R,h}[J_b] = κ Γ_κ^{R,h} b ≤ κ Ξ_R b`. -/
theorem mobility_mean_slowGrad_le (hM : M.IsAdmissible) (hR : M.IsLongBase R h) {κ : ℝ} (hκ : 0 < κ) {b : M.Fld} (h0 : 0 ≤ b) :
    M.mobility R *ᵥ (fun x => ∫ η, M.slowGrad R h κ b η x ∂M.etaLaw R h) ≤ κ • (M.xi R *ᵥ b) := by
  intro y
  have hb := hR.base
  have hi := integrable_gradient hM (slow_hasGradient hM hb hκ b)
  have e : (M.mobility R *ᵥ fun x => ∫ η, M.slowGrad R h κ b η x ∂M.etaLaw R h) y = κ * M.response R h κ (Pi.single y 1) b := by
    rw [((slowPartForm M hM R h hb κ hκ b).2.2.2.1 (Pi.single y 1)).2]
    have e1 (η : M.Fld) : Pi.single y 1 ⬝ᵥ M.flux R h κ b η = ∑ z, M.mobility R y z * M.slowGrad R h κ b η z := single_one_dotProduct y (M.flux R h κ b η)
    simp only [e1]
    rw [integral_finsetSum _ fun z _ => (hi z).const_mul _]
    exact Finset.sum_congr rfl fun z _ => (integral_const_mul _ _).symm
  rw [e, response_eq_responseMat hM hb, single_one_dotProduct, Pi.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (h0 z)) hκ.le
  exact ((obsOrderSigns M hM R h hR κ hκ).2 y z).2.trans ((obsCovariance M hM R h hb).2 y z).2.2

end Phi44Eps.Proofs.FirstMoment
