module

public import Phi44Eps.Statements.S16.Identity
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Laws.Translation
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Slopes.Length

/-!
# The mean of the response

Paper `paper/phi44eps.tex`, proof of Proposition 17.5, lines 7141–7160. The mean over the law of `h_ρ` under `E_T` of the response kernel is a nonnegative convolution kernel, whose row sum is the mean of `Γ_κ^{ρ,h_ρ}[v₀]`
(`integral_response_one`). The mean of `Γ_κ^{R,h_R}[b]` is at most `ℓ^α |b|²` (`integral_response_le`). For a vector that does not depend on `h_ρ` the two-scale identity compares the responses at the lengths `ρ` and `R`
(`response_sub_eq`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.GoodRate

variable {M : ObsModel} {κ ρ : ℝ}

/-- The response is a double sum. -/
theorem response_eq_sum (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (κ : ℝ) (f b : M.Fld) : M.response R h κ f b = ∑ x, ∑ y, f x * b y * M.responseMat R h κ x y := by
  rw [ObsForm.response_eq_responseMat hM hb, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `h_ρ ↦ Γ_κ^{ρ,h_ρ}(f,b)` is integrable, by polarisation. -/
theorem integrable_response (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsLongBase R h) (hρ : 4 * M.s₀ ≤ ρ) (hρR : .ofReal ρ ≤ R) (hκ : 0 < κ) (f b : M.Fld) :
    Integrable (fun k => M.response (.ofReal ρ) k κ f b) (M.obsLaw ρ R h) := by
  have H (v : M.Fld) := ((obsOrderFreezing M hM R h hb ρ hρ hρR).1 κ hκ v).1
  refine (((H (f + b)).sub (H (f - b))).const_mul (1 / 4)).congr (.of_forall fun k => ?_)
  have hbk := ObsResponse.isBase_ofReal hM (by linarith [hM.s₀_pos] : M.s₀ < ρ) k
  have h1 := ObsForm.response_symm hM hbk hκ f b
  simp only [ObsForm.response_eq_responseMat hM hbk, Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct] at h1 ⊢
  linarith

private theorem zeroWave_mul (N : ℕ) [NeZero N] (x y : TorusSite N) : zeroWave N x * zeroWave N y = (Fintype.card (TorusSite N) : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  rw [zeroWave, zeroWave, ← Real.rpow_add hN, hc]
  norm_num [Real.rpow_neg_one]

section Cutoff

variable {T : ℝ} (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρT : ρ ≤ T) (hκ : 0 < κ)

include hM hρ hρT hκ

theorem zeroBase : M.IsLongBase (.ofReal T) 0 := by
  have _ := hκ
  exact FastPart.isLongBase hM (hρ.trans hρT) 0

private theorem integrable_entry (x y : TorusSite M.N) : Integrable (fun k => M.responseMat (.ofReal ρ) k κ x y) (M.obsLaw ρ (.ofReal T) 0) :=
  integrable_response hM (zeroBase hM hρ hρT hκ) hρ (ENNReal.ofReal_le_ofReal hρT) hκ _ _

/-- The mean of the response kernel is a convolution kernel. -/
private theorem integral_entry_translate (a x y : TorusSite M.N) :
    ∫ k, M.responseMat (.ofReal ρ) k κ (x + a) (y + a) ∂M.obsLaw ρ (.ofReal T) 0 = ∫ k, M.responseMat (.ofReal ρ) k κ x y ∂M.obsLaw ρ (.ofReal T) 0 := by
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have h1 := (responseTranslation M hM _ 0 (zeroBase hM hρ hρT hκ).base a).1 ρ hρ0 (ENNReal.ofReal_le_ofReal hρT)
  have h3 : (fun z : TorusSite M.N => (0 : M.Fld) (z + a)) = 0 := rfl
  rw [h3] at h1
  have hT : Measurable fun (k : M.Fld) z => k (z + a) := by fun_prop
  have h2 := (integrable_entry hM hρ hρT hκ x y).aestronglyMeasurable
  nth_rewrite 2 [← h1]
  rw [← h1] at h2
  rw [integral_map hT.aemeasurable h2]
  exact integral_congr_ae (.of_forall fun k => ((responseTranslation M hM _ k (ObsResponse.isBase_ofReal hM (by linarith [hM.s₀_pos] : M.s₀ < ρ) k) a).2 κ hκ x y).symm)

private theorem integral_response_eq_sum (f b : M.Fld) :
    ∫ k, M.response (.ofReal ρ) k κ f b ∂M.obsLaw ρ (.ofReal T) 0 = ∑ x, ∑ y, f x * b y * ∫ k, M.responseMat (.ofReal ρ) k κ x y ∂M.obsLaw ρ (.ofReal T) 0 := by
  have hbk (k : M.Fld) := ObsResponse.isBase_ofReal hM (by linarith [hM.s₀_pos] : M.s₀ < ρ) k
  have hi (x y : TorusSite M.N) := (integrable_entry hM hρ hρT hκ x y).const_mul (f x * b y)
  simp only [response_eq_sum hM (hbk _)]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

/-- **The mean of the response of the constant function** (line 7146): `E_T[Γ_κ^{ρ,h_ρ}(1,b)] = (∑ b) E_T[Γ_κ^{ρ,h_ρ}[v₀]]`. -/
theorem integral_response_one (b : M.Fld) : ∫ k, M.response (.ofReal ρ) k κ 1 b ∂M.obsLaw ρ (.ofReal T) 0 =
    (∑ x, b x) * ∫ k, M.response (.ofReal ρ) k κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal T) 0 := by
  rw [integral_response_eq_sum hM hρ hρT hκ, integral_response_eq_sum hM hρ hρT hκ]
  set G : TorusSite M.N → TorusSite M.N → ℝ := fun x y => ∫ k, M.responseMat (.ofReal ρ) k κ x y ∂M.obsLaw ρ (.ofReal T) 0
  have hcol (y : TorusSite M.N) : ∑ x, G x y = ∑ x, G x 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight y) fun x => G x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := integral_entry_translate hM hρ hρT hκ y x 0
    rw [zero_add] at h1
    exact h1
  have hc : (Fintype.card (TorusSite M.N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e1 : ∑ x, ∑ y, (1 : M.Fld) x * b y * G x y = (∑ x, b x) * ∑ x, G x 0 := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hcol y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Pi.one_apply, one_mul]
  have e2 : ∑ x, ∑ y, zeroWave M.N x * zeroWave M.N y * G x y = ∑ x, G x 0 := by
    rw [Finset.sum_comm]
    simp only [zeroWave_mul, ← Finset.mul_sum, hcol]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]
  rw [e1, e2]

/-- `Γ_κ^{T,0}[b] ≤ ℓ^α |b|²`, by Schur's bound for the convolution kernel `Γ_κ^{T,0}`; so the mean of `Γ_κ^{ρ,h_ρ}[b]` is at most `ℓ^α |b|²` (line 7157). -/
theorem integral_response_le (b : M.Fld) : ∫ k, M.response (.ofReal ρ) k κ b b ∂M.obsLaw ρ (.ofReal T) 0 ≤ M.length (.ofReal T) κ ^ M.α * sqNorm b := by
  have hB := zeroBase hM hρ hρT hκ
  refine ((obsOrderFreezing M hM _ 0 hB ρ hρ (ENNReal.ofReal_le_ofReal hρT)).1 κ hκ b).2.trans ?_
  have h0 (x y : TorusSite M.N) : 0 ≤ M.responseMat (.ofReal T) 0 κ x y := ((obsOrderSigns M hM _ 0 hB κ hκ).2 x y).1
  have hs (x y : TorusSite M.N) : M.responseMat (.ofReal T) 0 κ x y = M.responseMat (.ofReal T) 0 κ y x := ObsForm.response_symm hM hB.base hκ _ _
  have hrow (x : TorusSite M.N) : ∑ y, M.responseMat (.ofReal T) 0 κ x y = M.length (.ofReal T) κ ^ M.α := by
    rw [ObsSlopes.length_rpow hM hB.base hκ, ObsSlopes.zeroResponse_eq_sum hM hB.base hκ x]
  rw [response_eq_sum hM hB.base]
  calc _ ≤ ∑ x, ∑ y, (M.responseMat (.ofReal T) 0 κ x y * b x ^ 2 / 2 + M.responseMat (.ofReal T) 0 κ x y * b y ^ 2 / 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by nlinarith only [mul_nonneg (h0 x y) (sq_nonneg (b x - b y))]
    _ = ∑ x, (∑ y, M.responseMat (.ofReal T) 0 κ x y) * b x ^ 2 / 2 + ∑ y, (∑ x, M.responseMat (.ofReal T) 0 κ y x) * b y ^ 2 / 2 := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul, Finset.sum_div]
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_mul, Finset.sum_div]
            exact Finset.sum_congr rfl fun x _ => by rw [hs x y]
    _ = _ := by
        simp only [hrow]
        rw [← Finset.sum_add_distrib, sqNorm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

/-- The mean over the law of `h_ρ` in two steps, first given `h_R` (line 5992). -/
theorem integral_response_tower {R : ℝ} (hρR : ρ ≤ R) (hRT : R ≤ T) (f b : M.Fld) :
    Integrable (fun h => ∫ k, M.response (.ofReal ρ) k κ f b ∂M.obsLaw ρ (.ofReal R) h) (M.obsLaw R (.ofReal T) 0) ∧
      ∫ h, ∫ k, M.response (.ofReal ρ) k κ f b ∂M.obsLaw ρ (.ofReal R) h ∂M.obsLaw R (.ofReal T) 0 = ∫ k, M.response (.ofReal ρ) k κ f b ∂M.obsLaw ρ (.ofReal T) 0 := by
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have hF := integrable_response hM (zeroBase hM hρ hρT hκ) hρ (ENNReal.ofReal_le_ofReal hρT) hκ f b
  have e := NoiseLayer.obsLaw_eq_comp hM (zeroBase hM hρ hρT hκ).base.chain hρ0 hρR (ENNReal.ofReal_le_ofReal hRT)
  rw [e] at hF ⊢
  have h1 := ObsResponse.integrable_mean hF
  have h2 := ObsResponse.integral_mean hF
  simp only [NoiseLayer.obsKernel_apply hM ρ (hρ0.trans_le hρR)] at h1 h2
  exact ⟨h1, h2⟩

end Cutoff

/-- **The two-scale identity for a vector that does not depend on `h_ρ`** (line 7149): `κ (Γ_κ^{R,h}(f,b) - E_{R,h}[Γ_κ^{ρ,h_ρ}(f,b)]) = I_mob - I_noise`. -/
theorem response_sub_eq (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hR : M.IsLongBase R h) (hρ : 4 * M.s₀ ≤ ρ) (hρR : .ofReal ρ < R) (hκ : 0 < κ) (f b : M.Fld) :
    κ * (M.response R h κ f b - ∫ k, M.response (.ofReal ρ) k κ f b ∂M.obsLaw ρ R h) =
      M.mobTerm ρ R h κ κ (fun _ => f) b - M.noiseTerm ρ R h κ (fun _ => f) (M.slowGrad R h κ b) := by
  have hb := hR.base
  obtain ⟨hP, ν, hνM, hν, hmix⟩ := TwoScale.exists_kernel hM hb hρ hρR
  obtain ⟨-, -, -, -, -, -, hid, -⟩ := twoScaleIdentity M hM R h hR ρ hρ hρR κ κ hκ hκ b (fun _ => f) ⟨measurable_const, integrable_const _⟩
  have hS := slowPartForm M hM R h hb κ hκ b
  have hflux : M.towerMean ρ R h (fun _ η => f ⬝ᵥ M.flux R h κ b η) = κ * M.response R h κ f b := by
    have h1 : Integrable (fun η => f ⬝ᵥ M.flux R h κ b η) (M.etaLaw R h) := (gradientUnique M hM R h hb _ _ _ _ (ObsForm.centred_hasGradient hM hb f) hS.1).2.2.1
    rw [hmix] at h1
    have h2 := ObsResponse.integral_mean h1
    simp only [hν, ← hmix] at h2
    exact h2.trans ((hS.2.2.2.1 f).2).symm
  rw [hflux, div_self hκ.ne', sub_self, zero_mul, add_zero] at hid
  linarith

end Phi44Eps.Proofs.GoodRate
