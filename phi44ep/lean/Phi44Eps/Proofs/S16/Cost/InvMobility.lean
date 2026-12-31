module

public import Phi44Eps.Statements.S16.Cost
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Bounds
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.SmoothGradient.ZeroWave
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S16.Windows.Size

/-!
# The cost bounds the inverse mobility (Lemma 16.9)

Paper `paper/phi44eps.tex`, `l.obs.static`, lines 6545–6564. The target is `invMobilityLeCost`. Let `v₀` be the zero wave, `V_k = Var_{r,k}(X_{v₀})`, `Γ_k = Γ_κ^{r,k}[v₀]` and `S_k = |𝕋|⁻¹ ∑ₓ ς_{r,x}(k)⁸`. For every
value `k` of `h_r`:
* `V_k² ≤ Γ_k (V_k + κ N_r r^{2α} S_k)` by e.obs.lower and the definition of `N_r` (`variance_sq_le`), since `ς ≤ ς⁸`;
* `V_k ≥ ½ (χ_r - C ḡ r^α S_k)` by e.vol.source1 (`le_variance`).

The mean over `h_r` with the Cauchy–Schwarz inequality and `E[S] ≤ C`, `E[Γ_{h_r}] ≤ Γ_κ^{R,0}[v₀] = ℓ^α` gives `V² ≤ ℓ^α (V + C κ N_r r^{2α})` for `V = E[V_{h_r}] ≥ c r^α`. An upper bound for `V` is not needed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace CostBounds

open MobilityBounds

variable {M : ObsModel}

/-- The definition of `N_r`, multiplied out. -/
theorem costOf_smooth_le (M : ObsModel) {r : ℝ} (hr : 0 < r) (h u : M.Fld) : M.costOf (.ofReal r) h (M.smooth r *ᵥ u) ≤ M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · refine iSup₂_le fun F V => iSup₂_le fun _ _ => ?_
    simp
  · have h1 : M.costOf (.ofReal r) h (M.smooth r *ᵥ u) / .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h u) ≤ M.cost r := le_iSup₂_of_le h u (le_iSup_of_le hu le_rfl)
    have h2 : 0 < r ^ (2 * M.α) * M.sizeNormSq r h u := mul_pos (Real.rpow_pos_of_pos hr _) (M.sizeNormSq_pos hr.le h hu)
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top).1 h1

/-- If `a² ≤ b c`, then `(∫ a)² ≤ ∫ b ∫ c`. -/
theorem sq_integral_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hb0 : ∀ ω, 0 ≤ b ω) (hc0 : ∀ ω, 0 ≤ c ω) (h : ∀ ω, a ω ^ 2 ≤ b ω * c ω) : (∫ ω, a ω ∂μ) ^ 2 ≤ (∫ ω, b ω ∂μ) * ∫ ω, c ω ∂μ := by
  have h1 := discrim_le_zero (a := ∫ ω, b ω ∂μ) (b := 2 * ∫ ω, a ω ∂μ) (c := ∫ ω, c ω ∂μ) fun t => by
    have i1 : Integrable (fun ω => t * t * b ω) μ := hb.const_mul _
    have i2 : Integrable (fun ω => 2 * t * a ω) μ := ha.const_mul _
    have e : ∫ ω, (t * t * b ω + 2 * t * a ω + c ω) ∂μ = (∫ ω, b ω ∂μ) * (t * t) + 2 * (∫ ω, a ω ∂μ) * t + ∫ ω, c ω ∂μ := by
      have i3 : Integrable (fun ω => t * t * b ω + 2 * t * a ω) μ := i1.add i2
      rw [integral_add i3 hc, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    refine integral_nonneg fun ω => ?_
    have h2 := h ω
    rcases (hb0 ω).eq_or_lt with h3 | h3
    · rw [← h3, zero_mul] at h2
      have h4 : a ω = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
      simp only [← h3, h4, mul_zero, add_zero, zero_add]
      exact hc0 ω
    · refine nonneg_of_mul_nonneg_right (a := b ω) ?_ h3
      have h4 : b ω * (t * t * b ω + 2 * t * a ω + c ω) = (b ω * t + a ω) ^ 2 + (b ω * c ω - a ω ^ 2) := by ring
      rw [h4]
      exact add_nonneg (sq_nonneg _) (sub_nonneg.2 h2)
  rw [discrim] at h1
  linarith

/-! ### The zero wave -/

section ZeroWave

variable {N : ℕ} [NeZero N]

theorem zeroWave_mul_zeroWave (x y : TorusSite N) : zeroWave N x * zeroWave N y = (Fintype.card (TorusSite N) : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  rw [zeroWave, zeroWave, ← Real.rpow_add hN, hc]
  norm_num [Real.rpow_neg_one]

private theorem mulVec_zeroWave' {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : IsConv A) : A *ᵥ zeroWave N = (∑ x, A x 0) • zeroWave N := by
  funext x
  have h1 : ∑ y, A x y = ∑ z, A z 0 := by
    rw [← Equiv.sum_comp (Equiv.subLeft x)]
    exact Finset.sum_congr rfl fun y _ => by rw [hA, Equiv.subLeft_apply, sub_sub_cancel]
  rw [Pi.smul_apply, smul_eq_mul, ← h1, Finset.sum_mul]
  rfl

private theorem zeroWave_form (A : Matrix (TorusSite N) (TorusSite N) ℝ) : zeroWave N ⬝ᵥ (A *ᵥ zeroWave N) = (Fintype.card (TorusSite N) : ℝ)⁻¹ * ∑ x, ∑ y, A x y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [← zeroWave_mul_zeroWave x y]; ring

end ZeroWave

/-- `S_k = |𝕋|⁻¹ ∑ₓ ς_{r,x}(k)⁸`. -/
private noncomputable def meanSize (M : ObsModel) (r : ℝ) (k : M.Fld) : ℝ := (Fintype.card (TorusSite M.N) : ℝ)⁻¹ * ∑ x, M.size r x k ^ 8

private theorem meanSize_nonneg {r : ℝ} (hr : 0 < r) (k : M.Fld) : 0 ≤ meanSize M r k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => pow_nonneg (zero_le_one.trans (one_le_obsSize hr.le x k)) 8)

/-- `σ = 1 - (s₀/r)^α ∈ [¾,1]`. -/
private theorem sigma_bounds (hM : M.IsAdmissible) {r : ℝ} (hr : 4 * M.s₀ ≤ r) : 3 / 4 ≤ 1 - (M.s₀ / r) ^ M.α ∧ 1 - (M.s₀ / r) ^ M.α ≤ 1 := by
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have h1 : M.s₀ / r ≤ 1 / 4 := by
    rw [div_le_iff₀ hr0]
    linarith
  have h2 := (Real.rpow_le_rpow_of_exponent_ge (div_pos h0 hr0) (h1.trans (by norm_num)) (one_le_α hM)).trans (by rw [Real.rpow_one])
  have h3 : 0 ≤ (M.s₀ / r) ^ M.α := Real.rpow_nonneg (by positivity) _
  constructor <;> linarith

private theorem mobility_zeroWave (hM : M.IsAdmissible) {r : ℝ} (hr : 4 * M.s₀ ≤ r) : M.mobility (.ofReal r) *ᵥ zeroWave M.N = (1 - (M.s₀ / r) ^ M.α) • zeroWave M.N := by
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  rw [mulVec_zeroWave' (isConv_mobility M _), Mobility.sum_mobility hM ((ENNReal.ofReal_lt_ofReal_iff hr0).2 (by linarith)), ENNReal.toReal_ofReal hr0.le]

/-- `V_k² ≤ Γ_k (V_k + κ N_r r^{2α} S_k)` (line 6551). -/
private theorem variance_sq_le (hM : M.IsAdmissible) {r : ℝ} (hr : 4 * M.s₀ ≤ r) (hN : M.cost r ≠ ⊤) {κ : ℝ} (hκ : 0 < κ) (k : M.Fld) :
    Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal r) k] ^ 2 ≤ M.response (.ofReal r) k κ (zeroWave M.N) (zeroWave M.N) *
      (Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal r) k] + κ * ((M.cost r).toReal * (r ^ (2 * M.α) * meanSize M r k))) := by
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < r by linarith) k
  obtain ⟨hσ1, hσ2⟩ := sigma_bounds hM hr
  set σ := 1 - (M.s₀ / r) ^ M.α with hσ
  have h1 := (costLowerBound M hM r k (by linarith) κ hκ (zeroWave M.N)).2
  have e1 : M.mobility (.ofReal r) *ᵥ zeroWave M.N = M.smooth r *ᵥ (σ • zeroWave M.N) := by
    have h2 : ∑ x, M.smooth r x 0 = 1 := by
      simp only [← heat_half, heat_apply_zero]
      exact Kernels.sum_torusHeatKernel M.N _
    rw [mobility_zeroWave hM hr, Matrix.mulVec_smul, ← heat_half, mulVec_zeroWave' (isConv_heat (N := M.N) (r ^ 2 / 2)), heat_half, h2, one_smul]
  have h3 : M.sizeNormSq r k (σ • zeroWave M.N) ≤ meanSize M r k := by
    rw [ObsModel.sizeNormSq, meanSize, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h4 : 1 ≤ M.size r x k := one_le_obsSize hr0.le x k
    have h5 : (σ • zeroWave M.N) x ^ 2 = σ ^ 2 * (Fintype.card (TorusSite M.N) : ℝ)⁻¹ := by
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, sq (zeroWave M.N x), zeroWave_mul_zeroWave]
    rw [h5, mul_comm]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by linarith) hσ2)) (le_self_pow₀ h4 (by norm_num)) (by linarith) (by positivity)
  have h6 : M.costOf (.ofReal r) k (M.mobility (.ofReal r) *ᵥ zeroWave M.N) ≤ .ofReal ((M.cost r).toReal * (r ^ (2 * M.α) * meanSize M r k)) := by
    rw [e1]
    refine (costOf_smooth_le M hr0 k _).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hN]
    gcongr
  have h7 : 0 ≤ (M.cost r).toReal * (r ^ (2 * M.α) * meanSize M r k) := mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (meanSize_nonneg hr0 k))
  have h8 := variance_nonneg (M.obs (zeroWave M.N)) (M.etaLaw (.ofReal r) k)
  have h9 : 0 ≤ M.response (.ofReal r) k κ (zeroWave M.N) (zeroWave M.N) := ObsForm.response_nonneg hM hb hκ _
  have h10 := h1.trans (mul_le_mul_right (add_le_add_right (mul_le_mul_right h6 (ENNReal.ofReal κ)) _) _)
  rw [← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_add h8 (mul_nonneg hκ.le h7), ← ENNReal.ofReal_mul h9] at h10
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h9 (add_nonneg h8 (mul_nonneg hκ.le h7)))).1 h10

/-- `V_k ≥ ½ (χ_r - C ḡ r^α S_k)` (line 6556). -/
private theorem le_variance (hM : M.IsAdmissible) {K : GoodTorusConstants} {Rstar gbar Rmax r : ℝ} (hgood : IsGoodUpTo K Rstar M.ε M.g M.lam M.N Rmax) (hR : Rstar ≤ r) (hr : 4 * M.s₀ ≤ r)
    (hrR : r ≤ Rmax) (hg0 : 0 ≤ gbar) (hg : runningCoupling M.ε M.g (criticalMass M.ε M.g) r ≤ gbar) (k : M.Fld) :
    1 / 2 * (M.chi (.ofReal r) - K.Ck 0 * gbar * r ^ M.α * meanSize M r k) ≤ Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal r) k] := by
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < r by linarith) k
  have hS := ObsForm.mobility_posDef hM hb
  have hθ := ObsLaws.θ_pos hM
  obtain ⟨hσ1, hσ2⟩ := sigma_bounds hM hr
  have hrα : 0 < r ^ M.α := Real.rpow_pos_of_pos hr0 _
  have e0 (q : M.Fld) : M.covAt (.ofReal r) q = fieldCov (torusCutLaw M.N M.ε M.g M.lam r q) := by rw [ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hr0]
  -- the variance is at least `σ² ⟨v₀, G_r(k) v₀⟩`
  have hsymm (v w : M.Fld) : v ⬝ᵥ (M.mobility (.ofReal r) *ᵥ w) = (M.mobility (.ofReal r) *ᵥ v) ⬝ᵥ w := by rw [ObsForm.mobility_symm hM hb, dotProduct_comm]
  have h1 := hS.posSemidef.dotProduct_mulVec_nonneg (zeroWave M.N)
  rw [star_trivial] at h1
  have h2 : (1 - (M.s₀ / r) ^ M.α) ^ 2 * (zeroWave M.N ⬝ᵥ (M.covAt (.ofReal r) k *ᵥ zeroWave M.N)) ≤ Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal r) k] := by
    have h3 : zeroWave M.N ⬝ᵥ (M.mobility (.ofReal r) *ᵥ (M.covAt (.ofReal r) k *ᵥ (M.mobility (.ofReal r) *ᵥ zeroWave M.N))) =
        (1 - (M.s₀ / r) ^ M.α) ^ 2 * (zeroWave M.N ⬝ᵥ (M.covAt (.ofReal r) k *ᵥ zeroWave M.N)) := by
      rw [hsymm, mobility_zeroWave hM hr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [SmoothGrad.variance_obs hM hb, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h3]
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hθ.le) h1)
  have hcard : (0 : ℝ) < Fintype.card (TorusSite M.N) := Nat.cast_pos.2 Fintype.card_pos
  have e1 : zeroWave M.N ⬝ᵥ (M.cov (.ofReal r) *ᵥ zeroWave M.N) = M.chi (.ofReal r) := by
    rw [zeroWave_form, ObsModel.chi]
    have h4 (x : TorusSite M.N) : ∑ y, M.cov (.ofReal r) x y = ∑ z, M.cov (.ofReal r) z 0 := by
      rw [← Equiv.sum_comp (Equiv.subLeft x)]
      exact Finset.sum_congr rfl fun y _ => by rw [isConv_cov M _, Equiv.subLeft_apply, sub_sub_cancel]
    simp only [h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  have h5 : zeroWave M.N ⬝ᵥ (M.cov (.ofReal r) *ᵥ zeroWave M.N) - zeroWave M.N ⬝ᵥ (M.covAt (.ofReal r) k *ᵥ zeroWave M.N) ≤ K.Ck 0 * gbar * r ^ M.α * meanSize M r k := by
    rw [zeroWave_form, zeroWave_form, ← mul_sub, ← Finset.sum_sub_distrib, meanSize, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hcard.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h6 := hgood.source_first r ⟨hR, hrR⟩ k x 0
    simp only [pow_zero, one_mul] at h6
    have h7 := (obsSizeShift M.N M.ε r k x x hr0).2
    have h8 : 0 ≤ 1 + torusSourceAmplitude M.N M.ε r x k := add_nonneg zero_le_one (amplitudeFrom_nonneg hr0 fun _ => norm_nonneg _)
    have hK := K.Ck_pos 0
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ y, |fieldCov (torusCutLaw M.N M.ε M.g M.lam r 0) x y - fieldCov (torusCutLaw M.N M.ε M.g M.lam r k) x y| := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [ObsModel.cov, e0, e0]
          exact le_abs_self _
      _ ≤ _ := h6
      _ ≤ K.Ck 0 * gbar * r ^ alphaExp M.ε * (1 + torusSourceAmplitude M.N M.ε r x k) ^ 8 := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h8 h7 8) ?_
          exact mul_nonneg (mul_nonneg hK.le hg0) hrα.le
  have h9 : 0 ≤ zeroWave M.N ⬝ᵥ (M.covAt (.ofReal r) k *ᵥ zeroWave M.N) := by
    rw [zeroWave_form]
    exact mul_nonneg (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => (SmoothGrad.covAt_bounds hM hr0 k x y).1)
  have h10 : 1 / 2 ≤ (1 - (M.s₀ / r) ^ M.α) ^ 2 := by nlinarith only [hσ1]
  have h11 := mul_le_mul_of_nonneg_right h10 h9
  linarith

/-- `E_R[S_{h_r}] ≤ C`. -/
private theorem integral_meanSize_le {C r R Rmax : ℝ} (hr0 : 0 < r) (hr : M.s₀ ≤ r) (hrR : r ≤ R) (hR : R ≤ Rmax) (hC : 0 < C) (hb : M.IsSizedBase Rmax (.ofReal R) 0) (hα : M.α ≤ 3)
    (h : ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax → ∀ x : TorusSite M.N,
      Integrable (fun k => M.size s x k ^ (8 : ℝ)) (M.obsLaw s R h) ∧ ∫ k, M.size s x k ^ (8 : ℝ) ∂M.obsLaw s R h ≤ C * (1 + (s / R.toReal) ^ ((3 - M.α) / 2) * M.size R.toReal x h) ^ (8 : ℝ)) :
    Integrable (meanSize M r) (M.obsLaw r (.ofReal R) 0) ∧ ∫ k, meanSize M r k ∂M.obsLaw r (.ofReal R) 0 ≤ 256 * C := by
  have hR0 : 0 < R := hr0.trans_le hrR
  have e (x : TorusSite M.N) (k : M.Fld) : M.size r x k ^ (8 : ℝ) = M.size r x k ^ 8 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 (x : TorusSite M.N) := h (.ofReal R) 0 hb r hr (ENNReal.ofReal_le_ofReal hrR) (hrR.trans hR) x
  simp only [e] at h1
  have h2 (x : TorusSite M.N) : ∫ k, M.size r x k ^ 8 ∂M.obsLaw r (.ofReal R) 0 ≤ 256 * C := by
    refine (h1 x).2.trans ?_
    have h3 : M.size (ENNReal.ofReal R).toReal x 0 = 1 := by simp [ObsModel.size, obsSize]
    have h4 : (r / (ENNReal.ofReal R).toReal) ^ ((3 - M.α) / 2) ≤ 1 := by
      rw [ENNReal.toReal_ofReal hR0.le]
      exact Real.rpow_le_one (by positivity) ((div_le_one hR0).2 hrR) (by linarith)
    have h5 : 0 ≤ (r / (ENNReal.ofReal R).toReal) ^ ((3 - M.α) / 2) := Real.rpow_nonneg (div_nonneg hr0.le ENNReal.toReal_nonneg) _
    rw [h3, mul_one, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hC.le
    exact (pow_le_pow_left₀ (by linarith) (show 1 + (r / (ENNReal.ofReal R).toReal) ^ ((3 - M.α) / 2) ≤ 2 by linarith) 8).trans (by norm_num)
  have hcard : (0 : ℝ) < Fintype.card (TorusSite M.N) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨(integrable_finsetSum _ fun x _ => (h1 x).1).const_mul _, ?_⟩
  simp only [meanSize]
  rw [integral_const_mul, integral_finsetSum _ fun x _ => (h1 x).1, inv_mul_le_iff₀ hcard]
  refine (Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The last step of the proof (line 6560). -/
private theorem conclude {m A κ L N V S rα : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hL : 0 < L) (hN : 0 ≤ N) (hrα : 0 < rα) (hS : S ≤ A) (hV : m / 8 * rα ≤ V)
    (hLr : L ≤ m / 16 * rα) (h : V ^ 2 ≤ L * (V + κ * (N * (rα * rα * S)))) : (κ * L)⁻¹ ≤ 128 * A / m ^ 2 * N := by
  have hV0 : 0 < V := (by positivity : 0 < m / 8 * rα).trans_le hV
  have h1 : L * V ≤ V ^ 2 / 2 := by nlinarith only [hV0, hLr, hV]
  have h2 : (m / 8 * rα) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hV 2
  have h3 : L * (κ * (N * (rα * rα * S))) ≤ L * (κ * (N * (rα * rα * A))) := by gcongr
  have h4 : m ^ 2 * (rα * rα) ≤ 128 * A * N * (κ * L) * (rα * rα) := by linarith only [h, h1, h2, h3]
  have h5 := le_of_mul_le_mul_right h4 (by positivity)
  rw [div_mul_eq_mul_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h5]

end CostBounds

open CostBounds

/-- **Lemma 16.9, The cost bounds the inverse mobility** (`Phi44Eps.InvMobilityLeCost.Stmt`, line 6545). -/
theorem invMobilityLeCost : Phi44Eps.InvMobilityLeCost.Stmt := by
  obtain ⟨m, hm, _, _, hd⟩ := SmoothGrad.exists_d_inv_bounds
  refine costSettings_of obsMass zeroWaveVariance.2 (forObsSettings_moment obsNaturalSizeMoments 8 (Q := fun _ C M _ Rmax => ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h →
    ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax → ∀ x : TorusSite M.N, Integrable (fun k => M.size s x k ^ (8 : ℝ)) (M.obsLaw s R h) ∧
      ∫ k, M.size s x k ^ (8 : ℝ) ∂M.obsLaw s R h ≤ C * (1 + (s / R.toReal) ^ ((3 - M.α) / 2) * M.size R.toReal x h) ^ (8 : ℝ))
    fun _ _ _ _ _ H R h hb s h1 h2 h3 x => H R h hb s h1 h2 h3 x 8 (by norm_num)) fun K c₁ G Z B _ _ hG hZ hB => ?_
  have hK := K.Ck_pos 0
  refine ⟨1 + 2 * Z + 16 / m + 128 * (256 * B) / m ^ 2, by positivity, min (1 / (2 * G)) (m / (4 * (K.Ck 0 * (256 * B)))), by positivity, ?_⟩
  intro M gbar Rmax Rstar εstar hM hRs hg hset hmass hzero hsize r R ℓ hr hrR hR hℓ hℓr
  set D := 1 + 2 * Z + 16 / m + 128 * (256 * B) / m ^ 2 with hD
  have hD1 : 1 ≤ D := by
    have : 0 < 2 * Z + 16 / m + 128 * (256 * B) / m ^ 2 := by positivity
    linarith
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := hr0.trans_le hrR
  have hα := ObsSlopes.α_pos hM
  have hα1 := MobilityBounds.one_le_α hM
  have hα3 : M.α ≤ 3 := by
    change (3 + M.ε) / 2 ≤ 3
    linarith [hM.ε_le]
  have hrα : 0 < r ^ M.α := Real.rpow_pos_of_pos hr0 _
  have hR4 : ENNReal.ofReal (4 * M.s₀) ≤ .ofReal R := ENNReal.ofReal_le_ofReal (hr.trans hrR)
  have hb := ObsSlopes.isBase_zero hM hR4
  have hbS : M.IsSizedBase Rmax (.ofReal R) 0 := ⟨⟨hb, hR4⟩, .inl (ENNReal.ofReal_le_ofReal hR)⟩
  -- `D ℓ^α ≤ r^α`
  have hℓα : D * ℓ ^ M.α ≤ r ^ M.α := by
    calc D * ℓ ^ M.α ≤ D ^ M.α * ℓ ^ M.α := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hD1 hα1) (Real.rpow_nonneg hℓ.le _)
      _ = (D * ℓ) ^ M.α := (Real.mul_rpow (by linarith) hℓ.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hℓr hα.le
  have hℓα0 : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  -- the rate of the length `ℓ`
  have hL : ℓ ∈ Set.Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal R) 0] ^ (1 / M.α)) := by
    refine ⟨hℓ, ?_⟩
    have h1 := (hzero R (hr.trans hrR) hR).1
    rw [div_le_iff₀' hZ] at h1
    have h2 : r ^ M.α ≤ R ^ M.α := Real.rpow_le_rpow hr0.le hrR hα.le
    have h3 : 2 * Z * ℓ ^ M.α ≤ D * ℓ ^ M.α := mul_le_mul_of_nonneg_right (by
      have : 0 < 16 / m + 128 * (256 * B) / m ^ 2 := by positivity
      linarith) hℓα0.le
    have h4 : Z * ℓ ^ M.α < Z * Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal R) 0] := by
      have : 0 < Z * ℓ ^ M.α := by positivity
      linarith
    have h5 := Real.rpow_lt_rpow hℓα0.le (lt_of_mul_lt_mul_left h4 hZ.le) (one_div_pos.2 hα)
    rwa [← Real.rpow_mul hℓ.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h5
  obtain ⟨hκ, hκℓ⟩ := (lengthBijection M hM (.ofReal R) hR4).2.2.2.1 ℓ hL
  refine ⟨hκ, hκℓ, ?_⟩
  set κ := M.rateAt (.ofReal R) ℓ
  rcases eq_or_ne (M.cost r) ⊤ with hN | hN
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
    exact le_top
  have eΓ : ℓ ^ M.α = M.response (.ofReal R) 0 κ (zeroWave M.N) (zeroWave M.N) := by
    rw [← hκℓ, ObsSlopes.length_rpow hM hb hκ]
    rfl
  have ea : M.invMobAt (.ofReal R) ℓ = (κ * ℓ ^ M.α)⁻¹ := by
    rw [eΓ]
    rfl
  -- the means over `h_r`
  obtain ⟨ν, hν, hνe, hmix⟩ := ObsResponse.exists_etaKernel hM (show M.s₀ ≤ r by linarith)
  have hP : IsProbabilityMeasure (M.obsLaw r (.ofReal R) 0) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 _ _ _
  have hX := ObsForm.memLp_obs hM hb (zeroWave M.N)
  rw [hmix _ _ hb.chain (ENNReal.ofReal_le_ofReal hrR)] at hX
  have iV := (ObsVariance.total_variance hX).1
  simp only [hνe] at iV
  obtain ⟨iS, hS⟩ := integral_meanSize_le hr0 (by linarith) hrR hR hB hbS hα3 hsize
  obtain ⟨iΓ, hΓ⟩ := (obsOrderFreezing M hM _ 0 hbS.base r hr (ENNReal.ofReal_le_ofReal hrR)).1 κ hκ (zeroWave M.N)
  rw [← eΓ] at hΓ
  have hN0 : 0 ≤ (M.cost r).toReal := ENNReal.toReal_nonneg
  have i1 : Integrable (fun k => κ * ((M.cost r).toReal * (r ^ (2 * M.α) * meanSize M r k))) (M.obsLaw r (.ofReal R) 0) := ((iS.const_mul _).const_mul _).const_mul _
  have h1 := sq_integral_le_of_sq_le iV iΓ (iV.add i1) (fun k => ObsForm.response_nonneg hM (MeanDeriv.isBase_ofReal hM (by linarith) k) hκ _)
    (fun k => add_nonneg (variance_nonneg _ _) (mul_nonneg hκ.le (mul_nonneg hN0 (mul_nonneg (Real.rpow_nonneg hr0.le _) (meanSize_nonneg hr0 k))))) (variance_sq_le hM hr hN hκ)
  simp only [Pi.add_apply] at h1
  rw [integral_add iV i1, integral_const_mul, integral_const_mul, integral_const_mul, two_mul, Real.rpow_add hr0] at h1
  have hV0 : 0 ≤ ∫ k, Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal r) k] ∂M.obsLaw r (.ofReal R) 0 := integral_nonneg fun k => variance_nonneg _ _
  have hS0 : 0 ≤ ∫ k, meanSize M r k ∂M.obsLaw r (.ofReal R) 0 := integral_nonneg fun k => meanSize_nonneg hr0 k
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hΓ (add_nonneg hV0 (by positivity)))
  -- the lower bound of the variance
  have hgb : 0 < gbar := hset.gbar_pos
  have hχ : m / 2 * r ^ M.α ≤ M.chi (.ofReal r) := by
    have h3 := (abs_le.1 (hmass r (by linarith) (hrR.trans hR)).1).1
    have h4 : G * gbar ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * G)).1 (hg.trans (min_le_left _ _))
      linarith
    have h5 := (hd M hM r hr0).1
    have h6 : 0 < (M.d r)⁻¹ := (by positivity : 0 < m * r ^ M.α).trans_le h5
    have h7 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ M.d r * M.chi (.ofReal r) by linarith) h6.le
    rw [← mul_assoc, inv_mul_cancel₀ (inv_pos.1 h6).ne', one_mul] at h7
    linarith
  have hV : m / 8 * r ^ M.α ≤ ∫ k, Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal r) k] ∂M.obsLaw r (.ofReal R) 0 := by
    have h3 := integral_mono (((integrable_const (M.chi (.ofReal r))).sub (iS.const_mul (K.Ck 0 * gbar * r ^ M.α))).const_mul (1 / 2)) iV
      (le_variance hM hset.good (hset.Rstar_le.trans (by linarith)) hr (hrR.trans hR) hgb.le (hset.coupling_le r (by linarith)))
    simp only [Pi.sub_apply] at h3
    rw [integral_const_mul, integral_sub (integrable_const _) (iS.const_mul _), integral_const, integral_const_mul, probReal_univ, one_smul] at h3
    have h4 : K.Ck 0 * gbar * r ^ M.α * ∫ k, meanSize M r k ∂M.obsLaw r (.ofReal R) 0 ≤ m / 4 * r ^ M.α := by
      have h5 : gbar * (4 * (K.Ck 0 * (256 * B))) ≤ m := (le_div_iff₀ (by positivity)).1 (hg.trans (min_le_right _ _))
      calc _ ≤ K.Ck 0 * gbar * r ^ M.α * (256 * B) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = gbar * (4 * (K.Ck 0 * (256 * B))) / 4 * r ^ M.α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hrα.le
    linarith
  have hℓ2 : ℓ ^ M.α ≤ m / 16 * r ^ M.α := by
    have h3 : 16 / m * ℓ ^ M.α ≤ r ^ M.α := (mul_le_mul_of_nonneg_right (by
      have : 0 < 1 + 2 * Z + 128 * (256 * B) / m ^ 2 := by positivity
      linarith) hℓα0.le).trans hℓα
    calc ℓ ^ M.α = m / 16 * (16 / m * ℓ ^ M.α) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h3 := conclude hm hκ hℓα0 hN0 hrα hS hV hℓ2 h2
  rw [ea]
  calc _ ≤ ENNReal.ofReal (D * (M.cost r).toReal) := ENNReal.ofReal_le_ofReal (h3.trans (mul_le_mul_of_nonneg_right (by
        have : 0 < 1 + 2 * Z + 16 / m := by positivity
        linarith) hN0))
    _ = _ := by rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hN]

end Phi44Eps.Proofs
