module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Translation
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Order.Rate
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Lengths, inverse mobilities and slopes

Paper `paper/phi44eps.tex`, e.obs.wave, e.obs.slopes and e.obs.smallrate (lines 6257–6282). The target is `lengthSlopes`. Write `Γ_κ = Γ_κ^{R,0}[v₀]`.

* `κ Γ_κ ≤ 1` by e.obs.var with `f = X_{v₀} - E[X_{v₀}]`, since `Σ_R ≤ 1`.
* `Γ_κ > 0`: otherwise `Y_{v₀} = 0` and `𝒟(U_{v₀}) = 0`, so `∇U_{v₀} = v₀` and `⟨v₀, Σ_R v₀⟩ = 0`, but `Σ_R` is positive definite.
* `δ_R(κ) < 1`: otherwise `𝒟(U_{v₀}) = 0`, so the flux vanishes, and `κ Γ_κ = E[⟨v₀, J_{v₀}⟩] = 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace ObsSlopes

variable {M : ObsModel} {R : ℝ≥0∞} {κ : ℝ}

theorem isBase_zero (hM : M.IsAdmissible) (hR : .ofReal (4 * M.s₀) ≤ R) : M.IsBase R 0 := by
  have h0 := hM.s₀_pos
  have h4 : 0 < 4 * M.s₀ := by positivity
  exact ⟨⟨(ENNReal.ofReal_pos.2 h4).trans_le hR, fun _ => rfl⟩, ((ENNReal.ofReal_lt_ofReal_iff h4).2 (by linarith only [h0])).trans_le hR⟩

theorem α_pos (hM : M.IsAdmissible) : 0 < M.α := by
  have := hM.ε_nonneg
  rw [ObsModel.α, alphaExp]
  linarith only [this]

/-! ### The zero wave -/

private theorem zeroWave_mul (N : ℕ) [NeZero N] (x y : TorusSite N) : zeroWave N x * zeroWave N y = (Fintype.card (TorusSite N) : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  rw [zeroWave, zeroWave, ← Real.rpow_add hN, hc]
  norm_num [Real.rpow_neg_one]

private theorem zeroWave_self (N : ℕ) [NeZero N] : zeroWave N ⬝ᵥ zeroWave N = 1 := by
  simp only [dotProduct, zeroWave_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

private theorem zeroWave_ne_zero (N : ℕ) [NeZero N] : zeroWave N ≠ 0 := fun h => by
  have := zeroWave_self N
  rw [h, zero_dotProduct] at this
  exact zero_ne_one this

/-- `Γ_κ^{R,0}[v₀] = ∑_y Γ_κ^{R,0}(x,y)` for every `x` (e.obs.wave, line 6260). -/
theorem zeroResponse_eq_sum (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) (x : TorusSite M.N) : M.zeroResponse R κ = ∑ y, M.responseMat R 0 κ x y := by
  have ht (x y a : TorusSite M.N) : M.responseMat R 0 κ (x + a) (y + a) = M.responseMat R 0 κ x y := ((responseTranslation M hM R 0 hb a).2 κ hκ x y).symm
  have hrow (z : TorusSite M.N) : ∑ y, M.responseMat R 0 κ z y = ∑ y, M.responseMat R 0 κ x y := by
    rw [← Equiv.sum_comp (Equiv.addRight (z - x)) fun y => M.responseMat R 0 κ z y]
    exact Finset.sum_congr rfl fun y _ => by simpa using ht x y (z - x)
  rw [ObsModel.zeroResponse, (responseBilinear M hM R 0 hb κ hκ).1]
  have e (z : TorusSite M.N) : zeroWave M.N z * (M.responseMat R 0 κ *ᵥ zeroWave M.N) z = (Fintype.card (TorusSite M.N) : ℝ)⁻¹ * ∑ y, M.responseMat R 0 κ x y := by
    rw [← hrow z, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← zeroWave_mul M.N z y]
    ring
  simp only [dotProduct, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

/-! ### Bounds of the response of the zero wave -/

/-- `κ Γ_κ ≤ 1` (line 6266). -/
theorem mul_zeroResponse_le (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) : κ * M.zeroResponse R κ ≤ 1 := by
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM R 0
  obtain ⟨-, hX, -, -, -, hmin, -⟩ := slowPartForm M hM R 0 hb κ hκ (zeroWave M.N)
  have h1 := hmin _ _ hX
  have h2 : M.energy R 0 (fun _ => zeroWave M.N) (fun _ => zeroWave M.N) ≤ 1 := by
    rw [ObsModel.energy, integral_const, probReal_univ, one_smul]
    exact (ObsForm.mobility_form_le hM hb _).trans_eq (zeroWave_self M.N)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, zero_add] at h1
  calc κ * M.zeroResponse R κ ≤ κ * (κ⁻¹ * M.energy R 0 (fun _ => zeroWave M.N) (fun _ => zeroWave M.N)) := mul_le_mul_of_nonneg_left h1 hκ.le
    _ ≤ 1 := by rwa [mul_inv_cancel_left₀ hκ.ne']

/-- The energy of the slow part is nonnegative. -/
private theorem energy_nonneg (hM : M.IsAdmissible) (hb : M.IsBase R 0) (V : M.Fld → M.Fld) : 0 ≤ M.energy R 0 V V :=
  integral_nonneg fun η => by simpa using (ObsForm.mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg (V η)

theorem zeroResponse_pos (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) : 0 < M.zeroResponse R κ := by
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM R 0
  obtain ⟨hU, hX, -, -, he, -, -⟩ := slowPartForm M hM R 0 hb κ hκ (zeroWave M.N)
  have hD := energy_nonneg hM hb (M.slowGrad R 0 κ (zeroWave M.N))
  have hY : 0 ≤ ∫ η, M.fast R 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw R 0 := integral_nonneg fun η => sq_nonneg _
  have hD' := mul_nonneg (inv_nonneg.2 hκ.le) hD
  change M.zeroResponse R κ = _ at he
  refine lt_of_le_of_ne (by rw [he]; exact add_nonneg hY hD') fun h0 => ?_
  rw [he] at h0
  have hY0 : ∫ η, M.fast R 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw R 0 = 0 := by linarith only [hY, hD', h0]
  have hD0 : M.energy R 0 (M.slowGrad R 0 κ (zeroWave M.N)) (M.slowGrad R 0 κ (zeroWave M.N)) = 0 :=
    (mul_eq_zero.1 (show κ⁻¹ * _ = 0 by linarith only [hY, hD', h0])).resolve_left (inv_ne_zero hκ.ne')
  have hL : MemLp (M.fast R 0 κ (zeroWave M.N)) 2 (M.etaLaw R 0) :=
    (gradientUnique M hM R 0 hb _ _ _ _ hX hX).2.1.sub (gradientUnique M hM R 0 hb _ _ _ _ hU hU).2.1
  have hY1 := (integral_eq_zero_iff_of_nonneg (fun η => sq_nonneg _) hL.integrable_sq).1 hY0
  have hUX : M.slow R 0 κ (zeroWave M.N) =ᵐ[M.etaLaw R 0] M.centred R 0 (zeroWave M.N) := hY1.mono fun η h => by
    have h' : M.fast R 0 κ (zeroWave M.N) η = 0 := pow_eq_zero_iff two_ne_zero |>.1 h
    rw [ObsModel.fast] at h'
    exact (sub_eq_zero.1 h').symm
  have hV := (gradientUnique M hM R 0 hb _ _ _ _ hU hX).1 hUX
  have h1 : M.energy R 0 (M.slowGrad R 0 κ (zeroWave M.N)) (M.slowGrad R 0 κ (zeroWave M.N)) = zeroWave M.N ⬝ᵥ (M.mobility R *ᵥ zeroWave M.N) := by
    rw [ObsModel.energy, integral_congr_ae (g := fun _ => zeroWave M.N ⬝ᵥ (M.mobility R *ᵥ zeroWave M.N)) (hV.mono fun η h => by simp only [h]), integral_const, probReal_univ,
      one_smul]
  have h2 := (ObsForm.mobility_posDef hM hb).dotProduct_mulVec_pos (zeroWave_ne_zero M.N)
  rw [star_trivial, ← h1, hD0] at h2
  exact h2.false

/-- `𝒟(U_{v₀}) > 0`. -/
private theorem energy_pos (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) :
    0 < M.energy R 0 (M.slowGrad R 0 κ (zeroWave M.N)) (M.slowGrad R 0 κ (zeroWave M.N)) := by
  obtain ⟨-, -, -, hf, -, -, hi, hJ, -⟩ := slowPartForm M hM R 0 hb κ hκ (zeroWave M.N)
  refine lt_of_le_of_ne (energy_nonneg hM hb _) fun h0 => ?_
  have hs (v : M.Fld) : 0 ≤ sqNorm v := Finset.sum_nonneg fun x _ => sq_nonneg (v x)
  have h1 : ∫ η, sqNorm (M.flux R 0 κ (zeroWave M.N) η) ∂M.etaLaw R 0 = 0 := le_antisymm (hJ.trans_eq h0.symm) (integral_nonneg fun η => hs _)
  have h2 := (integral_eq_zero_iff_of_nonneg (fun η => hs _) hi).1 h1
  have h3 : ∫ η, zeroWave M.N ⬝ᵥ M.flux R 0 κ (zeroWave M.N) η ∂M.etaLaw R 0 = 0 := by
    refine integral_eq_zero_of_ae (h2.mono fun η h => ?_)
    have h' : M.flux R 0 κ (zeroWave M.N) η = 0 := funext fun x =>
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).1 h x (Finset.mem_univ x))
    simp only [h', dotProduct_zero, Pi.zero_apply]
  exact (mul_pos hκ (zeroResponse_pos hM hb hκ)).ne' ((hf _).2.trans h3)

/-- `E[Y_{v₀}²] < Γ_κ`, that is `δ_R(κ) < 1` (line 6269). -/
theorem fast_lt_zeroResponse (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) :
    ∫ η, M.fast R 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw R 0 < M.zeroResponse R κ := by
  have he := (slowPartForm M hM R 0 hb κ hκ (zeroWave M.N)).2.2.2.2.1
  change M.zeroResponse R κ = _ at he
  rw [he]
  exact lt_add_of_pos_right _ (mul_pos (inv_pos.2 hκ) (energy_pos hM hb hκ))

/-- `∂_κ Γ_κ = -κ⁻¹ (Γ_κ - E[Y_{v₀}²])` (e.obs.rate with e.obs.var). -/
theorem hasDerivAt_zeroResponse (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) :
    HasDerivAt (M.zeroResponse R) (-(κ⁻¹ * (M.zeroResponse R κ - ∫ η, M.fast R 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw R 0))) κ := by
  have he := (slowPartForm M hM R 0 hb κ hκ (zeroWave M.N)).2.2.2.2.1
  change M.zeroResponse R κ = _ at he
  refine ((responseRate M hM R 0 hb (zeroWave M.N)).1 κ hκ).1.congr_deriv ?_
  rw [he]
  field_simp
  ring

theorem length_pos (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) : 0 < M.length R κ := Real.rpow_pos_of_pos (zeroResponse_pos hM hb hκ) _

theorem length_rpow (hM : M.IsAdmissible) (hb : M.IsBase R 0) (hκ : 0 < κ) : M.length R κ ^ M.α = M.zeroResponse R κ := by
  change (M.zeroResponse R κ ^ (1 / M.α)) ^ M.α = _
  rw [← Real.rpow_mul (zeroResponse_pos hM hb hκ).le, one_div_mul_cancel (α_pos hM).ne', Real.rpow_one]

/-! ### The small rates -/

/-- `Γ(1 - α/2) ≤ 4^α` (line 6279). By convexity `Γ ≤ 1` on `[1,2]`, so `Γ(x) = Γ(x+1)/x ≤ 5` for `1/5 ≤ x ≤ 1`. -/
private theorem gamma_le (hM : M.IsAdmissible) : Real.Gamma (1 - alphaExp M.ε / 2) ≤ 4 ^ M.α := by
  have h1 := hM.ε_nonneg
  have h2 := hM.ε_le
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - alphaExp M.ε / 2 := ⟨_, rfl⟩
  have hx1 : 1 / 5 ≤ x := by rw [hx, alphaExp]; linarith only [h2]
  have hx2 : x ≤ 1 := by rw [hx, alphaExp]; linarith only [h1]
  have hx0 : 0 < x := by linarith only [hx1]
  have h3 : Real.Gamma (x + 1) ≤ 1 := by
    have h := Real.convexOn_Gamma.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos) (sub_nonneg.2 hx2) hx0.le (sub_add_cancel 1 x)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
    calc Real.Gamma (x + 1) = Real.Gamma ((1 - x) * 1 + x * 2) := by ring_nf
      _ ≤ 1 := by linarith only [h]
  rw [Real.Gamma_add_one hx0.ne'] at h3
  have h4 : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have h5 : Real.Gamma x ≤ 5 := by nlinarith only [h3, h4, hx1]
  have h6 : (8 : ℝ) ≤ 4 ^ M.α := by
    calc (8 : ℝ) = 4 ^ (3 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ 4 ^ M.α := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [ObsModel.α, alphaExp]; linarith only [h1])
  rw [← hx]
  linarith only [h5, h6]

/-- `ℓ^{-α} ≤ θ` for `ℓ ≥ 4 s₀` (e.obs.smallrate, line 6280). -/
private theorem rpow_neg_le_θ (hM : M.IsAdmissible) {l : ℝ} (hl : 4 * M.s₀ ≤ l) : l ^ (-M.α) ≤ M.θ := by
  have h0 := hM.s₀_pos
  have hα := α_pos hM
  have hG : 0 < Real.Gamma (1 - alphaExp M.ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith only [hM.ε_le])
  calc l ^ (-M.α) ≤ (4 * M.s₀) ^ (-M.α) := Real.rpow_le_rpow_of_nonpos (by positivity) hl (neg_nonpos.2 hα.le)
    _ = M.s₀ ^ (-M.α) / 4 ^ M.α := by rw [Real.mul_rpow (by norm_num) h0.le, Real.rpow_neg (by norm_num), div_eq_inv_mul]
    _ ≤ M.s₀ ^ (-M.α) / Real.Gamma (1 - alphaExp M.ε / 2) := div_le_div_of_nonneg_left (Real.rpow_nonneg h0.le _) hG (gamma_le hM)

end ObsSlopes

open ObsSlopes

/-- **Lengths, inverse mobilities and slopes** (`Phi44Eps.LengthSlopes.Stmt`, lines 6257–6282). -/
theorem lengthSlopes : Phi44Eps.LengthSlopes.Stmt := by
  intro M hM R hR κ hκ
  have hb := isBase_zero hM hR
  have hα := α_pos hM
  have hΓ := zeroResponse_pos hM hb hκ
  have hle := mul_zeroResponse_le hM hb hκ
  have hℓ := length_rpow hM hb hκ
  have hκ2 : 0 < κ / 2 := by positivity
  have hY : 0 ≤ ∫ η, M.fast R 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw R 0 := integral_nonneg fun η => sq_nonneg _
  obtain ⟨-, hd2, hhalf, -⟩ := (responseRate M hM R 0 hb (zeroWave M.N)).1 κ hκ
  -- the rate `e^{-t}` at `t = log(1/κ)`
  have et : Real.exp (-Real.log (1 / κ)) = κ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hκ]
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-κ) (Real.log (1 / κ)) := by
    have h := (hasDerivAt_neg (Real.log (1 / κ))).exp
    rw [et] at h
    exact h.congr_deriv (by ring)
  refine ⟨length_pos hM hb hκ, hℓ, zeroResponse_eq_sum hM hb hκ, ?_, ?_, div_nonneg hY hΓ.le, (div_lt_one hΓ).2 (fast_lt_zeroResponse hM hb hκ), ?_, ?_, ?_, fun hl => ⟨?_, rpow_neg_le_θ hM hl⟩⟩
  · exact (one_le_inv₀ (mul_pos hκ hΓ)).2 hle
  · rw [hℓ]
    rfl
  · have h1 : HasDerivAt (fun k => k * M.zeroResponse R k) (∫ η, M.fast R 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw R 0) (Real.exp (-Real.log (1 / κ))) := by rw [et]; exact hd2
    have h2 := ((h1.comp (Real.log (1 / κ)) hexp).log (by simp only [Function.comp_apply, et]; exact (mul_pos hκ hΓ).ne')).neg
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [Function.comp_apply, et, ObsModel.slope]
      field_simp
    · exact Real.log_inv _
  · have h1 := hasDerivAt_zeroResponse hM hb hκ
    have h1' := h1
    rw [← et] at h1'
    have h2 := (h1'.comp (Real.log (1 / κ)) hexp).log (by simp only [Function.comp_apply, et]; exact hΓ.ne')
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [Function.comp_apply, et, ObsModel.slope]
      field_simp
    · have hp := zeroResponse_pos hM hb (Real.exp_pos (-t))
      change M.α * Real.log (M.zeroResponse R (Real.exp (-t)) ^ (1 / M.α)) = Real.log (M.zeroResponse R (Real.exp (-t)))
      rw [Real.log_rpow hp, ← mul_assoc, mul_one_div_cancel hα.ne', one_mul]
  · rw [hℓ, length_rpow hM hb hκ2]
    change _ ≤ 2 * M.zeroResponse R κ - M.zeroResponse R (κ / 2) at hhalf
    linarith only [hhalf, hY]
  · rw [Real.rpow_neg (length_pos hM hb hκ).le, hℓ, ← one_div, le_div_iff₀ hΓ]
    exact hle

end Phi44Eps.Proofs
