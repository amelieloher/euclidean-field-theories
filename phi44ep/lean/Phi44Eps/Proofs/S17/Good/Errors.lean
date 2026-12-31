module

public import Phi44Eps.Proofs.S17.Good.Inputs
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Noise.Bounds
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S17.Good.Scalars
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# Error terms at the length of the rate

Paper `paper/phi44eps.tex`, Lemma 17.4, `l.junc.terms`, lines 7099–7131. `ErrCtx` collects the data of the lemma for one model. With `t = ρ/ℓ` and `L = Λ² + log(R/ℓ)`:
* `mobTerm_le`: the mobility term is at most `C t^{-α} ℳ(u) |b|_κ/a`;
* `layerGrad_le`: `𝒬_{ρ_i} ≤ C (L+i)⁶ e^{δi} |b|_κ/a`, by the lower junction (Proposition 17.1) and (e.junc.flat);
* `noiseTerm_le`: the noise term, by Lemma 16.6 with the weights `ς_{ρ_i,x₀}^{1/2}`;
* `terms_top`: if `ℳ(u) = ∞`, the bound is trivial unless `|b|_κ = 0`, and then `b = 0` and both terms vanish.
The target is `errorTerms_of`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace GoodRate

/-- The data of Lemma 17.4 for one model. -/
structure ErrCtx (c₁ A : ℝ) (C : ErrConsts) (J : JunctionConstants) (M : ObsModel) (Rmax T κ ρ r s R : ℝ) (b : M.Fld) : Prop where
  basics : Basics A J M
  cpos : C.Pos
  inputs : ErrInputs c₁ C J M Rmax
  T_le : T ≤ Rmax
  good : M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2)
  facts : Facts J M T κ
  len_le : M.length (.ofReal T) κ ≤ ρ
  ρ_le : ρ ≤ r
  r_le : r ≤ s
  s_le : s ≤ R
  R_le : R ≤ T
  ρ_lt : ρ < R
  b_nonneg : 0 ≤ b

/-- `L = Λ² + log(R/ℓ)`. -/
@[expose] noncomputable def errLog (J : JunctionConstants) (M : ObsModel) (T κ R : ℝ) : ℝ := J.Λ ^ 2 + Real.log (R / M.length (.ofReal T) κ)

variable {c₁ A Rmax T κ ρ r s R : ℝ} {C : ErrConsts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N} {u v : M.Fld → M.Fld}

theorem rateNormSq_nonneg : 0 ≤ M.rateNormSq c₁ T R h κ x₀ b :=
  le_max_of_le_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- The mean energy of the slow part of a test vector (lines 7018 and 7112). -/
theorem energy_test_le (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρR : ρ < R) (hκ : 0 < κ) (hv : M.IsTestVector ρ (.ofReal R) h v) {G₀ : ℝ} (hG₀ : 0 ≤ G₀)
    (hG : ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ (v k) (v k)) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal G₀) :
    ∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ (v k)) (M.slowGrad (.ofReal ρ) k κ (v k)) ∂M.obsLaw ρ (.ofReal R) h ≤ κ * G₀ := by
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hbase := FastPart.isLongBase hM (hρ.trans hρR.le) h
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR
  have hbk (k : M.Fld) := ObsResponse.isBase_ofReal hM (by linarith : M.s₀ < ρ) k
  have hn (k : M.Fld) : 0 ≤ M.response (.ofReal ρ) k κ (v k) (v k) := ObsForm.response_nonneg hM (hbk k) hκ _
  obtain ⟨-, -, -, h4, -⟩ := twoScaleIdentity M hM (.ofReal R) h hbase ρ hρ hlt κ κ hκ hκ 0 v hv
  -- the response of a test vector is integrable
  have hi : Integrable (fun k => M.response (.ofReal ρ) k κ (v k) (v k)) (M.obsLaw ρ (.ofReal R) h) := by
    obtain ⟨hP, ν, hνM, hν, hmix⟩ := TwoScale.exists_kernel hM hbase.base hρ hlt
    obtain ⟨Y, W, hY, hW, eY, eW⟩ := TwoScale.exists_joint hM hρ hκ hv.measurable hν hv.integrable
    obtain ⟨t1, -⟩ := TwoScale.tower_of hν hP (f := fun k η => M.fast (.ofReal ρ) k κ (v k) η ^ 2) hY.integrable_sq fun k => by
      filter_upwards [eY k] with η h1
      rw [h1]
    refine (t1.2.add (h4.const_mul κ⁻¹)).congr (.of_forall fun k => ?_)
    exact ((slowPartForm M hM _ k (hbk k) κ hκ (v k)).2.2.2.2.1).symm
  have hG' : ∫ k, M.response (.ofReal ρ) k κ (v k) (v k) ∂M.obsLaw ρ (.ofReal R) h ≤ G₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)] at hG
    exact (ENNReal.ofReal_le_ofReal_iff hG₀).1 hG
  refine (integral_mono h4 (hi.const_mul κ) fun k => ?_).trans ?_
  · exact (slowPartForm M hM _ k (hbk k) κ hκ (v k)).2.2.2.2.2.2.2.2
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hG' hκ.le

/-- For `b = 0` both error terms vanish. -/
theorem terms_zero (hM : M.IsAdmissible) (hρ : M.s₀ < ρ) (hb : M.IsBase (.ofReal R) h) (hκ : 0 < κ) :
    M.mobTerm ρ (.ofReal R) h κ κ v 0 = 0 ∧ M.noiseTerm ρ (.ofReal R) h κ v (M.slowGrad (.ofReal R) h κ 0) = 0 := by
  have h1 : ∀ᵐ η ∂M.etaLaw (.ofReal R) h, M.slowGrad (.ofReal R) h κ 0 η = 0 := by
    filter_upwards [(responseBilinear M hM _ h hb κ hκ).2.2 0 0 0 0] with η hη
    simpa using hη.2
  have h2 (k : M.Fld) : ∀ᵐ η ∂M.etaLaw (.ofReal ρ) k, M.slowGrad (.ofReal R) h κ 0 η = 0 := (ObsResponse.etaLaw_ac hM (ObsResponse.isBase_ofReal hM hρ k) hb).ae_le h1
  constructor
  · refine integral_eq_zero_of_ae (.of_forall fun k => integral_eq_zero_of_ae ?_)
    filter_upwards [h2 k] with η hη
    simp [ObsModel.mobIntegrand, hη]
  · refine integral_eq_zero_of_ae (.of_forall fun k => integral_eq_zero_of_ae ?_)
    filter_upwards [h2 k] with η hη
    simp [ObsModel.noiseIntegrand, hη]

/-- The last layer. -/
theorem exists_layer {s₀ ρ : ℝ} (h0 : 0 < s₀) (hρ : 4 * s₀ ≤ ρ) : ∃ i₀ : ℕ, (∀ i ≤ i₀, 4 * s₀ ≤ layerLength ρ i) ∧ layerLength ρ i₀ ≤ Real.exp 1 * (4 * s₀) := by
  have hρ0 : 0 < ρ := by linarith
  have hq : 1 ≤ ρ / (4 * s₀) := (one_le_div (by linarith)).2 hρ
  have hl := Real.log_nonneg hq
  have e (i : ℝ) : ρ * Real.exp (-i) = 4 * s₀ * Real.exp (Real.log (ρ / (4 * s₀)) - i) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith)]
    field_simp
  refine ⟨⌊Real.log (ρ / (4 * s₀))⌋₊, fun i hi => ?_, ?_⟩
  · rw [layerLength, e]
    have h1 : (i : ℝ) ≤ Real.log (ρ / (4 * s₀)) := (Nat.cast_le.2 hi).trans (Nat.floor_le hl)
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  · rw [layerLength, e, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by linarith)
    linarith [Nat.lt_floor_add_one (Real.log (ρ / (4 * s₀)))]

namespace ErrCtx

variable (cx : ErrCtx c₁ A C J M Rmax T κ ρ r s R b)

include cx

theorem adm : M.IsAdmissible := cx.basics.adm

theorem κ_pos : 0 < κ := cx.facts.rate_pos

theorem s₀_pos : 0 < M.s₀ := cx.adm.s₀_pos

theorem len_pos : 0 < M.length (.ofReal T) κ := by linarith [cx.facts.le_length, cx.s₀_pos]

theorem le_ρ : 4 * M.s₀ ≤ ρ := cx.facts.le_length.trans cx.len_le

theorem ρ_pos : 0 < ρ := cx.len_pos.trans_le cx.len_le

theorem R_pos : 0 < R := cx.ρ_pos.trans cx.ρ_lt

theorem one_le_t : 1 ≤ ρ / M.length (.ofReal T) κ := (one_le_div cx.len_pos).2 cx.len_le

theorem one_le_a : 1 ≤ M.invMob (.ofReal T) κ := (invMob_mul cx.adm cx.facts.le_T cx.κ_pos).2.1

theorem a_pos : 0 < M.invMob (.ofReal T) κ := by linarith [cx.one_le_a]

theorem κ_mul : κ * M.length (.ofReal T) κ ^ M.α = (M.invMob (.ofReal T) κ)⁻¹ := by
  have h1 := (invMob_mul cx.adm cx.facts.le_T cx.κ_pos).2.2
  rw [mul_assoc] at h1
  exact eq_inv_of_mul_eq_one_right h1

theorem base (h : M.Fld) : M.IsLongBase (.ofReal R) h := FastPart.isLongBase cx.adm (cx.le_ρ.trans cx.ρ_lt.le) h

/-- (e.junc.energy): `𝒟_{R,h}(U_b) ≤ |b|_κ²/a`. -/
theorem energy_le : M.energy (.ofReal R) h (M.slowGrad (.ofReal R) h κ b) (M.slowGrad (.ofReal R) h κ b) ≤ M.rateNormSq c₁ T R h κ x₀ b / M.invMob (.ofReal T) κ := by
  have hℓ : 0 < M.length (.ofReal T) κ ^ M.α := Real.rpow_pos_of_pos cx.len_pos _
  have h1 : M.response (.ofReal R) h κ b b ≤ M.rateNormSq c₁ T R h κ x₀ b * M.length (.ofReal T) κ ^ M.α := (div_le_iff₀ hℓ).1 (le_max_right _ _)
  refine ((slowPartForm M cx.adm _ h (cx.base h).base κ cx.κ_pos b).2.2.2.2.2.2.2.2).trans ((mul_le_mul_of_nonneg_left h1 cx.κ_pos.le).trans_eq ?_)
  rw [div_eq_mul_inv, ← cx.κ_mul]
  ring

/-- **The mobility term**, line 7112. -/
theorem mobTerm_le {m : ℝ} (hm : 0 ≤ m) (hv : M.IsTestVector ρ (.ofReal R) h v)
    (hG : ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ (v k) (v k)) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal (C.test * M.length (.ofReal T) κ ^ M.α * m)) :
    |M.mobTerm ρ (.ofReal R) h κ κ v b| ≤ 2 * √C.test * ((ρ / M.length (.ofReal T) κ) ^ (-(M.α / 10)) * (√m * (√(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ))) := by
  have hM := cx.adm
  have h0 := cx.s₀_pos
  have hC := cx.cpos.test
  have hℓ0 := cx.len_pos
  have hα := (alpha_mem hM).1
  have hr : 0 ≤ M.rateNormSq c₁ T R h κ x₀ b := rateNormSq_nonneg
  have ha := inv_pos.2 cx.a_pos
  have h1 := energy_test_le hM cx.le_ρ cx.ρ_lt cx.κ_pos hv (by positivity) hG
  obtain ⟨-, -, -, -, -, -, -, h2⟩ := twoScaleIdentity M hM (.ofReal R) h (cx.base h) ρ cx.le_ρ ((ENNReal.ofReal_lt_ofReal_iff cx.R_pos).2 cx.ρ_lt) κ κ cx.κ_pos cx.κ_pos b v hv
  have e1 : κ * (C.test * M.length (.ofReal T) κ ^ M.α * m) = C.test * m * (M.invMob (.ofReal T) κ)⁻¹ := by
    rw [← cx.κ_mul]
    ring
  rw [e1] at h1
  have h3 : (M.s₀ / ρ) ^ M.α ≤ (ρ / M.length (.ofReal T) κ) ^ (-(M.α / 10)) := by
    have h4 : M.s₀ / ρ ≤ (ρ / M.length (.ofReal T) κ)⁻¹ := by
      rw [inv_div]
      exact div_le_div_of_nonneg_right (by linarith [cx.facts.le_length]) cx.ρ_pos.le
    have h5 : 0 < ρ / M.length (.ofReal T) κ := by linarith [cx.one_le_t]
    calc _ ≤ ((ρ / M.length (.ofReal T) κ)⁻¹) ^ M.α := Real.rpow_le_rpow (div_pos h0 cx.ρ_pos).le h4 (by linarith)
      _ = (ρ / M.length (.ofReal T) κ) ^ (-M.α) := by rw [Real.inv_rpow h5.le, Real.rpow_neg h5.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le cx.one_le_t (by linarith)
  refine h2.trans ?_
  calc _ ≤ 2 * (ρ / M.length (.ofReal T) κ) ^ (-(M.α / 10)) * √(C.test * m * (M.invMob (.ofReal T) κ)⁻¹) * √(M.rateNormSq c₁ T R h κ x₀ b * (M.invMob (.ofReal T) κ)⁻¹) := by
        have h6 := cx.energy_le (h := h) (x₀ := x₀)
        rw [div_eq_mul_inv] at h6
        have h7 : 0 ≤ (M.s₀ / ρ) ^ M.α := Real.rpow_nonneg (div_pos h0 cx.ρ_pos).le _
        have h8 : 0 ≤ (ρ / M.length (.ofReal T) κ) ^ (-(M.α / 10)) := h7.trans h3
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC.le, Real.sqrt_mul hr, div_eq_mul_inv √(M.rateNormSq c₁ T R h κ x₀ b)]
        calc _ = 2 * √C.test * ((ρ / M.length (.ofReal T) κ) ^ (-(M.α / 10)) * (√m * (√(M.rateNormSq c₁ T R h κ x₀ b) * (√(M.invMob (.ofReal T) κ)⁻¹ * √(M.invMob (.ofReal T) κ)⁻¹)))) := by ring
          _ = _ := by rw [Real.mul_self_sqrt ha.le]

/-- `log(R/ℓ) ≥ log t ≥ 0`, and `Λ ≤ L`, `1 ≤ L`. -/
theorem log_facts : 0 ≤ Real.log (R / M.length (.ofReal T) κ) ∧ Real.log (ρ / M.length (.ofReal T) κ) ≤ errLog J M T κ R ∧ J.Λ ≤ errLog J M T κ R ∧ 1 ≤ errLog J M T κ R := by
  have h1 : Real.log (ρ / M.length (.ofReal T) κ) ≤ Real.log (R / M.length (.ofReal T) κ) :=
    Real.log_le_log (div_pos cx.ρ_pos cx.len_pos) (div_le_div_of_nonneg_right cx.ρ_lt.le cx.len_pos.le)
  have h2 := Real.log_nonneg cx.one_le_t
  have h3 := cx.basics.one_le
  unfold errLog
  refine ⟨h2.trans h1, ?_, ?_, ?_⟩ <;> nlinarith

/-- **The gradient at the layer `i`** (line 7119): the lower junction at the length `ρ_i`. -/
theorem layerGrad_le (i : ℕ) (hi : 4 * M.s₀ ≤ layerLength ρ i) :
    M.weightedGradSq (layerLength ρ i) (.ofReal R) h (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) (M.slowGrad (.ofReal R) h κ b) ^ (1 / 2 : ℝ) ≤
      .ofReal (3 * (Real.exp (i * J.slope) * (errLog J M T κ R + i) ^ 6) * (√(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ)) := by
  have hM := cx.adm
  have h0 := cx.s₀_pos
  have hℓ0 := cx.len_pos
  have ha := cx.a_pos
  have hδ := cx.basics.slope_pos
  have hr : 0 ≤ M.rateNormSq c₁ T R h κ x₀ b := rateNormSq_nonneg
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hρi : layerLength ρ i ≤ ρ := mul_le_of_le_one_right cx.ρ_pos.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hi0))
  have hρi0 : 0 < layerLength ρ i := by linarith
  have hlow := cx.inputs.lower T R κ (cx.le_ρ.trans cx.ρ_lt.le) cx.R_le cx.T_le (cx.inputs.hyp T κ cx.T_le cx.good R ⟨cx.len_le.trans cx.ρ_lt.le, cx.R_le⟩) h b x₀ (layerLength ρ i) cx.b_nonneg hi
    (hρi.trans cx.ρ_lt.le)
  simp only at hlow
  set ℓ := M.length (.ofReal T) κ with hℓ
  set s' := min (layerLength ρ i) ℓ with hs'
  have hs4 : 4 * M.s₀ ≤ s' := le_min hi cx.facts.le_length
  have hs0 : 0 < s' := by linarith
  -- the length `s'` is at least `e^{-i} ℓ`
  have hq : ℓ / s' ≤ Real.exp i := by
    rw [div_le_iff₀ hs0, hs', mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    refine le_min ?_ (le_mul_of_one_le_left hℓ0.le (Real.one_le_exp hi0))
    rw [layerLength, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact cx.len_le
  have hq0 : 0 < ℓ / s' := div_pos hℓ0 hs0
  have hlog : J.Λ ^ 2 + Real.log (R / s') ≤ errLog J M T κ R + i := by
    have e : R / s' = R / ℓ * (ℓ / s') := by field_simp
    have h1 := Real.log_le_log hq0 hq
    rw [Real.log_exp] at h1
    rw [e, Real.log_mul (div_pos cx.R_pos hℓ0).ne' hq0.ne', errLog, ← hℓ]
    linarith
  have hlog0 : 0 ≤ J.Λ ^ 2 + Real.log (R / s') := by
    have h1 : 1 ≤ R / s' := (one_le_div hs0).2 ((min_le_left _ _).trans (hρi.trans cx.ρ_lt.le))
    have := Real.log_nonneg h1
    positivity
  -- the envelope at `s'`
  have henv : M.invMob (.ofReal T) κ ≤ 8 * (Real.exp (i * J.slope) * M.slopeEnv J.slope T s') := by
    have h1 := env_step (δ := J.slope) hM cx.facts.le_T cx.κ_pos hs4 (min_le_right _ _) le_rfl
    have h2 := one_le_env hM cx.facts.le_T cx.κ_pos hδ.le hs4 (min_le_right _ _)
    refine cx.facts.flat.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))) (by norm_num))
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hq0.le hq hδ.le
  have hE0 : 0 < M.slopeEnv J.slope T s' := by linarith [one_le_env hM cx.facts.le_T cx.κ_pos hδ.le hs4 (min_le_right _ _)]
  set a := M.invMob (.ofReal T) κ
  set N := M.rateNormSq c₁ T R h κ x₀ b
  have e2 : M.weightedGradSq (layerLength ρ i) (.ofReal R) h (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) (M.slowGrad (.ofReal R) h κ b) =
      ∫⁻ k, .ofReal (M.size (layerLength ρ i) x₀ k ^ (-(1 / 2) : ℝ) * sqNorm (M.smooth (layerLength ρ i) *ᵥ M.condGrad (layerLength ρ i) (M.slowGrad (.ofReal R) h κ b) k)) ∂M.obsLaw (layerLength ρ i) (.ofReal R) h := by
    refine lintegral_congr fun k => ?_
    have h1 : 0 ≤ M.size (layerLength ρ i) x₀ k := zero_le_one.trans (one_le_obsSize hρi0.le x₀ k)
    rw [Real.rpow_neg h1]
  have h3 : (J.Λ ^ 2 + Real.log (R / s')) ^ 12 * N / (a * M.slopeEnv J.slope T s') ≤ (3 * (Real.exp (i * J.slope) * (errLog J M T κ R + i) ^ 6) * (√N / a)) ^ 2 := by
    have h4 : 1 / (a * M.slopeEnv J.slope T s') ≤ 8 * Real.exp (i * J.slope) / a ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * a ^ 2 = a * a := by ring
        _ ≤ a * (8 * (Real.exp (i * J.slope) * M.slopeEnv J.slope T s')) := mul_le_mul_of_nonneg_left henv ha.le
        _ = _ := by ring
    have h5 : 1 ≤ Real.exp (i * J.slope) := Real.one_le_exp (by positivity)
    have hLi : 0 ≤ errLog J M T κ R + i := hlog0.trans hlog
    calc _ = (J.Λ ^ 2 + Real.log (R / s')) ^ 12 * N * (1 / (a * M.slopeEnv J.slope T s')) := by ring
      _ ≤ (errLog J M T κ R + i) ^ 12 * N * (8 * Real.exp (i * J.slope) / a ^ 2) := by gcongr
      _ = 8 * Real.exp (i * J.slope) * ((errLog J M T κ R + i) ^ 12 * N / a ^ 2) := by ring
      _ ≤ 9 * Real.exp (i * J.slope) ^ 2 * ((errLog J M T κ R + i) ^ 12 * N / a ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
      _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hr]
        ring
  rw [e2]
  refine (ENNReal.rpow_le_rpow (hlow.trans (ENNReal.ofReal_le_ofReal h3)) (by norm_num)).trans_eq ?_
  have hLi : 0 ≤ errLog J M T κ R + i := hlog0.trans hlog
  rw [← NoiseLayer.ofReal_sqrt, Real.sqrt_sq (by positivity)]

/-- `a ≤ C (ℓ/4s₀)^{Cḡ}` (e.junc.static). -/
theorem invMob_le_rpow : M.invMob (.ofReal T) κ ≤ C.hyp * C.growth * C.start * (M.length (.ofReal T) κ / (4 * M.s₀)) ^ (C.growth * J.gbar) := by
  have p1 := cx.cpos.hyp
  have p2 := cx.cpos.growth
  have p3 := cx.cpos.start
  have hx : 0 < M.length (.ofReal T) κ / (4 * M.s₀) := div_pos cx.len_pos (by linarith [cx.s₀_pos])
  have H := (cx.inputs.hyp T κ cx.T_le cx.good T ⟨cx.facts.length_le_T, le_rfl⟩).invMob_le _ ⟨cx.facts.le_length, le_rfl⟩
  rw [min_eq_left cx.facts.length_le_T, invMobAt_length cx.adm cx.facts.le_T cx.κ_pos] at H
  have h2 := cx.inputs.growth _ _ le_rfl cx.facts.le_length (cx.facts.length_le_T.trans cx.T_le)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  calc _ ≤ ENNReal.ofReal C.hyp * (.ofReal (C.growth * (M.length (.ofReal T) κ / (4 * M.s₀)) ^ (C.growth * J.gbar)) * .ofReal C.start) := by
        refine H.trans (mul_le_mul_right (h2.trans (mul_le_mul_right cx.inputs.start _)) _)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul p1.le]
        congr 1
        ring

/-- **The last layer**, lines 7125–7131. -/
theorem lastLayer_le (hA : 8 * (C.test + 2) * C.growth ≤ A) {P : ℝ≥0∞} {i₀ : ℕ} (hr4 : 4 * M.s₀ ≤ layerLength ρ i₀) (hi₀ : layerLength ρ i₀ ≤ Real.exp 1 * (4 * M.s₀))
    (h1 : .ofReal (M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ v (fun _ => 1) i₀ ≤
      .ofReal (C.test * min ((ρ / M.length (.ofReal T) κ) ^ (-M.α)) (Real.exp (J.Λ / 2) * (ρ / M.length (.ofReal T) κ) ^ C.test * (layerLength ρ i₀ / M.length (.ofReal T) κ) ^ (M.α / 4))) * P) :
    (ENNReal.ofReal (2 * M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ v (fun _ => 1) i₀ * .ofReal (M.energy (.ofReal R) h (M.slowGrad (.ofReal R) h κ b) (M.slowGrad (.ofReal R) h κ b))) ^ (1 / 2 : ℝ) ≤
      .ofReal (√(2 * C.test * (Real.exp 1 * (C.hyp * C.growth * C.start))) * ((ρ / M.length (.ofReal T) κ) ^ (-(M.α / 10)) * (√(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ))) * P ^ (1 / 2 : ℝ) := by
  have p1 := cx.cpos.hyp
  have p2 := cx.cpos.growth
  have p3 := cx.cpos.start
  have p4 := cx.cpos.test
  have h0 := cx.s₀_pos
  have ha := cx.a_pos
  have hℓ0 := cx.len_pos
  have ht1 := cx.one_le_t
  have hr : 0 ≤ M.rateNormSq c₁ T R h κ x₀ b := rateNormSq_nonneg
  have hE := cx.energy_le (h := h) (x₀ := x₀)
  have hA' : 8 * (C.test + 2) * (C.growth * J.gbar) ≤ 1 := by
    calc _ = 8 * (C.test + 2) * C.growth * J.gbar := by ring
      _ ≤ A * J.gbar := mul_le_mul_of_nonneg_right hA cx.basics.gbar_pos.le
      _ ≤ 1 := cx.basics.gbar_le
  have hx : Real.exp (2 * J.Λ) ≤ M.length (.ofReal T) κ / (4 * M.s₀) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [cx.facts.length_ge]
  have hr' : layerLength ρ i₀ / M.length (.ofReal T) κ ≤ Real.exp 1 / (M.length (.ofReal T) κ / (4 * M.s₀)) := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right hi₀ hℓ0.le
  have key := last_factor_le p4 (alpha_mem cx.adm).1 cx.basics.one_le ht1 hx (div_nonneg (by linarith) hℓ0.le) hr' (by positivity) cx.invMob_le_rpow hA'
  set t := ρ / M.length (.ofReal T) κ
  have ht0 : 0 < t := by linarith
  have hli : 0 ≤ layerLength ρ i₀ / M.length (.ofReal T) κ := div_nonneg (by linarith) hℓ0.le
  set m := min (t ^ (-M.α)) (Real.exp (J.Λ / 2) * t ^ C.test * (layerLength ρ i₀ / M.length (.ofReal T) κ) ^ (M.α / 4))
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  set a := M.invMob (.ofReal T) κ
  set N := M.rateNormSq c₁ T R h κ x₀ b
  set D := C.hyp * C.growth * C.start
  have hD : 0 < D := by positivity
  have h2 : 2 * C.test * m * (N / a) ≤ (√(2 * C.test * (Real.exp 1 * D)) * (t ^ (-(M.α / 10)) * (√N / a))) ^ 2 := by
    have e : (t ^ (-(M.α / 10))) ^ 2 = t ^ (-(M.α / 5)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hr, Real.sq_sqrt (by positivity), e]
    calc _ = 2 * C.test * (a * m) * (N / a ^ 2) := by field_simp
      _ ≤ 2 * C.test * (Real.exp 1 * D * t ^ (-(M.α / 5))) * (N / a ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : ENNReal.ofReal (2 * M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ v (fun _ => 1) i₀ * .ofReal (M.energy (.ofReal R) h (M.slowGrad (.ofReal R) h κ b) (M.slowGrad (.ofReal R) h κ b)) ≤
      .ofReal ((√(2 * C.test * (Real.exp 1 * D)) * (t ^ (-(M.α / 10)) * (√N / a))) ^ 2) * P := by
    rw [ENNReal.ofReal_mul zero_le_two, mul_assoc (ENNReal.ofReal 2)]
    calc _ ≤ ENNReal.ofReal 2 * (.ofReal (C.test * m) * P) * .ofReal (N / a) := mul_le_mul' (mul_le_mul_right h1 _) (ENNReal.ofReal_le_ofReal hE)
      _ = .ofReal (2 * C.test * m * (N / a)) * P := by
          rw [show 2 * C.test * m * (N / a) = 2 * (C.test * m) * (N / a) by ring, ENNReal.ofReal_mul (p := 2 * (C.test * m)) (by positivity), ENNReal.ofReal_mul (p := 2) zero_le_two]
          ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← NoiseLayer.ofReal_sqrt, Real.sqrt_sq (by positivity)]

end ErrCtx

end GoodRate

end Phi44Eps.Proofs
