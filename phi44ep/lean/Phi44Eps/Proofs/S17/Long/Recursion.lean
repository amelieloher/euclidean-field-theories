module

public import Phi44Eps.Proofs.S17.Long.GradBound
import Phi44Eps.Proofs.S17.Long.Exact
import Phi44Eps.Proofs.S17.Long.Kernels
import Phi44Eps.Proofs.S17.Long.Moments
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels

/-!
# The recursion for the variance of `f_s`

Paper `paper/phi44eps.tex`, Step 3 of the proof of Lemma 17.7 (lines 7347–7365). `VarLe s X` is `𝒱_s ≤ X`, for `𝒱_s = s^α E[f_s²]/(ℓ^{2α}B)`. The exact identity, the bound of the small difference and
e.junc.gradient give `𝒱_s ≤ Λ^C (ℓ/s)^{c₃} (1+𝒱_{s/e})^{1/2}` (`var_step`). On the first e-fold `𝒱_s ≤ Λ^C` (`var_base`), this bound propagates (`var_le`), and one more use of the recursion makes the variance small
from `r_*/e` on. With e.junc.gradient this proves the bound of the lemma (`slow_bound`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

open MobilityBounds

variable {c₁ C₁ C₂ E Rmax R ℓ κ B : ℝ} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

/-- `𝒱_s ≤ X`. -/
@[expose] def VarLe (M : ObsModel) (R ℓ κ B : ℝ) (h b : M.Fld) (s X : ℝ) : Prop :=
  .ofReal (s ^ M.α) * ∫⁻ q, .ofReal (cellFun M R ℓ κ h b s q ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ ENNReal.ofReal (X * (ℓ ^ (2 * M.α) * B))

private theorem VarLe.mono {s X X' : ℝ} (h0 : 0 ≤ ℓ ^ (2 * M.α) * B) (hX : X ≤ X') (H : VarLe M R ℓ κ B h b s X) : VarLe M R ℓ κ B h b s X' :=
  H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hX h0))

/-- `⟨D_{s,R} v, g⟩ = ⟨(K_s^{-1}D_{s,R}) K_s^{1/2} g, K_s^{1/2} v⟩`. -/
private theorem window_pairing (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) (v g : M.Fld) :
    (M.window s (.ofReal R) *ᵥ v) ⬝ᵥ g = (Matrix.circulant (layerKernel M.N M.ε s R) *ᵥ (M.smooth s *ᵥ g)) ⬝ᵥ (M.smooth s *ᵥ v) := by
  set A := Matrix.circulant (layerKernel M.N M.ε s R) with hA
  have h1 : M.window s (.ofReal R) = M.smooth s * (A * M.smooth s) := by
    have h2 : A * M.smooth s = M.smooth s * A := ((IsConv.of_kernel (layerKernel M.N M.ε s R)).commute (isConv_heat (N := M.N) (s ^ 2 / 2))).eq
    have h3 : M.smooth s * M.smooth s = heat M.N (s ^ 2) := by rw [← heat_half, heat_mul, add_halves]
    rw [h2, ← Matrix.mul_assoc, h3]
    exact (heat_mul_layer hM.ε_nonneg hs hsR).symm
  have h4 : (M.window s (.ofReal R) *ᵥ v) ⬝ᵥ g = v ⬝ᵥ (M.window s (.ofReal R) *ᵥ g) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, window_symm hM hs (ENNReal.ofReal_le_ofReal hsR)]
  rw [h4, h1, ← Matrix.mulVec_mulVec, ← SmoothGrad.smooth_dotProduct, dotProduct_comm, ← Matrix.mulVec_mulVec]

private theorem kernelNorm_layer_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) {s : ℝ} (hs : ℓ ≤ s) (hsR : s ≤ R) :
    0 ≤ kernelNorm c₁ R (layerKernel M.N M.ε s R) ∧ kernelNorm c₁ R (layerKernel M.N M.ε s R) ≤ J.Λ ^ 2 * s ^ (-M.α) := by
  have hM := I.adm
  have hs0 := (H.length_pos I).trans_le hs
  have hR0 := hs0.trans_le hsR
  have hε : M.ε ≤ 1 / 5 := hM.ε_le
  have h2 := I.two_le
  have h3 := H.length_ge
  have hc := I.c_pos
  have hc' := I.c_le
  have hd : 0 ≤ M.d s := Mobility.cutMass_nonneg (by linarith) hs0
  refine ⟨sum_nonneg fun x _ => mul_nonneg (layerKernel_nonneg hM.ε_nonneg hε x) (Real.exp_pos _).le, ?_⟩
  have h4 : c₁ / (2 * R) * R ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have h5 := sum_layer_le (N := M.N) hM.ε_nonneg hε hs0 hsR (by linarith) h4
  have h6 : kernelNorm c₁ R (layerKernel M.N M.ε s R) = ∑ x, Real.exp (c₁ / (2 * R) * torusNorm x) * layerKernel M.N M.ε s R x :=
    sum_congr rfl fun x _ => by rw [mul_comm, mul_div_right_comm]
  rw [h6]
  refine h5.trans ((mul_le_mul I.heat_le (I.d_le s hs0) hd I.Λ_pos.le).trans_eq ?_)
  ring

/-- **The recursion** (line 7352): `𝒱_s ≤ Λ^C (ℓ/s)^{c₃} (1 + 𝒱_{s/e})^{1/2}`. -/
theorem var_step (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) {t : ℝ} (ht : ℓ ≤ t) (htR : Real.exp 1 * t < R) {X : ℝ} (hX : 0 ≤ X)
    (hV : VarLe M R ℓ κ B h b t X) : VarLe M R ℓ κ B h b (Real.exp 1 * t) (J.Λ ^ (E + 21) * (ℓ / (Real.exp 1 * t)) ^ junctionC₃ * √(X + 1)) := by
  have hM := I.adm
  obtain ⟨he2, -⟩ := exp_one_mem
  have hℓ := H.length_pos I
  have hΛ := I.Λ_pos
  have hB := H.B_nonneg
  have hW := gradient_bound I H ht htR.le hX hV
  set s := Real.exp 1 * t with hs
  have hℓs : ℓ ≤ s := by nlinarith
  have hs0 := hℓ.trans_le hℓs
  have hss : M.s₀ < s := by linarith [H.length_ge, I.two_le]
  have hκ := H.rate_pos
  have hsα : 0 < s ^ M.α := Real.rpow_pos_of_pos hs0 _
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  set f := cellFun M R ℓ κ h b s with hf
  set g : M.Fld → M.Fld := fun k => M.smooth s *ᵥ spinGradient f k with hg
  set 𝒦 := layerKernel M.N M.ε s R with h𝒦
  set u : M.Fld → M.Fld := fun k => Matrix.circulant 𝒦 *ᵥ g k with hu
  have hgm : Measurable g := measurable_smoothGrad M s _
  have hum : Measurable u := by
    refine Measurable.of_eval fun x => ?_
    exact Finset.measurable_fun_sum _ fun y _ => (hgm.eval (a := y)).const_mul _
  have hf2 := (memLp_fmn hM hss htR (H.memLp_fast I) (ℓ ^ M.α) b).1
  -- the identity
  have h1 : κ * ∫ q, f q ^ 2 ∂M.obsLaw s (.ofReal R) h = ∫ q, u q ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.slowGrad (.ofReal R) h κ b) q - (κ * ℓ ^ M.α) • b)) ∂M.obsLaw s (.ofReal R) h := by
    rw [hf, exact_identity hM hss htR hκ (ℓ ^ M.α) h b]
    exact integral_congr_ae (.of_forall fun q => window_pairing hM hs0 htR.le _ _)
  have h2 := H.grad s ⟨hℓs, htR.le⟩ u hum
  rw [← h1] at h2
  -- the weight of `u`
  obtain ⟨hk0, hk1⟩ := kernelNorm_layer_le I H hℓs htR.le
  have h3 : M.weightedSq R h x₀ s u ≤ .ofReal ((J.Λ ^ 3 * s ^ (-M.α)) ^ 2) * M.weightedSq R h x₀ s g := by
    refine (I.conv R s h x₀ 𝒦 (H.length_ge.trans hℓs) htR.le H.R_le H.size_le (fun x => layerKernel_nonneg hM.ε_nonneg hM.ε_le x) (H.log_le I hℓs) g).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc J.Λ * J.Λ * kernelNorm c₁ R 𝒦 ^ 2 ≤ J.Λ * J.Λ * (J.Λ ^ 2 * s ^ (-M.α)) ^ 2 := by gcongr
      _ = _ := by ring
  have hp : J.Λ ^ (-J.k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos I.one_le (by linarith [I.one_le_k])
  have h4 : M.weightedSq R h x₀ s u ≤ .ofReal ((J.Λ ^ 21 * s ^ (-M.α) * √(X + 1) * ℓ ^ M.α * √B) ^ 2) := by
    refine (h3.trans (mul_le_mul_right hW _)).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ℓ ^ (2 * M.α) = (ℓ ^ M.α) ^ 2 := by rw [two_mul, Real.rpow_add hℓ, sq]
    simp only [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (by linarith : 0 ≤ X + 1)]
    rw [e1]
    calc (J.Λ ^ 3) ^ 2 * (s ^ (-M.α)) ^ 2 * (J.Λ ^ 36 * (X + J.Λ ^ (-J.k)) * ((ℓ ^ M.α) ^ 2 * B)) ≤ (J.Λ ^ 3) ^ 2 * (s ^ (-M.α)) ^ 2 * (J.Λ ^ 36 * (X + 1) * ((ℓ ^ M.α) ^ 2 * B)) := by gcongr
      _ = _ := by ring
  have hN0 : 0 ≤ J.Λ ^ 21 * s ^ (-M.α) * √(X + 1) * ℓ ^ M.α * √B := by positivity
  have h5 : M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) ≤ .ofReal (J.Λ ^ 21 * s ^ (-M.α) * √(X + 1) * ℓ ^ M.α * √B) := by
    refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow hN0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hr : 0 ≤ (ℓ / s) ^ junctionC₃ := Real.rpow_nonneg (by positivity) _
  have hE : 0 < J.Λ ^ E := Real.rpow_pos_of_pos hΛ _
  have hI0 : 0 ≤ ∫ q, f q ^ 2 ∂M.obsLaw s (.ofReal R) h := integral_nonneg fun q => sq_nonneg _
  have h6 := h2.trans (mul_le_mul_right h5 _)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), abs_of_nonneg (mul_nonneg hκ.le hI0)] at h6
  have h7 : s ^ M.α * ∫ q, f q ^ 2 ∂M.obsLaw s (.ofReal R) h ≤ J.Λ ^ (E + 21) * (ℓ / s) ^ junctionC₃ * √(X + 1) * (ℓ ^ (2 * M.α) * B) := by
    have e1 : ℓ ^ (2 * M.α) = ℓ ^ M.α * ℓ ^ M.α := by rw [two_mul, Real.rpow_add hℓ]
    have e2 : J.Λ ^ (E + 21) = J.Λ ^ E * J.Λ ^ 21 := by rw [Real.rpow_add hΛ]; norm_num
    have e3 : s ^ M.α * s ^ (-M.α) = 1 := by rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
    refine le_of_mul_le_mul_left ?_ hκ
    calc κ * (s ^ M.α * ∫ q, f q ^ 2 ∂M.obsLaw s (.ofReal R) h) = s ^ M.α * (κ * ∫ q, f q ^ 2 ∂M.obsLaw s (.ofReal R) h) := by ring
      _ ≤ s ^ M.α * (J.Λ ^ E * (ℓ / s) ^ junctionC₃ * √B * (κ * ℓ ^ M.α) * (J.Λ ^ 21 * s ^ (-M.α) * √(X + 1) * ℓ ^ M.α * √B)) := mul_le_mul_of_nonneg_left h6 hsα.le
      _ = (s ^ M.α * s ^ (-M.α)) * (√B * √B) * (κ * (J.Λ ^ E * J.Λ ^ 21 * (ℓ / s) ^ junctionC₃ * √(X + 1) * (ℓ ^ M.α * ℓ ^ M.α))) := by ring
      _ = _ := by rw [e3, Real.mul_self_sqrt hB, e1, e2]; ring
  unfold VarLe
  rw [← ofReal_integral_eq_lintegral_ofReal hf2.integrable_sq (.of_forall fun q => sq_nonneg _), ← ENNReal.ofReal_mul hsα.le]
  exact ENNReal.ofReal_le_ofReal h7

/-- The first e-fold (line 7357). -/
theorem var_base (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) (hE : 0 ≤ E) {s : ℝ} (hs : ℓ ≤ s) (hse : s ≤ Real.exp 1 * ℓ) (hsR : s < R) :
    VarLe M R ℓ κ B h b s (J.Λ ^ (E + 6)) := by
  have hM := I.adm
  obtain ⟨he2, he3⟩ := exp_one_mem
  have hℓ := H.length_pos I
  have hs0 := hℓ.trans_le hs
  have hss : M.s₀ < s := by linarith [H.length_ge, I.two_le]
  have hΛ := I.Λ_pos
  have hΛ1 := I.one_le
  have hB := H.B_nonneg
  have hsα : 0 < s ^ M.α := Real.rpow_pos_of_pos hs0 _
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  have hd : 0 ≤ M.d s := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) hs0
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hY2 : MemLp (M.fast (.ofReal R) h κ b) 2 (M.etaLaw (.ofReal R) h) := (H.memLp_fast I).mono_exponent (by norm_num)
  have hE0 : 0 < J.Λ ^ E := Real.rpow_pos_of_pos hΛ _
  have e1 : ℓ ^ (2 * M.α) = ℓ ^ M.α * ℓ ^ M.α := by rw [two_mul, Real.rpow_add hℓ]
  have hS0 : 0 ≤ sqNorm b := sum_nonneg fun x _ => sq_nonneg _
  have two {μ : Measure M.Fld} {F : M.Fld → ℝ} (hF : AEStronglyMeasurable F μ) : ∫⁻ q, .ofReal (F q ^ 2) ∂μ = eLpNorm F 2 μ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hF, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    refine lintegral_congr fun q => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h1 := eLpNorm_fmn_le hM hss hsR (measurable_fast M _ h κ b) hY2 (ℓ ^ M.α) b (m := 2) (by norm_num)
  rw [ENNReal.ofReal_ofNat, abs_of_pos hℓα] at h1
  set N : ℝ := ℓ ^ M.α * (NaturalSize.expMoment 2 * √(M.d s * sqNorm b)) with hN
  have hN2 : (ENNReal.ofReal N) ^ 2 ≤ .ofReal (ℓ ^ (2 * M.α) * (J.Λ ^ 2 * (M.d s * (J.Λ ^ 2 * B)))) := by
    have h3 : ENNReal.ofReal N ≤ .ofReal (ℓ ^ M.α * (J.Λ * √(M.d s * sqNorm b))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right I.moment_two (Real.sqrt_nonneg _)) hℓα.le)
    refine (pow_le_pow_left' h3 2).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hd hS0), e1, ← sq]
    have := H.sqNorm_le I
    gcongr
  have h4 : ∫⁻ q, .ofReal (cellFun M R ℓ κ h b s q ^ 2) ∂M.obsLaw s (.ofReal R) h ≤ .ofReal (2 * (J.Λ ^ E * ℓ ^ M.α * B) + 2 * (ℓ ^ (2 * M.α) * (J.Λ ^ 2 * (M.d s * (J.Λ ^ 2 * B))))) := by
    rw [two (contDiff_fmn hM hss (H.memLp_fast I) _ b hsR).continuous.aestronglyMeasurable]
    refine (pow_le_pow_left' h1 2).trans ?_
    have h5 (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
      have h6 := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
      norm_num at h6
      rwa [mul_add] at h6
    refine (h5 _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← two (measurable_fast M _ h κ b).aestronglyMeasurable]
    exact add_le_add (mul_le_mul_right H.fast _) (mul_le_mul_right hN2 _)
  unfold VarLe
  refine (mul_le_mul_right h4 _).trans ?_
  rw [← ENNReal.ofReal_mul hsα.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : s ^ M.α ≤ J.Λ * ℓ ^ M.α := by
    refine (Real.rpow_le_rpow hs0.le hse (by linarith [(alpha_bounds hM).1])).trans ?_
    rw [Real.mul_rpow (by linarith) hℓ.le]
    refine mul_le_mul_of_nonneg_right ?_ hℓα.le
    calc Real.exp 1 ^ M.α ≤ Real.exp 1 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(alpha_bounds hM).2])
      _ = Real.exp 1 ^ 2 := Real.rpow_two _
      _ ≤ J.Λ := by nlinarith [I.Λ_ge]
  have h7 : s ^ M.α * M.d s ≤ J.Λ := by
    refine (mul_le_mul_of_nonneg_left (I.d_le s hs0) hsα.le).trans_eq ?_
    have h9 : s ^ M.α * s ^ (-M.α) = 1 := by rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
    linear_combination J.Λ * h9
  have e2 : J.Λ ^ (E + 6) = J.Λ ^ E * J.Λ ^ 6 := by rw [Real.rpow_add hΛ]; norm_num
  have h8 : 1 ≤ J.Λ ^ E := Real.one_le_rpow hΛ1 hE
  have hQ : 0 ≤ ℓ ^ M.α * ℓ ^ M.α * B := by positivity
  calc s ^ M.α * (2 * (J.Λ ^ E * ℓ ^ M.α * B) + 2 * (ℓ ^ (2 * M.α) * (J.Λ ^ 2 * (M.d s * (J.Λ ^ 2 * B)))))
      = 2 * (s ^ M.α * (J.Λ ^ E * ℓ ^ M.α * B)) + 2 * (ℓ ^ M.α * ℓ ^ M.α * (J.Λ ^ 4 * ((s ^ M.α * M.d s) * B))) := by rw [e1]; ring
    _ ≤ 2 * (J.Λ * ℓ ^ M.α * (J.Λ ^ E * ℓ ^ M.α * B)) + 2 * (ℓ ^ M.α * ℓ ^ M.α * (J.Λ ^ 4 * (J.Λ * B))) := by gcongr
    _ = (2 * J.Λ * J.Λ ^ E + 2 * J.Λ ^ 5) * (ℓ ^ M.α * ℓ ^ M.α * B) := by ring
    _ ≤ (J.Λ ^ E * J.Λ ^ 6) * (ℓ ^ M.α * ℓ ^ M.α * B) := by
        refine mul_le_mul_of_nonneg_right ?_ hQ
        have h9 : J.Λ ≤ J.Λ ^ 5 := le_self_pow₀ hΛ1 (by norm_num)
        have h10 : J.Λ ^ 5 ≤ J.Λ ^ E * J.Λ ^ 5 := le_mul_of_one_le_left (by positivity) h8
        have h11 : J.Λ * J.Λ ^ E ≤ J.Λ ^ E * J.Λ ^ 5 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h9 hE0.le
        have h12 : 16 * (J.Λ ^ E * J.Λ ^ 5) ≤ J.Λ * (J.Λ ^ E * J.Λ ^ 5) := mul_le_mul_of_nonneg_right I.Λ_ge (by positivity)
        have h13 : 0 ≤ J.Λ ^ E * J.Λ ^ 5 := by positivity
        calc _ ≤ J.Λ * (J.Λ ^ E * J.Λ ^ 5) := by linarith
          _ = _ := by ring
    _ = _ := by rw [e1, e2]

/-- `Λ^{E+21} (1 + Λ^{2E+60})^{1/2} ≤ Λ^{2E+52}`. -/
private theorem sqrt_step (I : Inputs c₁ C₁ C₂ J M Rmax) (hE : 0 ≤ E) : J.Λ ^ (E + 21) * √(J.Λ ^ (2 * E + 60) + 1) ≤ J.Λ ^ (2 * E + 52) := by
  have hΛ := I.Λ_pos
  have h1 : 1 ≤ J.Λ ^ (2 * E + 60) := Real.one_le_rpow I.one_le (by linarith)
  have h2 : √(J.Λ ^ (2 * E + 60) + 1) ≤ J.Λ ^ (E + 31) := by
    rw [Real.sqrt_le_left (Real.rpow_nonneg hΛ.le _), ← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
    calc J.Λ ^ (2 * E + 60) + 1 ≤ J.Λ ^ (2 : ℝ) * J.Λ ^ (2 * E + 60) := by
          rw [Real.rpow_two]
          have h3 : 2 ≤ J.Λ ^ 2 := by nlinarith [I.Λ_ge]
          linarith [mul_le_mul_of_nonneg_right h3 (zero_le_one.trans h1)]
      _ = _ := by rw [← Real.rpow_add hΛ]; congr 1; push_cast; ring
  refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hΛ.le _)).trans_eq ?_
  rw [← Real.rpow_add hΛ]
  congr 1
  ring

/-- `𝒱_s ≤ Λ^C` for `ℓ ≤ s < R` (line 7362). -/
theorem var_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) (hE : 0 ≤ E) {s : ℝ} (hs : ℓ ≤ s) (hsR : s < R) : VarLe M R ℓ κ B h b s (J.Λ ^ (2 * E + 60)) := by
  have hℓ := H.length_pos I
  have hΛ := I.Λ_pos
  obtain ⟨he2, -⟩ := exp_one_mem
  have h0 : 0 ≤ ℓ ^ (2 * M.α) * B := mul_nonneg (Real.rpow_nonneg hℓ.le _) H.B_nonneg
  have key (n : ℕ) : ∀ s : ℝ, ℓ ≤ s → s < R → s ≤ Real.exp 1 ^ (n + 1) * ℓ → VarLe M R ℓ κ B h b s (J.Λ ^ (2 * E + 60)) := by
    induction n with
    | zero =>
      intro s hs hsR hn
      exact (var_base I H hE hs (by simpa using hn) hsR).mono h0 (Real.rpow_le_rpow_of_exponent_le I.one_le (by linarith))
    | succ n ih =>
      intro s hs hsR hn
      rcases le_or_gt s (Real.exp 1 * ℓ) with h1 | h1
      · exact (var_base I H hE hs h1 hsR).mono h0 (Real.rpow_le_rpow_of_exponent_le I.one_le (by linarith))
      have he : Real.exp 1 * (s / Real.exp 1) = s := mul_div_cancel₀ s (Real.exp_pos 1).ne'
      have h2 : ℓ ≤ s / Real.exp 1 := by rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]; exact h1.le
      have h3 : s / Real.exp 1 ≤ s := div_le_self (hℓ.le.trans hs) (by linarith)
      have h4 : s / Real.exp 1 ≤ Real.exp 1 ^ (n + 1) * ℓ := by
        rw [div_le_iff₀ (Real.exp_pos 1)]
        exact hn.trans_eq (by ring)
      have h5 := var_step I H h2 (by rwa [he]) (Real.rpow_nonneg hΛ.le _) (ih _ h2 (h3.trans_lt hsR) h4)
      rw [he] at h5
      refine h5.mono h0 ?_
      have h6 : (ℓ / s) ^ junctionC₃ ≤ 1 := Real.rpow_le_one (div_nonneg hℓ.le (hℓ.le.trans hs)) ((div_le_one (hℓ.trans_le hs)).2 hs) (by unfold junctionC₃; norm_num)
      calc _ ≤ J.Λ ^ (E + 21) * 1 * √(J.Λ ^ (2 * E + 60) + 1) := by gcongr
        _ ≤ J.Λ ^ (2 * E + 52) := by rw [mul_one]; exact sqrt_step I hE
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le I.one_le (by linarith)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / ℓ) (show 1 < Real.exp 1 by linarith)
  refine key n s hs hsR ?_
  rw [← div_le_iff₀ hℓ]
  exact hn.le.trans (pow_le_pow_right₀ (by linarith) (by omega))

/-- **The bound of Lemma 17.7** for one cell. -/
theorem slow_bound (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) (hE : 0 ≤ E) {s : ℝ} (hs : J.Λ ^ (junctionC₃ * J.k / 4) * ℓ ≤ s) (hsR : s ≤ R) :
    M.weightedSq R h x₀ s (fun k => M.smooth s *ᵥ spinGradient (cellFun M R ℓ κ h b s) k) ≤ .ofReal (J.Λ ^ (2 * E + 97 - junctionC₄ * J.k) * ℓ ^ (2 * M.α) * B) := by
  have hℓ := H.length_pos I
  have hΛ := I.Λ_pos
  have hΛ1 := I.one_le
  have hΛ16 := I.Λ_ge
  have hB := H.B_nonneg
  obtain ⟨he2, he3⟩ := exp_one_mem
  have he0 := Real.exp_pos 1
  set r := J.Λ ^ (junctionC₃ * J.k / 4) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hΛ _
  have hr1 : Real.exp 1 * Real.exp 1 ≤ r := by
    have h1 : J.Λ ^ (1 : ℝ) ≤ r := Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith [I.k_ge])
    rw [Real.rpow_one] at h1
    nlinarith
  have hs0 : 0 < s := (mul_pos hr0 hℓ).trans_le hs
  set t := s / Real.exp 1 with ht
  have ht0 : 0 < t := div_pos hs0 he0
  have hst : Real.exp 1 * t = s := mul_div_cancel₀ s he0.ne'
  set t' := t / Real.exp 1 with ht'
  have htt : Real.exp 1 * t' = t := mul_div_cancel₀ t he0.ne'
  have h1 : ℓ ≤ t' := by
    rw [ht', ht, div_div, le_div_iff₀ (mul_pos he0 he0), mul_comm]
    exact (mul_le_mul_of_nonneg_right hr1 hℓ.le).trans hs
  have h2 : t < R := (div_lt_self hs0 (by linarith)).trans_le hsR
  have h3 : t' < t := div_lt_self ht0 (by linarith)
  have h4 : ℓ ≤ t := h1.trans h3.le
  have hv := var_step I H h1 (by rwa [htt]) (Real.rpow_nonneg hΛ.le _) (var_le I H hE h1 (h3.trans h2))
  rw [htt] at hv
  have hc4 : junctionC₃ * J.k / 4 * junctionC₃ = junctionC₄ * J.k := by unfold junctionC₄; ring
  have h5 : (ℓ / t) ^ junctionC₃ ≤ J.Λ * J.Λ ^ (-(junctionC₄ * J.k)) := by
    have h6 : ℓ / t ≤ Real.exp 1 * r⁻¹ := by
      rw [div_le_iff₀ ht0, ht, ← div_eq_mul_inv, div_mul_div_comm, mul_comm r, mul_div_mul_left _ _ he0.ne', le_div_iff₀ hr0, mul_comm]
      exact hs
    refine (Real.rpow_le_rpow (div_nonneg hℓ.le ht0.le) h6 (by unfold junctionC₃; norm_num)).trans ?_
    rw [Real.mul_rpow he0.le (inv_nonneg.2 hr0.le), Real.inv_rpow hr0.le, hr, ← Real.rpow_mul hΛ.le, hc4, ← Real.rpow_neg hΛ.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hΛ.le _)
    calc Real.exp 1 ^ junctionC₃ ≤ Real.exp 1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold junctionC₃; norm_num)
      _ ≤ J.Λ := by rw [Real.rpow_one]; linarith
  have h0 : 0 ≤ ℓ ^ (2 * M.α) * B := mul_nonneg (Real.rpow_nonneg hℓ.le _) hB
  have h7 : J.Λ ^ (E + 21) * (ℓ / t) ^ junctionC₃ * √(J.Λ ^ (2 * E + 60) + 1) ≤ J.Λ ^ (2 * E + 60 - junctionC₄ * J.k) := by
    calc _ ≤ J.Λ ^ (E + 21) * (J.Λ * J.Λ ^ (-(junctionC₄ * J.k))) * √(J.Λ ^ (2 * E + 60) + 1) := by gcongr
      _ = J.Λ ^ (E + 21) * √(J.Λ ^ (2 * E + 60) + 1) * (J.Λ * J.Λ ^ (-(junctionC₄ * J.k))) := by ring
      _ ≤ J.Λ ^ (2 * E + 52) * (J.Λ * J.Λ ^ (-(junctionC₄ * J.k))) := mul_le_mul_of_nonneg_right (sqrt_step I hE) (mul_nonneg hΛ.le (Real.rpow_nonneg hΛ.le _))
      _ = J.Λ ^ (2 * E + 53 - junctionC₄ * J.k) := by
          have h8 : J.Λ * J.Λ ^ (-(junctionC₄ * J.k)) = J.Λ ^ (1 + -(junctionC₄ * J.k)) := by rw [Real.rpow_add hΛ, Real.rpow_one]
          rw [h8, ← Real.rpow_add hΛ]
          congr 1
          ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith)
  have hG := gradient_bound I H h4 (by rw [hst]; exact hsR) (Real.rpow_nonneg hΛ.le _) (hv.mono h0 h7)
  rw [hst] at hG
  refine hG.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (J.Λ ^ (2 * E + 97 - junctionC₄ * J.k))]
  refine mul_le_mul_of_nonneg_right ?_ h0
  have h8 : J.Λ ^ (-J.k) ≤ J.Λ ^ (2 * E + 60 - junctionC₄ * J.k) := by
    refine Real.rpow_le_rpow_of_exponent_le hΛ1 ?_
    have := I.one_le_k
    unfold junctionC₄ junctionC₃
    linarith
  have h9 : 0 < J.Λ ^ (2 * E + 60 - junctionC₄ * J.k) := Real.rpow_pos_of_pos hΛ _
  calc J.Λ ^ 36 * (J.Λ ^ (2 * E + 60 - junctionC₄ * J.k) + J.Λ ^ (-J.k)) ≤ J.Λ ^ 36 * (J.Λ * J.Λ ^ (2 * E + 60 - junctionC₄ * J.k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
    _ = J.Λ ^ (37 : ℝ) * J.Λ ^ (2 * E + 60 - junctionC₄ * J.k) := by
        rw [← mul_assoc, ← pow_succ]
        norm_num
    _ = _ := by rw [← Real.rpow_add hΛ]; congr 1; ring

end Phi44Eps.Proofs.LongLengths
