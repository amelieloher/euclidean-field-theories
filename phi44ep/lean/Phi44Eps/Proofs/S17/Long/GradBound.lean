module

public import Phi44Eps.Proofs.S17.Long.Inputs
public import Phi44Eps.Proofs.S17.Long.Smooth
import Phi44Eps.Proofs.S17.Long.Exact
import Phi44Eps.Proofs.S17.Long.FarTerm
import Phi44Eps.Proofs.S17.Long.Moments
import Phi44Eps.Proofs.S17.Long.Tower
import Phi44Eps.Proofs.S17.Long.Weights
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S17.Sites.FarGradient
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The gradient of `f_s` is bounded by `f_{s/e}`

Paper `paper/phi44eps.tex`, e.junc.gradient (lines 7333–7345). With `s = et` and `V_t = t^α E[f_t²]/(ℓ^{2α}B)` one has `𝒲_s[K_s^{1/2}∂f_s] ≤ Λ^C (V_t + Λ^{-k}) ℓ^{2α} B` (`gradient_bound`). The near sites are bounded by
e.junc.near with `F = f_t(h_t)`, where the fourth moment has the factor `e^{-Λ}` (`fourth_le`). At the far sites the two terms of the gradient are bounded separately.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

variable {c₁ C₁ C₂ E Rmax R ℓ κ B : ℝ} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

/-- The function `f_s` of the cell. -/
noncomputable abbrev cellFun (M : ObsModel) (R ℓ κ : ℝ) (h b : M.Fld) (s : ℝ) : M.Fld → ℝ := fmn M (M.fast (.ofReal R) h κ b) (ℓ ^ M.α) R h b s

theorem measurable_fast (M : ObsModel) (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : Measurable (M.fast R h κ b) := (TwoScale.measurable_centred R h b).sub (TwoScale.measurable_slow R h κ b)

theorem measurable_smoothGrad (M : ObsModel) (s : ℝ) (f : M.Fld → ℝ) : Measurable fun k => M.smooth s *ᵥ spinGradient f k := by
  have h1 (x : TorusSite M.N) : Measurable fun k => spinGradient f k x := measurable_fderiv_apply_const ℝ f (Pi.single x 1)
  refine Measurable.of_eval fun x => ?_
  exact Finset.measurable_fun_sum _ fun y _ => (h1 y).const_mul _

theorem Cell.isBase (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) : M.IsBase (.ofReal R) h :=
  MeanDeriv.isBase_ofReal I.adm (by linarith [H.length_ge, H.length_le I, I.two_le]) h

theorem Cell.memLp_fast (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) : MemLp (M.fast (.ofReal R) h κ b) 4 (M.etaLaw (.ofReal R) h) :=
  LongLengths.memLp_fast I.adm (H.isBase I) H.rate_pos b

/-- `t^α ‖f_t‖_4² ≤ Λ⁶ R^{2α} B` (line 7340). -/
private theorem fourth_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) {t : ℝ} (ht : ℓ ≤ t) (htR : t < R) :
    .ofReal (t ^ M.α) * (∫⁻ q, .ofReal (cellFun M R ℓ κ h b t q ^ 4) ∂M.obsLaw t (.ofReal R) h) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (J.Λ ^ 6 * (R ^ (2 * M.α) * B)) := by
  have hM := I.adm
  have hℓ := H.length_pos I
  have ht0 := hℓ.trans_le ht
  have hR0 := ht0.trans htR
  have hts : M.s₀ < t := by linarith [H.length_ge, I.two_le]
  have hΛ := I.Λ_pos
  have hb := H.isBase I
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hY2 : MemLp (M.fast (.ofReal R) h κ b) 2 (M.etaLaw (.ofReal R) h) := (H.memLp_fast I).mono_exponent (by norm_num)
  have h4 : ENNReal.ofReal 4 = 4 := by norm_num
  set S := sqNorm b with hS
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => sq_nonneg _
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  have hRα : 0 < R ^ M.α := Real.rpow_pos_of_pos hR0 _
  have htα : 0 < t ^ M.α := Real.rpow_pos_of_pos ht0 _
  have hd : 0 ≤ M.d t := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) ht0
  -- the norm of `f_t`
  set N : ℝ := 2 * (J.Λ * R ^ (M.α / 2) * √S) + ℓ ^ M.α * (J.Λ * √(M.d t * S)) with hN
  have hN0 : 0 ≤ N := by positivity
  have h1 : eLpNorm (cellFun M R ℓ κ h b t) 4 (M.obsLaw t (.ofReal R) h) ≤ .ofReal N := by
    have h2 := eLpNorm_fmn_le hM hts htR (measurable_fast M _ h κ b) hY2 (ℓ ^ M.α) b (m := 4) (by norm_num)
    have h3 := (slowPartMoments M hM (.ofReal R) h hb κ H.rate_pos b 4 (by norm_num) (by simp)).2.1
    have h5 := I.centred R h b (by linarith [H.length_ge, ht, htR]) H.R_le
    rw [h4] at h2 h5
    refine h2.trans ?_
    rw [hN, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, abs_of_pos hℓα]
    refine add_le_add (h3.trans (mul_le_mul_right h5 _)) (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right I.moment_four (Real.sqrt_nonneg _)) hℓα.le
  have hm : AEStronglyMeasurable (cellFun M R ℓ κ h b t) (M.obsLaw t (.ofReal R) h) := (contDiff_fmn hM hts (H.memLp_fast I) _ b htR).continuous.aestronglyMeasurable
  rw [fourthNormSites hm] at h1
  have h6 : (∫⁻ q, .ofReal (cellFun M R ℓ κ h b t q ^ 4) ∂M.obsLaw t (.ofReal R) h) ^ (1 / 2 : ℝ) ≤ .ofReal (N ^ 2) := by
    have h7 := pow_le_pow_left' h1 2
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.ofReal_pow hN0] at h7
    norm_num at h7 ⊢
    exact h7
  refine (mul_le_mul_right h6 _).trans ?_
  rw [← ENNReal.ofReal_mul htα.le]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the numbers
  have e1 : (R ^ (M.α / 2)) ^ 2 = R ^ M.α := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; push_cast; ring
  have e2 : R ^ (2 * M.α) = R ^ M.α * R ^ M.α := by rw [two_mul, Real.rpow_add hR0]
  have a1 : N ^ 2 ≤ 8 * J.Λ ^ 2 * R ^ M.α * S + 2 * (ℓ ^ M.α) ^ 2 * J.Λ ^ 2 * (M.d t * S) := by
    have h8 : N ^ 2 ≤ 2 * (2 * (J.Λ * R ^ (M.α / 2) * √S)) ^ 2 + 2 * (ℓ ^ M.α * (J.Λ * √(M.d t * S))) ^ 2 := by
      rw [hN]
      nlinarith [sq_nonneg (2 * (J.Λ * R ^ (M.α / 2) * √S) - ℓ ^ M.α * (J.Λ * √(M.d t * S)))]
    refine h8.trans_eq ?_
    simp only [mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt (mul_nonneg hd hS0), e1]
    ring
  have a2 : t ^ M.α * M.d t ≤ J.Λ := by
    refine (mul_le_mul_of_nonneg_left (I.d_le t ht0) htα.le).trans_eq ?_
    have h9 : t ^ M.α * t ^ (-M.α) = 1 := by rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
    linear_combination J.Λ * h9
  have hα0 : 0 ≤ M.α := by linarith [(alpha_bounds hM).1]
  have a3 : t ^ M.α ≤ R ^ M.α := Real.rpow_le_rpow ht0.le htR.le hα0
  have a4 : ℓ ^ M.α ≤ R ^ M.α := Real.rpow_le_rpow hℓ.le (ht.trans htR.le) hα0
  have a5 := H.sqNorm_le I
  have hB := H.B_nonneg
  have hΛ16 := I.Λ_ge
  calc t ^ M.α * N ^ 2 ≤ t ^ M.α * (8 * J.Λ ^ 2 * R ^ M.α * S + 2 * (ℓ ^ M.α) ^ 2 * J.Λ ^ 2 * (M.d t * S)) := mul_le_mul_of_nonneg_left a1 htα.le
    _ = 8 * J.Λ ^ 2 * (t ^ M.α * R ^ M.α) * S + 2 * (ℓ ^ M.α) ^ 2 * J.Λ ^ 2 * (t ^ M.α * M.d t) * S := by ring
    _ ≤ 8 * J.Λ ^ 2 * (R ^ M.α * R ^ M.α) * S + 2 * (R ^ M.α) ^ 2 * J.Λ ^ 2 * J.Λ * S := by gcongr
    _ = J.Λ ^ 2 * (8 + 2 * J.Λ) * (R ^ M.α * R ^ M.α) * S := by ring
    _ ≤ J.Λ ^ 2 * (J.Λ * J.Λ) * (R ^ M.α * R ^ M.α) * (J.Λ ^ 2 * B) := by
        gcongr
        nlinarith
    _ = J.Λ ^ 6 * (R ^ (2 * M.α) * B) := by rw [e2]; ring

/-- **e.junc.gradient** (line 7343). -/
theorem gradient_bound (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) {t : ℝ} (ht : ℓ ≤ t) (htR : Real.exp 1 * t ≤ R) {X : ℝ} (hX : 0 ≤ X)
    (hV : .ofReal (t ^ M.α) * ∫⁻ q, .ofReal (cellFun M R ℓ κ h b t q ^ 2) ∂M.obsLaw t (.ofReal R) h ≤ ENNReal.ofReal (X * (ℓ ^ (2 * M.α) * B))) :
    M.weightedSq R h x₀ (Real.exp 1 * t) (fun k => M.smooth (Real.exp 1 * t) *ᵥ spinGradient (cellFun M R ℓ κ h b (Real.exp 1 * t)) k) ≤
      .ofReal (J.Λ ^ 36 * (X + J.Λ ^ (-J.k)) * (ℓ ^ (2 * M.α) * B)) := by
  have hM := I.adm
  obtain ⟨he2, he3⟩ := exp_one_mem
  have hℓ := H.length_pos I
  have ht0 := hℓ.trans_le ht
  have hts : M.s₀ < t := by linarith [H.length_ge, I.two_le]
  set s := Real.exp 1 * t with hs
  have h2ts : 2 * t ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  have hℓs : ℓ ≤ s := by linarith
  have htR' : t < R := by linarith
  have hR0 := hs0.trans_le htR
  have hss : M.s₀ < s := by linarith
  have hs4 : 4 * M.s₀ ≤ s := H.length_ge.trans hℓs
  have hΛ := I.Λ_pos
  have hΛ1 := I.one_le
  have hB := H.B_nonneg
  have hY := H.memLp_fast I
  have hp : 0 < J.Λ ^ (-J.k) := Real.rpow_pos_of_pos hΛ _
  set f : M.Fld → M.Fld := fun k => M.smooth s *ᵥ spinGradient (cellFun M R ℓ κ h b s) k with hf
  have hfm : Measurable f := measurable_smoothGrad M s _
  obtain ⟨hL1, hL2⟩ := H.cutRadius_mem I hℓs htR
  set L := cutRadius C₁ J.Λ R s with hL
  have hL0 : 0 ≤ L := (mul_nonneg ((div_pos (by norm_num) I.c_pos).le.trans I.C_ge) hΛ.le).trans hL1
  set P : ℝ := ℓ ^ (2 * M.α) * B with hPdef
  have hP0 : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hℓ.le _) hB
  -- the near sites
  have hnear := I.near R s t h x₀ hs4 htR H.R_le hts.le (by linarith) H.size_le (cellFun M R ℓ κ h b t) f (contDiff_fmn hM hts hY _ b htR').continuous.measurable hfm fun k => by
    refine (sqNorm_grad_le hM hts h2ts htR hY _ b k).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact I.quad t hts (htR.trans H.R_le)
  have hsα : s ^ M.α ≤ J.Λ * t ^ M.α := by
    rw [hs, Real.mul_rpow (by linarith) ht0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    calc Real.exp 1 ^ M.α ≤ Real.exp 1 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(alpha_bounds hM).2])
      _ = Real.exp 1 ^ 2 := Real.rpow_two _
      _ ≤ J.Λ := by nlinarith [I.Λ_ge]
  have htα : 0 ≤ t ^ M.α := Real.rpow_nonneg ht0.le _
  have hcoef : J.Λ * L ^ 9 * s ^ M.α ≤ J.Λ ^ 29 * t ^ M.α := by
    calc J.Λ * L ^ 9 * s ^ M.α ≤ J.Λ * (J.Λ ^ 3) ^ 9 * (J.Λ * t ^ M.α) := by gcongr
      _ = J.Λ ^ 29 * t ^ M.α := by ring
  have hnear' : M.weightedSqOn {x | torusNorm (x - x₀) ≤ L * R} R h x₀ s f ≤ .ofReal (J.Λ ^ 35 * (X + J.Λ ^ (-J.k)) * P) := by
    refine hnear.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc, mul_add, mul_left_comm (ENNReal.ofReal (t ^ M.α)), mul_left_comm (ENNReal.ofReal (t ^ M.α))]
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right hV _) (mul_le_mul_right (fourth_le I H ht htR') _)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by have := Real.rpow_nonneg hR0.le (2 * M.α); positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-J.Λ) * (J.Λ ^ 6 * (R ^ (2 * M.α) * B)) ≤ J.Λ ^ 6 * (J.Λ ^ (-J.k) * P) := by
      calc _ = J.Λ ^ 6 * (Real.exp (-J.Λ) * R ^ (2 * M.α) * B) := by ring
        _ ≤ J.Λ ^ 6 * (J.Λ ^ (-J.k) * ℓ ^ (2 * M.α) * B) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (H.exp_mul_rpow_le I) hB) (by positivity)
        _ = _ := by rw [hPdef]; ring
    have h2 : J.Λ ^ 2 ≤ J.Λ ^ 6 := pow_le_pow_right₀ hΛ1 (by norm_num)
    calc _ ≤ J.Λ ^ 29 * (J.Λ ^ 6 * (X * P) + J.Λ ^ 6 * (J.Λ ^ (-J.k) * P)) := by gcongr
      _ = _ := by ring
  -- the far sites
  have hgrad (k : M.Fld) : f k = M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) k - M.smooth s *ᵥ (ℓ ^ M.α • (b - M.covAt (.ofReal s) k *ᵥ (M.window s (.ofReal R) *ᵥ b))) := by
    rw [hf]
    simp only
    rw [(spinGradient_fmn hM hss htR hY _ b k).2, Matrix.mulVec_sub]
  have hfar1 := I.far R s κ h b x₀ hs4 htR H.R_le H.size_le H.rate_pos H.rate_le H.b_nonneg
  have hfar2 := far_second_le I H hℓs htR
  rw [← hL] at hfar1 hfar2
  have hfar1' : M.weightedSqOn {x | L * R < torusNorm (x - x₀)} R h x₀ s (fun k => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) k) ≤ .ofReal (J.Λ ^ 14 * J.Λ ^ (-J.k) * P) := by
    refine hfar1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : s / R ≤ 1 := (div_le_one hR0).2 htR
    have h2 : Real.exp (-2 * J.Λ) ≤ Real.exp (-J.Λ) := Real.exp_le_exp.2 (by linarith)
    have h3 : 0 ≤ starNormSq (c₁ / 8) R x₀ b := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have h4 : 0 ≤ R ^ (2 * M.α) := Real.rpow_nonneg hR0.le _
    calc _ ≤ Real.exp (-J.Λ) * 1 * R ^ (2 * M.α) * (J.Λ ^ 2 * B) := by
          gcongr
          exact H.star_le
      _ = J.Λ ^ 2 * (Real.exp (-J.Λ) * R ^ (2 * M.α)) * B := by ring
      _ ≤ J.Λ ^ 14 * (J.Λ ^ (-J.k) * ℓ ^ (2 * M.α)) * B := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hΛ1 (by norm_num)) (H.exp_mul_rpow_le I) ?_ (by positivity)) hB
          exact mul_nonneg (Real.exp_pos _).le h4
      _ = _ := by rw [hPdef]; ring
  have hfar : M.weightedSqOn {x | L * R < torusNorm (x - x₀)} R h x₀ s f ≤ .ofReal (4 * (J.Λ ^ 14 * J.Λ ^ (-J.k) * P)) := by
    have e : f = (fun k => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) k) - fun k => M.smooth s *ᵥ (ℓ ^ M.α • (b - M.covAt (.ofReal s) k *ᵥ (M.window s (.ofReal R) *ᵥ b))) := funext hgrad
    rw [e]
    refine (weightedSqOn_sub_le hR0.le hs0.le h x₀ _ _ (measurable_smoothGrad M s _)).trans ((add_le_add (mul_le_mul_right hfar1' _) (mul_le_mul_right hfar2 _)).trans_eq ?_)
    rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  refine (weightedSq_le_near_far hR0.le hs0.le h x₀ (L * R) hfm).trans ((add_le_add hnear' hfar).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : J.Λ ^ 14 ≤ J.Λ ^ 35 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have h2 : 0 ≤ J.Λ ^ 35 * X * P := by positivity
  have h3 : 0 ≤ J.Λ ^ 35 * (X + J.Λ ^ (-J.k)) * P := by positivity
  calc _ ≤ J.Λ ^ 35 * (X + J.Λ ^ (-J.k)) * P + 4 * (J.Λ ^ 35 * J.Λ ^ (-J.k) * P) := by gcongr
    _ ≤ 5 * (J.Λ ^ 35 * (X + J.Λ ^ (-J.k)) * P) := by nlinarith
    _ ≤ J.Λ * (J.Λ ^ 35 * (X + J.Λ ^ (-J.k)) * P) := mul_le_mul_of_nonneg_right (by linarith [I.Λ_ge]) h3
    _ = _ := by ring

end Phi44Eps.Proofs.LongLengths
