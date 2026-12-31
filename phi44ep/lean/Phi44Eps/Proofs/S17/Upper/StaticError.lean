module

public import Phi44Eps.Proofs.S17.Upper.StaticCovariance
import Phi44Eps.Proofs.S17.Upper.NonlinearMean
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S15.GoodTori.Source

/-! # Smallness of the static covariance error

Paper lines 7461–7467. The covariance identity is used at the zero source.
The row estimate controls the first term, and Cauchy–Schwarz with the
nonlinear mean estimate controls the second term.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

private theorem source_row_zero {K : GoodTorusConstants} {Rs εs gbar Rmax : ℝ}
    (hM : ObsSetting K Rs εs gbar Rmax M) (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ Rmax)
    (q : M.Fld) (x : TorusSite M.N) :
    ∑ y, |M.cov (.ofReal s) x y - M.covAt (.ofReal s) q x y| ≤ K.Ck 0 * gbar * s ^ M.α * M.size s x q ^ 8 := by
  have hs0 := ha.s₀_pos.trans hs
  have h1 := hM.good.source_first s ⟨hM.Rstar_le.trans hs.le, hsR⟩ q x 0
  simp only [pow_zero, one_mul] at h1
  have hsize := (obsSizeShift M.N M.ε s q x x hs0).2
  have hamp : 0 ≤ 1 + torusSourceAmplitude M.N M.ε s x q := by
    have := GoodTori.torusSourceAmplitude_nonneg (ε := M.ε) hs0 x q
    linarith
  have e (q : M.Fld) : M.covAt (.ofReal s) q = fieldCov (torusCutLaw M.N M.ε M.g M.lam s q) := by
    rw [ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hs0]
  rw [ObsModel.cov, e, e]
  refine h1.trans ?_
  calc _ ≤ (K.Ck 0 * gbar) * s ^ M.α * (1 + torusSourceAmplitude M.N M.ε s x q) ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM.coupling_le s hs.le) (K.Ck_pos 0).le) (Real.rpow_nonneg hs0.le _)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hamp hsize 8) (mul_nonneg (mul_nonneg (K.Ck_pos 0).le hM.gbar_pos.le) (Real.rpow_nonneg hs0.le _))

/-- The static error on a fixed spin test, using its pointwise bound and
variance bound at the zero source. The two size moments are supplied by
Lemma 16.2(i), with exponents eight and eighteen. -/
theorem static_error_bound {K : GoodTorusConstants} {Rs εs gbar Rmax : ℝ}
    (hM : ObsSetting K Rs εs gbar Rmax M) (ha : M.IsAdmissible) {s R : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ R) (hR : R ≤ Rmax) (a : M.Fld) (x : TorusSite M.N)
    {H V A B : ℝ} (hH : 0 ≤ H) (_hV : 0 ≤ V) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (haH : ∀ y, |a y| ≤ H) (haV : Var[fun φ => a ⬝ᵥ φ; M.spinLaw (.ofReal R) 0] ≤ V)
    (h8 : Integrable (fun q => M.size s x q ^ 8) (M.obsLaw s (.ofReal R) 0))
    (h8b : ∫ q, M.size s x q ^ 8 ∂M.obsLaw s (.ofReal R) 0 ≤ A)
    (h18 : Integrable (fun q => M.size s x q ^ 18) (M.obsLaw s (.ofReal R) 0))
    (h18b : ∫ q, M.size s x q ^ 18 ∂M.obsLaw s (.ofReal R) 0 ≤ B) :
    let G := M.cov (.ofReal s)
    let GR := M.cov (.ofReal R)
    let D := M.window s (.ofReal R)
    |((G * (1 + D * GR) - GR) *ᵥ a) x| ≤
      (K.Ck 0 * gbar * s ^ M.α * H * A) +
      (K.Ck 1 * gbar * s ^ (-((3 - M.α) / 2))) * √(B * V) := by
  dsimp only
  let G := M.cov (.ofReal s)
  let GR := M.cov (.ofReal R)
  let D := M.window s (.ofReal R)
  let μ := M.obsLaw s (.ofReal R) 0
  let J : M.Fld → ℝ := fun q => (G *ᵥ a) x - (M.covAt (.ofReal s) q *ᵥ a) x
  let m : M.Fld → ℝ := fun q => M.mean (.ofReal s) q x - (G *ᵥ q) x
  let ma : M.Fld → ℝ := fun q => ∫ φ, a ⬝ᵥ φ ∂M.spinLaw (.ofReal s) q
  have hs0 := ha.s₀_pos.trans hs
  have hP : IsProbabilityMeasure μ := ObsLaws.isProbabilityMeasure_obsLaw ha.param.1 s (.ofReal R) 0
  obtain ⟨he, hi, hm, hma, hVarma⟩ := static_covariance_identity ha hs0 hsR a x
  have hJ (q : M.Fld) : |J q| ≤ (K.Ck 0 * gbar * s ^ M.α * H) * M.size s x q ^ 8 := by
    dsimp [J]
    rw [← Pi.sub_apply, ← Matrix.sub_mulVec, Matrix.mulVec, dotProduct]
    calc _ ≤ ∑ y, |(G - M.covAt (.ofReal s) q) x y * a y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, H * |G x y - M.covAt (.ofReal s) q x y| := sum_le_sum fun y _ => by
        rw [Matrix.sub_apply, abs_mul, mul_comm H]
        exact mul_le_mul_of_nonneg_left (haH y) (abs_nonneg _)
      _ = H * ∑ y, |G x y - M.covAt (.ofReal s) q x y| := (mul_sum _ _ _).symm
      _ ≤ H * (K.Ck 0 * gbar * s ^ M.α * M.size s x q ^ 8) := mul_le_mul_of_nonneg_left (source_row_zero hM ha hs (hsR.trans hR) q x) hH
      _ = _ := by ring
  have hC0 : 0 ≤ K.Ck 0 * gbar * s ^ M.α * H := mul_nonneg (mul_nonneg (mul_nonneg (K.Ck_pos 0).le hM.gbar_pos.le) (Real.rpow_nonneg hs0.le _)) hH
  have hJb : |∫ q, J q ∂μ| ≤ K.Ck 0 * gbar * s ^ M.α * H * A := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (h8.const_mul _) (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hJ q)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h8b hC0
  let C1 := K.Ck 1 * gbar * s ^ (-((3 - M.α) / 2))
  have hC1 : 0 ≤ C1 := mul_nonneg (mul_nonneg (K.Ck_pos 1).le hM.gbar_pos.le) (Real.rpow_nonneg hs0.le _)
  have hmp (q : M.Fld) : m q ^ 2 ≤ C1 ^ 2 * M.size s x q ^ 18 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (nonlinear_mean_setting hM ha hs (hsR.trans hR) q x) 2
    rw [sq_abs, mul_pow, ← pow_mul] at h
    norm_num only at h
    exact h
  have hmVar : Var[m; μ] ≤ C1 ^ 2 * B := by
    rw [variance_eq_sub hm]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    refine (integral_mono hm.integrable_sq (h18.const_mul _) hmp).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h18b (sq_nonneg _)
  have hc : |cov[m, ma; μ]| ≤ C1 * √(B * V) := by
    have hsq := (ObsVariance.sq_covariance_le hm hma).trans (mul_le_mul hmVar (hVarma.trans haV) (variance_nonneg _ _) (by positivity))
    refine (Real.abs_le_sqrt hsq).trans_eq ?_
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg C1), Real.sqrt_sq hC1]
  have eJ : ∫ q, J q ∂μ = (G *ᵥ a) x - ∫ q, (M.covAt (.ofReal s) q *ᵥ a) x ∂μ := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  change |((G * (1 + D * GR) - GR) *ᵥ a) x| ≤ _
  rw [he, ← eJ]
  exact (abs_sub _ _).trans (add_le_add hJb hc)

/-- The entry estimate at line 7467 with constants independent of both
lengths. The heat and variance bounds are those at lines 6019 and 6101. -/
theorem static_entry_bound {K : GoodTorusConstants} {Rs εs gbar Rmax : ℝ}
    (hM : ObsSetting K Rs εs gbar Rmax M) (ha : M.IsAdmissible) {s R : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ R) (hR : R ≤ Rmax) (x y : TorusSite M.N)
    {H V A B : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hheat : ∀ z, |M.smooth R z y| ≤ H * R ^ (-3 : ℝ))
    (hvar : Var[fun φ => (M.smooth R *ᵥ Pi.single y 1) ⬝ᵥ φ; M.spinLaw (.ofReal R) 0] ≤ V * R ^ (-(3 - M.α)))
    (h8 : Integrable (fun q => M.size s x q ^ 8) (M.obsLaw s (.ofReal R) 0))
    (h8b : ∫ q, M.size s x q ^ 8 ∂M.obsLaw s (.ofReal R) 0 ≤ A)
    (h18 : Integrable (fun q => M.size s x q ^ 18) (M.obsLaw s (.ofReal R) 0))
    (h18b : ∫ q, M.size s x q ^ 18 ∂M.obsLaw s (.ofReal R) 0 ≤ B) :
    let G := M.cov (.ofReal s)
    let GR := M.cov (.ofReal R)
    let D := M.window s (.ofReal R)
    |((G * (1 + D * GR) - GR) * M.smooth R) x y| ≤
      (K.Ck 0 * H * A + K.Ck 1 * √(B * V)) * gbar * (R / s) * R ^ (M.α - 3) := by
  dsimp only
  have hs0 := ha.s₀_pos.trans hs
  have hR0 := hs0.trans_le hsR
  let β := (3 - M.α) / 2
  have hα : 0 ≤ M.α := by unfold ObsModel.α alphaExp; linarith only [ha.ε_nonneg]
  have _hβ : 0 ≤ β := by dsimp [β]; unfold ObsModel.α alphaExp; linarith only [ha.ε_le]
  have hβ1 : β ≤ 1 := by dsimp [β]; unfold ObsModel.α alphaExp; linarith only [ha.ε_nonneg]
  let a := M.smooth R *ᵥ Pi.single y 1
  have haH (z : TorusSite M.N) : |a z| ≤ H * R ^ (-3 : ℝ) := by
    dsimp [a]
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    exact hheat z
  have h := static_error_bound hM ha hs hsR hR a x (mul_nonneg hH (Real.rpow_nonneg hR0.le _))
    (mul_nonneg hV (Real.rpow_nonneg hR0.le _)) hA hB haH hvar h8 h8b h18 h18b
  have h1 : s ^ M.α * R ^ (-3 : ℝ) ≤ (R / s) * R ^ (M.α - 3) := by
    calc _ ≤ R ^ M.α * R ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs0.le hsR hα) (Real.rpow_nonneg hR0.le _)
      _ = R ^ (M.α - 3) := by rw [← Real.rpow_add hR0]; congr 1
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hR0.le _) ((one_le_div hs0).2 hsR)
  have h2 : s ^ (-β) * √(B * (V * R ^ (-(3 - M.α)))) ≤ √(B * V) * ((R / s) * R ^ (M.α - 3)) := by
    rw [← mul_assoc B V, Real.sqrt_mul (mul_nonneg hB hV), Real.sqrt_eq_rpow (x := R ^ (-(3 - M.α))), ← Real.rpow_mul hR0.le]
    have he : -(3 - M.α) * (1 / 2 : ℝ) = -β := by dsimp [β]; ring
    rw [he]
    have hscale : s ^ (-β) * R ^ (-β) = (R / s) ^ β * R ^ (M.α - 3) := by
      rw [Real.div_rpow hR0.le hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le, mul_comm (R ^ β), mul_assoc, ← Real.rpow_add hR0]
      have e : β + (M.α - 3) = -β := by dsimp [β]; ring
      rw [e]
    calc _ = √(B * V) * (s ^ (-β) * R ^ (-β)) := by ring
      _ = √(B * V) * ((R / s) ^ β * R ^ (M.α - 3)) := by rw [hscale]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ((one_le_div hs0).2 hsR) hβ1) (Real.rpow_nonneg hR0.le _)) (Real.sqrt_nonneg _)
  have e : |((M.cov (.ofReal s) * (1 + M.window s (.ofReal R) * M.cov (.ofReal R)) - M.cov (.ofReal R)) *ᵥ a) x| =
      |((M.cov (.ofReal s) * (1 + M.window s (.ofReal R) * M.cov (.ofReal R)) - M.cov (.ofReal R)) * M.smooth R) x y| := by
    dsimp [a]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← e]
  refine h.trans ?_
  calc _ = (K.Ck 0 * gbar * H * A) * (s ^ M.α * R ^ (-3 : ℝ)) +
        (K.Ck 1 * gbar) * (s ^ (-β) * √(B * (V * R ^ (-(3 - M.α))))) := by dsimp [β]; ring
    _ ≤ (K.Ck 0 * gbar * H * A) * ((R / s) * R ^ (M.α - 3)) +
        (K.Ck 1 * gbar) * (√(B * V) * ((R / s) * R ^ (M.α - 3))) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (mul_nonneg (K.Ck_pos 0).le hM.gbar_pos.le) hH) hA))
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg (K.Ck_pos 1).le hM.gbar_pos.le))
    _ = _ := by ring

end Phi44Eps.Proofs.Upper
