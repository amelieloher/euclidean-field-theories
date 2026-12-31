module

public import SigmaModel.Proofs.Mob.RadialReduction.Polynomial

/-! L5188–L5191. Polynomial substitution of the bounded reference mean. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- Perturb the radial monomial using only the norm bound for the reference
argument and the size of the difference. -/
theorem radial_monomial_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (u v : E) (hv : ‖v‖ ≤ R) :
    ‖‖u‖^m • u - ‖v‖^m • v‖ ≤
      (m+1:ℝ)*(R+1)^m*(‖u-v‖+‖u-v‖^(m+1)) := by
  let δ := ‖u-v‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hu : ‖u‖ ≤ R+δ := by linarith [norm_sub_norm_le u v]
  have hv' : ‖v‖ ≤ R+δ := by linarith
  have hb : 0 ≤ R+δ := by positivity
  have hpower : |‖u‖^m-‖v‖^m| ≤ δ*m*(R+δ)^(m-1) := by
    refine (abs_pow_sub_pow_le ‖u‖ ‖v‖ m).trans ?_
    rw [abs_of_nonneg (norm_nonneg u),abs_of_nonneg (norm_nonneg v)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity))
      (pow_le_pow_left₀ (by positivity) (max_le hu hv') _) (by positivity) (by positivity)
  have hs : ‖u‖^m • u - ‖v‖^m • v = ‖u‖^m • (u-v) + (‖u‖^m-‖v‖^m) • v := by
    rw [smul_sub,sub_smul]
    abel
  rw [hs]
  have hmono : ‖‖u‖^m • (u-v) + (‖u‖^m-‖v‖^m) • v‖ ≤
      (R+δ)^m*δ + (δ*m*(R+δ)^(m-1))*R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) hδ)
      (mul_le_mul hpower hv (norm_nonneg _) (by positivity))
  have hbound : (R+δ)^m*δ + (δ*m*(R+δ)^(m-1))*R ≤ (m+1:ℝ)*(R+δ)^m*δ := by
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left (show R ≤ R+δ by linarith)
        (show 0 ≤ δ*(m+1)*(R+δ)^m by positivity)
      nlinarith only [h]
  refine hmono.trans (hbound.trans ?_)
  by_cases h : δ ≤ 1
  · have hpow := pow_le_pow_left₀ hb (show R+δ ≤ R+1 by linarith) m
    calc
      _ ≤ (m+1:ℝ)*(R+1)^m*δ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hδ _)) (by positivity)
  · have hpow : (R+δ)^m ≤ ((R+1)*δ)^m := by
      apply pow_le_pow_left₀ hb
      nlinarith [mul_nonneg hR (show 0 ≤ δ-1 by linarith)]
    calc
      _ ≤ (m+1:ℝ)*((R+1)*δ)^m*δ := by gcongr
      _ = (m+1:ℝ)*(R+1)^m*δ^(m+1) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) (by positivity)

/-- At higher moments the substitution loses only a fixed constant. -/
theorem radial_monomial_lp {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    (p : ℝ≥0) (hp : 1 ≤ p) (m : ℕ) {R a : ℝ} (hR : 0 ≤ R)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (f v : Ω → E)
    (hf : StronglyMeasurable f) (hv : StronglyMeasurable v)
    (hV : ∀ q, ‖v q‖ ≤ R)
    (h₁ : SpinLpLe μ p (fun q => ‖f q-v q‖) a)
    (h₂ : SpinLpLe μ (p*(m+1)) (fun q => ‖f q-v q‖) a) :
    SpinLpLe μ p (fun q => ‖f q‖^m • f q-‖v q‖^m • v q)
      (2*((m+1:ℝ)*(R+1)^m)*a) := by
  let K := (m+1:ℝ)*(R+1)^m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hh := length_power ha (d := m+1) (by omega) (by simpa using h₂)
  have hh' : SpinLpLe μ p (fun q => ‖f q-v q‖^(m+1)) (a^(m+1)) := by
    simpa only [abs_of_nonneg (norm_nonneg _)] using hh
  have hsum : SpinLpLe μ p (fun q => ‖f q-v q‖ + ‖f q-v q‖^(m+1))
      (a+a^(m+1)) := by
    refine ⟨h₁.1.add hh'.1,?_⟩
    refine (eLpNorm_add_le (by exact_mod_cast hp : (1:ℝ≥0∞) ≤ p)).trans ?_
    rw [ENNReal.ofReal_add ha (pow_nonneg ha _)]
    exact add_le_add h₁.2 hh'.2
  have hs : SpinLpLe μ p (fun q => K*(‖f q-v q‖+‖f q-v q‖^(m+1)))
      (K*(a+a^(m+1))) := by
    refine ⟨hsum.1.const_mul _,?_⟩
    change eLpNorm (K • (fun q => ‖f q-v q‖+‖f q-v q‖^(m+1))) (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg hK,ENNReal.ofReal_mul hK]
    exact mul_le_mul_right hsum.2 _
  have hm : StronglyMeasurable (fun q => ‖f q‖^m • f q-‖v q‖^m • v q) :=
    ((hf.norm.pow m).smul hf).sub ((hv.norm.pow m).smul hv)
  refine ⟨hm,(SpinGrouped.lp_mono hm hs (fun q => radial_monomial_difference m hR
    (f q) (v q) (hV q))).2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have ha' : a^(m+1) ≤ a := by
    simpa using pow_le_pow_of_le_one ha ha₁ (show 1 ≤ m+1 by omega)
  change K*(a+a^(m+1)) ≤ 2*K*a
  nlinarith only [mul_le_mul_of_nonneg_left ha' hK]

end SigmaModel.MobRadialReduction
