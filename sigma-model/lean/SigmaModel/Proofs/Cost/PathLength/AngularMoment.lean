module

public import SigmaModel.Proofs.Cost.PathLength.Direction
public import SigmaModel.Proofs.Cost.PathLength.Moments

/-!
# Angular error moments (L5055–L5059)

The tensor estimate and the fourth power of the chord have the same summable
step scale, after the normalized stiffness ratio has been inserted.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostPathLength

theorem log_scale {b : ℝ} (hb : 1 ≤ b) :
    (1 + Real.log b) ^ 2 / b ≤ 49 * b ^ (-(2 / 3 : ℝ)) := by
  have hlog := Real.log_le_rpow_div (ε := 1 / 6) (by linarith : 0 ≤ b) (by norm_num)
  have hr : 1 ≤ b ^ (1 / 6 : ℝ) := Real.one_le_rpow hb (by norm_num)
  have hlog' : 1 + Real.log b ≤ 7 * b ^ (1 / 6 : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log b by
    linarith [Real.log_nonneg hb]) hlog' 2
  calc
    _ ≤ (7 * b ^ (1 / 6 : ℝ)) ^ 2 / b :=
      div_le_div_of_nonneg_right hsq (by linarith)
    _ = _ := by
      have he : (b ^ (1 / 6 : ℝ)) ^ (2 : ℕ) = b ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ b)]
        norm_num
      have he' := Real.rpow_sub (by linarith : 0 < b) (1 / 3 : ℝ) 1
      rw [Real.rpow_one] at he'
      rw [mul_pow, he, mul_div_assoc, ← he']
      norm_num

/-- The matrix-valued part of the directional error. -/
@[expose] noncomputable def directionTensor {n : ℕ} {ι : Type} [Fintype ι]
    (e : Sph n) (v : ι → Sph n) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec (e : Amb n) (e : Amb n)
  let M := (Fintype.card ι : ℝ)⁻¹ • ∑ x, Matrix.vecMulVec (v x : Amb n) (v x : Amb n)
  P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P

theorem direction_error_eq {n : ℕ} {ι : Type} [Fintype ι]
    (e : Sph n) (v : ι → Sph n) (α : ℝ) :
    directionError e v α = ‖directionTensor e v α‖ +
      (1 - α) ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ x, ‖(v x : Amb n) - (e : Amb n)‖ ^ 4 := rfl

/-- An average of finitely many random variables with a common moment bound
has that same moment bound. -/
theorem average_moment {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) (F : ι → Ω → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hF : ∀ i, eLpNorm (F i) p μ ≤ ENNReal.ofReal C) :
    eLpNorm ((Fintype.card ι : ℝ)⁻¹ • ∑ i, F i) p μ ≤ ENNReal.ofReal C := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hc.le)]
  calc
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) * ∑ i, eLpNorm (F i) p μ := by
      gcongr
      exact eLpNorm_sum_le hp
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) * ∑ _i : ι, ENNReal.ofReal C := by
      gcongr
      exact hF _
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
      congr 1
      field_simp

/-- The fourth power of the norm uses the moment of order four times as large. -/
theorem fourth_moment {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K) (F : Ω → E)
    (hF : AEStronglyMeasurable F μ)
    (h : eLpNorm F (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal K) :
    eLpNorm (fun ω => ‖F ω‖ ^ 4) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K ^ 4) := by
  have he := eLpNorm_norm_rpow (p := ENNReal.ofReal q) F hF (show (0 : ℝ) < 4 by norm_num)
  rw [← ENNReal.ofReal_mul hq.le, show q * 4 = 4 * q by ring] at he
  have he' : eLpNorm (fun ω => ‖F ω‖ ^ 4) (ENNReal.ofReal q) μ =
      eLpNorm F (ENNReal.ofReal (4 * q)) μ ^ 4 := by
    simpa only [Real.rpow_ofNat, ENNReal.rpow_ofNat] using he
  rw [he', ENNReal.ofReal_pow hK]
  gcongr

private theorem add_three_moments {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f g d : Ω → ℝ) (T U V : ℝ)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal T)
    (hg : eLpNorm g p μ ≤ ENNReal.ofReal U)
    (hd : eLpNorm d p μ ≤ ENNReal.ofReal V) :
    eLpNorm (f + g + d) p μ ≤ ENNReal.ofReal (T + U + V) := by
  have h₁ := eLpNorm_add_le (f := f + g) (g := d) (μ := μ) hp
  have h₂ := eLpNorm_add_le (f := f) (g := g) (μ := μ) hp
  refine h₁.trans ((add_le_add h₂ (le_rfl : eLpNorm d p μ ≤ eLpNorm d p μ)).trans ?_)
  rw [ENNReal.ofReal_add (add_nonneg hT hU) hV, ENNReal.ofReal_add hT hU]
  exact add_le_add (add_le_add hf hg) hd

/-- Bounding the angular error in a moment of order q. -/
theorem directionError_moment {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (e : Ω → Sph n)
    (v : ι → Ω → Sph n) (α q : ℝ) (hq : 1 ≤ q)
    (T K : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hmeas : AEStronglyMeasurable (fun ω => directionTensor (e ω) (fun y => v y ω) α) μ)
    (hchm : ∀ y, AEStronglyMeasurable (fun ω => (v y ω : Amb n) - (e ω : Amb n)) μ)
    (ht : eLpNorm (fun ω => directionTensor (e ω) (fun y => v y ω) α)
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal T)
    (hc : ∀ y, eLpNorm (fun ω => (v y ω : Amb n) - (e ω : Amb n))
      (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal K) :
    eLpNorm (fun ω => directionError (e ω) (fun y => v y ω) α) (ENNReal.ofReal q) μ
      ≤ ENNReal.ofReal (T + (1 - α) ^ 2 + K ^ 4) := by
  have hq' : 0 < q := by linarith
  have hp : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  let f : Ω → ℝ := fun ω => ‖directionTensor (e ω) (fun y => v y ω) α‖
  let g : Ω → ℝ := fun _ => (1 - α) ^ 2
  let r : ι → Ω → ℝ := fun y ω => ‖(v y ω : Amb n) - (e ω : Amb n)‖ ^ 4
  have hf : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal T := by
    unfold f
    rw [eLpNorm_norm _ hmeas]
    exact ht
  have hg : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((1 - α) ^ 2) := by
    unfold g
    rw [eLpNorm_const' _ (by simpa using hq') ENNReal.ofReal_ne_top,
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal (sq_nonneg _)]
  have hr (y : ι) : eLpNorm (r y) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K ^ 4) :=
    fourth_moment hq' hK _ (hchm y) (hc y)
  let d : Ω → ℝ := (Fintype.card ι : ℝ)⁻¹ • ∑ y, r y
  have hd : eLpNorm d (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K ^ 4) :=
    average_moment hp r _ (by positivity) hr
  have he : (fun ω => directionError (e ω) (fun y => v y ω) α) = f + g + d := by
    funext ω
    simp only [direction_error_eq, f, g, d, r, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact add_three_moments hp f g d T ((1 - α) ^ 2) (K ^ 4) hT (sq_nonneg _)
    (pow_nonneg hK _) hf hg hd

/-- Continuity of the tensor in a finite family of unit spins. -/
theorem directionTensor_continuous {Ω ι : Type} [TopologicalSpace Ω] [Fintype ι]
    {n : ℕ} (e : Ω → Sph n) (v : ι → Ω → Sph n) (α : ℝ)
    (he : Continuous e) (hv : ∀ y, Continuous (v y)) :
    Continuous (fun ω => directionTensor (e ω) (fun y => v y ω) α) := by
  apply continuous_matrix
  intro i j
  simp only [directionTensor, Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, Matrix.sum_apply]
  have he' (k : Fin n) : Continuous (fun ω => (e ω : Amb n) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp (continuous_subtype_val.comp he)
  have hv' (y : ι) (k : Fin n) : Continuous (fun ω => (v y ω : Amb n) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp (continuous_subtype_val.comp (hv y))
  fun_prop

theorem directionError_continuous {Ω ι : Type} [TopologicalSpace Ω] [Fintype ι]
    {n : ℕ} (e : Ω → Sph n) (v : ι → Ω → Sph n) (α : ℝ)
    (he : Continuous e) (hv : ∀ y, Continuous (v y)) :
    Continuous (fun ω => directionError (e ω) (fun y => v y ω) α) := by
  simp only [direction_error_eq]
  have ht := directionTensor_continuous e v α he hv
  have he' : Continuous (fun ω => (e ω : Amb n)) := continuous_subtype_val.comp he
  have hv' (y : ι) : Continuous (fun ω => (v y ω : Amb n)) :=
    continuous_subtype_val.comp (hv y)
  fun_prop

/-- The tensor, short-step ratio and fourth chord budgets give the same power
of stiffness. -/
theorem angular_scale {b h α γ T K : ℝ} (hb : 1 ≤ b) (hh : 0 ≤ h)
    (_hγ : 0 ≤ γ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hα : α ≤ 1) (hratio : 1 - α ≤ 4 * γ * b ^ (-(1 / 3 : ℝ)))
    (hdepth : h ≤ 2 * b ^ (2 / 3 : ℝ)) :
    T * (1 + Real.log b) ^ 2 / b + (1 - α) ^ 2 + (K * Real.sqrt (h / b)) ^ 4 ≤
      (49 * T + (4 * γ) ^ 2 + 4 * K ^ 4) * b ^ (-(2 / 3 : ℝ)) := by
  have hb' : 0 < b := by linarith
  have hlog := mul_le_mul_of_nonneg_left (log_scale hb) hT
  have hratio' := pow_le_pow_left₀ (sub_nonneg.mpr hα) hratio 2
  have he : (b ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ) = b ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb'.le]
    norm_num
  rw [mul_pow, he] at hratio'
  have hx : h / b ≤ 2 * b ^ (-(1 / 3 : ℝ)) := by
    have h := div_le_div_of_nonneg_right hdepth hb'.le
    have he' := Real.rpow_sub hb' (2 / 3 : ℝ) 1
    rw [Real.rpow_one] at he'
    rw [mul_div_assoc, ← he'] at h
    convert h using 1; norm_num
  have hxs := pow_le_pow_left₀ (div_nonneg hh hb'.le) hx 2
  rw [mul_pow, he] at hxs
  have hs : (K * Real.sqrt (h / b)) ^ 4 = K ^ 4 * (h / b) ^ 2 := by
    calc
      _ = K ^ 4 * ((Real.sqrt (h / b)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (div_nonneg hh hb'.le)]
  rw [hs, mul_div_assoc]
  nlinarith only [hlog, hratio', mul_le_mul_of_nonneg_left hxs (pow_nonneg hK 4)]

end SigmaModel.CostPathLength

