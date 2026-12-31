module

public import SigmaModel.Defs.Obs.Energy

/-!
# Mark gains for EnergyLowerAt

Split the fine term into two rows and bound the positive contributions of fine, block and output
marks (L1267–L1275). Keep the losses in the disabled fine squares separate (L1277–L1281).
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.EnergyLowerAt

variable {E F B N : Type} [Fintype E] [Fintype F] [Fintype B] [Fintype N] {n : ℕ}
  (D : EnergyData E F B N n)

private noncomputable def fineFirst (e : E) : ℝ :=
  surrogate D.c₀ D.d D.u ‖D.grad e‖ - ⟪D.zw (Sum.inl (0, e)), D.X (0, e)⟫ +
    ‖D.zw (Sum.inl (0, e))‖ ^ 2 / 2

private noncomputable def fineSecond (e : E) : ℝ :=
  D.mask e * (‖D.X (1, e)‖ ^ 2 / 2) - ⟪D.zw (Sum.inl (1, e)), D.X (1, e)⟫ +
    ‖D.zw (Sum.inl (1, e))‖ ^ 2 / 2

omit [Fintype B] [Fintype N] in
private theorem fine_split (e : E) : D.F e = fineFirst D e + fineSecond D e := by
  unfold EnergyData.F fineFirst fineSecond
  simp only [Fin.sum_univ_two]
  ring

omit [Fintype B] [Fintype N] in
private theorem fineFirst_short (e : E) (hc : 0 ≤ D.c₀) (hr : ‖D.grad e‖ ≤ D.u) :
    fineFirst D e = ‖D.X (0, e) - D.zw (Sum.inl (0, e))‖ ^ 2 / 2 := by
  unfold fineFirst
  rw [norm_sub_sq_real, real_inner_comm (D.X (0, e)), surrogate, ite_eq_left hr]
  have hx : ‖D.X (0, e)‖ ^ 2 = D.c₀ * ‖D.grad e‖ ^ 2 := by
    simp [EnergyData.X, norm_smul, Real.norm_eq_abs, Real.sq_sqrt hc, mul_pow]
  rw [hx]
  ring

omit [Fintype B] [Fintype N] in
private theorem fineFirst_long (e : E) (hu : 0 ≤ D.u)
    {a : ℝ} (ha : a * √D.c₀ ≤ D.d / 4)
    (hz : ‖D.zw (Sum.inl (0, e))‖ ≤ a * D.u) (hr : D.u < ‖D.grad e‖) :
    3 * D.d / 4 * (D.u * ‖D.grad e‖) ≤ fineFirst D e := by
  have hx : ‖D.X (0, e)‖ = √D.c₀ * ‖D.grad e‖ := by
    simp [EnergyData.X, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hi := (le_abs_self _).trans
    (abs_real_inner_le_norm (D.zw (Sum.inl (0, e))) (D.X (0, e)))
  rw [hx] at hi
  have hz' := mul_le_mul_of_nonneg_right hz
    (mul_nonneg (Real.sqrt_nonneg D.c₀) (norm_nonneg (D.grad e)))
  have ha' := mul_le_mul_of_nonneg_right ha (mul_nonneg hu (norm_nonneg (D.grad e)))
  unfold fineFirst
  rw [surrogate, ite_eq_right hr.not_ge]
  nlinarith only [hi, hz', ha', sq_nonneg ‖D.zw (Sum.inl (0, e))‖]

omit [Fintype B] [Fintype N] in
private theorem fineSecond_ge (e : E) (hm : D.mask e = 0 ∨ D.mask e = 1) :
    -(if D.mask e = 0 then ‖D.zw (Sum.inl (1, e))‖ * ‖D.X (1, e)‖ else 0) ≤
      fineSecond D e := by
  classical
  rcases hm with h | h
  · simp only [fineSecond, h, ite_true, zero_mul, zero_sub]
    have hi := (le_abs_self _).trans
      (abs_real_inner_le_norm (D.zw (Sum.inl (1, e))) (D.X (1, e)))
    linarith [sq_nonneg ‖D.zw (Sum.inl (1, e))‖]
  · simp only [fineSecond, h, one_ne_zero, ite_false, neg_zero, one_mul]
    have hs := norm_sub_sq_real (D.zw (Sum.inl (1, e))) (D.X (1, e))
    linarith [sq_nonneg ‖D.zw (Sum.inl (1, e)) - D.X (1, e)‖]

omit [Fintype B] [Fintype N] in
/-- A fine mark pays for the short-chord gain and leaves a reserve on long chords. -/
theorem fine_ge (e : E) (hc : 0 ≤ D.c₀) (hd : 0 ≤ D.d) (hu : 0 ≤ D.u)
    {a t : ℝ} (ha : a ≤ √D.c₀ / 8) (had : a * √D.c₀ ≤ D.d / 4)
    (ht : t ≤ min (D.c₀ / 128) (D.d / 4)) (marked : Bool)
    (hrm : marked = true → D.u / 4 ≤ ‖D.grad e‖)
    (hz : ‖D.zw (Sum.inl (0, e))‖ ≤ a * D.u)
    (hm : D.mask e = 0 ∨ D.mask e = 1) :
    (if marked then t * D.u ^ 2 else 0) +
      (if D.u < ‖D.grad e‖ then D.d / 2 * (D.u * ‖D.grad e‖) else 0) -
      (if D.mask e = 0 then ‖D.zw (Sum.inl (1, e))‖ * ‖D.X (1, e)‖ else 0) ≤ D.F e := by
  classical
  rw [fine_split]
  have h₂ := fineSecond_ge D e hm
  have h₁ :
      (if marked then t * D.u ^ 2 else 0) +
        (if D.u < ‖D.grad e‖ then D.d / 2 * (D.u * ‖D.grad e‖) else 0) ≤ fineFirst D e := by
    by_cases hr : D.u < ‖D.grad e‖
    · simp only [ite_eq_left hr]
      refine le_trans ?_ (fineFirst_long D e hu had hz hr)
      cases marked
      · simp
        nlinarith only [mul_nonneg hd (mul_nonneg hu (norm_nonneg (D.grad e)))]
      · simp
        have hm' := mul_le_mul_of_nonneg_right (min_le_right _ _ |>.trans' ht)
          (sq_nonneg D.u)
        have hur := mul_le_mul_of_nonneg_left hr.le (mul_nonneg hd hu)
        nlinarith only [hm', hur]
    · rw [ite_eq_right hr, add_zero, fineFirst_short D e hc (le_of_not_gt hr)]
      cases marked
      · simp only [Bool.false_eq_true, ite_false]
        positivity
      · simp only [ite_true]
        have hx : ‖D.X (0, e)‖ = √D.c₀ * ‖D.grad e‖ := by
          simp [EnergyData.X, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hb : √D.c₀ * D.u / 8 ≤ ‖D.X (0, e) - D.zw (Sum.inl (0, e))‖ := by
          have h := norm_sub_norm_le (D.X (0, e)) (D.zw (Sum.inl (0, e)))
          rw [hx] at h
          have hza := hz.trans (mul_le_mul_of_nonneg_right ha hu)
          have hm' := mul_le_mul_of_nonneg_left (hrm rfl) (Real.sqrt_nonneg D.c₀)
          linarith
        have hb' := pow_le_pow_left₀ (by positivity) hb 2
        rw [div_pow, mul_pow, Real.sq_sqrt hc] at hb'
        have ht' := mul_le_mul_of_nonneg_right (ht.trans (min_le_left _ _)) (sq_nonneg D.u)
        linarith only [ht', hb']
  linarith

omit [Fintype E] [Fintype B] [Fintype N] in
/-- A marked block whose observation exceeds its shift by at least `u` pays half a square. -/
theorem block_ge (Y : B) (hu : 0 ≤ D.u) {t w : ℝ} (ht : t ≤ 1 / 2) (marked : Bool)
    (hobs : marked = true → (w + 1) * D.u ≤ ‖D.obs Y‖)
    (hz : ‖D.zw (.inr Y)‖ ≤ w * D.u) :
    (if marked then t * D.u ^ 2 else 0) ≤ D.B Y := by
  unfold EnergyData.B
  cases marked
  · simp only [Bool.false_eq_true, ite_false]
    positivity
  · simp only [ite_true]
    have h := norm_sub_norm_le (D.obs Y) (D.zw (.inr Y))
    have h' : D.u ≤ ‖D.obs Y - D.zw (.inr Y)‖ := by
      nlinarith only [h, hobs rfl, hz]
    have hs := pow_le_pow_left₀ hu h' 2
    have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg D.u)
    linarith

omit [Fintype E] [Fintype F] [Fintype B] [Fintype N] in
/-- The clipped output gain controls the mark count using `u ≤ u'`. -/
theorem output_ge (f : F) (hu : 0 ≤ D.u) (hu' : D.u ≤ D.u') {t : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ D.d) (hc : t ≤ D.c₀ / 2 - D.d) (marked : Bool)
    (hlong : marked = true → D.Long f) :
    (if marked then t * D.u ^ 2 else 0) ≤ D.C f := by
  classical
  by_cases hr : D.Long f
  · have hh : 0 ≤ D.c₀ - D.d := by
      -- The hypotheses used here also hold when the output bond is unmarked.
      have := hr.2
      by_contra! h
      linarith [hc]
    have hsq : D.u ^ 2 ≤ D.u' ^ 2 := pow_le_pow_left₀ hu hu' 2
    have hp := mul_le_mul_of_nonneg_left hr.2.le (mul_nonneg hh (hu.trans hu'))
    have htc := mul_le_mul_of_nonneg_right hc (sq_nonneg D.u')
    have ht' := mul_le_mul_of_nonneg_left hsq ht
    unfold EnergyData.C
    rw [ite_eq_left hr]
    cases marked <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · nlinarith only [hp, htc, mul_nonneg ht (sq_nonneg D.u')]
    · nlinarith only [hp, htc, ht']
  · unfold EnergyData.C
    rw [ite_eq_right hr]
    cases marked
    · simp
    · exact (hr (hlong rfl)).elim

end SigmaModel.EnergyLowerAt
