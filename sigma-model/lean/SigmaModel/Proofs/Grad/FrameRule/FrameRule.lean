module

public import SigmaModel.Statements.Grad.Lift

/-!
# GradFrameRule (P2:L3079–3084, L3184)

The frame velocity of L3082 is a combination of skew generators, so the frame rule is a
valid moving gauge at every rate `a'` with `2 a' ≤ a`. One constant, `9 B`, serves all rates.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad

namespace SigmaModel.GradFrameRule

variable {n : ℕ}

private theorem skew_generator (e v : Amb n) : Bg.SpinSkew (Bg.spinGenerator e v) := by
  intro x y
  simp only [Bg.spinGenerator, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x e, real_inner_comm x v]
  ring

private theorem skew_add {A B : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A) (hB : Bg.SpinSkew B) :
    Bg.SpinSkew (A + B) := by
  intro x y
  simp only [add_apply, inner_add_left, inner_add_right, hA x y, hB x y]
  ring

private theorem skew_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → Amb n →L[ℝ] Amb n)
    (hA : ∀ i ∈ s, Bg.SpinSkew (A i)) : Bg.SpinSkew (∑ i ∈ s, c i • A i) := by
  intro x y
  simp only [sum_apply, smul_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hA i hi x y]
  ring

private theorem inner_skew_self {A : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A) (u : Amb n) :
    inner ℝ u (A u) = 0 := by
  have h := hA u u
  rw [real_inner_comm] at h
  linarith

private theorem norm_generator_le (e v : Amb n) : ‖Bg.spinGenerator e v‖ ≤ 2 * ‖e‖ * ‖v‖ := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, innerSL_apply_norm]
  ring

private theorem generator_apply_base {T s : Amb n} (hT : ‖T‖ = 1) (hs : inner ℝ T s = 0) :
    Bg.spinGenerator T s T = s := by
  simp [Bg.spinGenerator, hT, real_inner_comm T s, hs]

private theorem inner_spinProj {T : Amb n} (hT : ‖T‖ = 1) (v : Amb n) :
    inner ℝ T (Bg.spinProj T v) = 0 := by
  simp [Bg.spinProj, inner_sub_right, real_inner_smul_right, hT]

private theorem norm_spinProj_le {T : Amb n} (hT : ‖T‖ = 1) (v : Amb n) :
    ‖Bg.spinProj T v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Bg.spinProj, norm_sub_sq_real, norm_smul, hT, mul_one, real_inner_smul_right,
    Real.norm_eq_abs, sq_abs, real_inner_comm]
  nlinarith [sq_nonneg (inner ℝ T v)]

/-- The derivative of the normalization map at a nonzero vector. -/
private theorem hasDerivAt_hat {f : ℝ → Amb n} {f' p : Amb n} (hf : HasDerivAt f f' 0)
    (hp : f 0 = p) (hp0 : p ≠ 0) :
    HasDerivAt (fun t => ‖f t‖⁻¹ • f t)
      (‖p‖⁻¹ • Bg.spinProj (‖p‖⁻¹ • p) f') 0 := by
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
  have hsq : HasDerivAt (fun t => Real.sqrt (‖f t‖ ^ 2)) (inner ℝ p f' / ‖p‖) 0 := by
    refine (hf.norm_sq.sqrt (by rw [hp]; positivity)).congr_deriv ?_
    rw [hp, Real.sqrt_sq (norm_nonneg _)]
    ring
  have hnorm : HasDerivAt (fun t => ‖f t‖) (inner ℝ p f' / ‖p‖) 0 := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq
  have h := (hnorm.inv (by rwa [hp])).smul hf
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, hp, Bg.spinProj, real_inner_smul_left, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

variable {g : Grid} {d : ℕ}

/-- The velocity of the prediction along a tangent velocity of the coarse field. -/
private theorem deriv_pred (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (w : g.Y → Amb (d+1)) (hw : Tangent V w) (x : g.X)
    (hp : g.predict D.φ D.incoming.K V x ≠ 0) :
    deriv (fun t => normalizedExtension (fun V' => D.pred V' x)
      ((gradVariation D V E w).field V t)) 0 = dotT D V w x := by
  set v := gradVariation D V E w with hv
  have hV (Y : g.Y) : ‖(V Y : Amb (d+1))‖ = 1 := by
    simp
  have hne (t : ℝ) (Y : g.Y) : v.field V t Y ≠ 0 := by
    intro h
    have h1 : inner ℝ (V Y : Amb (d+1)) (v.field V t Y) = 1 := by
      change inner ℝ (V Y : Amb (d+1)) ((V Y : Amb (d+1)) + t • w Y) = 1
      rw [inner_add_right, real_inner_smul_right, hw Y, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, hV, one_pow]
    rw [h, inner_zero_right] at h1
    exact zero_ne_one h1
  have hspin (Y : g.Y) : HasDerivAt (fun t => ‖v.field V t Y‖⁻¹ • v.field V t Y) (w Y) 0 := by
    have hf : HasDerivAt (fun t => v.field V t Y) (w Y) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (w Y)).const_add (V Y : Amb (d+1))
      rw [one_smul] at this
      exact this
    have h0 : v.field V 0 Y = (V Y : Amb (d+1)) := by
      change (V Y : Amb (d+1)) + (0 : ℝ) • w Y = _
      rw [zero_smul, add_zero]
    have h1 : (V Y : Amb (d+1)) ≠ 0 := by
      rw [← norm_ne_zero_iff, hV]
      exact one_ne_zero
    refine (hasDerivAt_hat hf h0 h1).congr_deriv ?_
    rw [hV, inv_one, one_smul, one_smul, Bg.spinProj, hw Y, zero_smul, sub_zero]
  set q := fun t => ∑ Y, g.P D.φ D.incoming.K x Y • (‖v.field V t Y‖⁻¹ • v.field V t Y)
    with hq
  have hqd : HasDerivAt q (∑ Y, g.P D.φ D.incoming.K x Y • w Y) 0 :=
    HasDerivAt.fun_sum fun Y _ => (hspin Y).fun_const_smul _
  have hq0 : q 0 = g.predict D.φ D.incoming.K V x := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    have h0 : v.field V 0 Y = (V Y : Amb (d+1)) := by
      change (V Y : Amb (d+1)) + (0 : ℝ) • w Y = _
      rw [zero_smul, add_zero]
    rw [h0, hV, inv_one, one_smul]
  have he : (fun t => normalizedExtension (fun V' => D.pred V' x) (v.field V t)) =
      fun t => ‖q t‖⁻¹ • q t := by
    funext t
    rw [normalizedExtension, dite_eq_left (hne t)]
    rfl
  rw [he]
  exact (hasDerivAt_hat hqd hq0 hp).deriv

end SigmaModel.GradFrameRule

namespace SigmaModel

open GradFrameRule in
/-- The frame rule of L3079–3084 is a valid variation at every reduced rate. -/
theorem GradFrameRule.proof : GradFrameRule.Stmt := by
  intro a B _ hB
  refine ⟨9 * B, by positivity, ?_⟩
  intro a' ha' haa g d D _ hP V hV E hE w hw
  have hp (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 := by
    intro h
    have := hV x
    rw [h, norm_zero] at this
    norm_num at this
  have hT (x : g.X) : ‖D.pred V x‖ = 1 := (hE x).1
  have hM (x : g.X) : Bg.SpinSkew (meanGenerator D V w x) :=
    skew_sum _ _ _ fun Y _ => skew_generator _ _
  have hA (x : g.X) : Bg.SpinSkew (frameVelocity D V w x) :=
    skew_add (hM x) (skew_generator _ _)
  have hdot (x : g.X) : inner ℝ (D.pred V x) (dotT D V w x) = 0 := by
    rw [dotT, real_inner_smul_right, inner_spinProj (hT x), mul_zero]
  have hbase (x : g.X) : frameVelocity D V w x (D.pred V x) = dotT D V w x := by
    have hs : inner ℝ (D.pred V x)
        (dotT D V w x - meanGenerator D V w x (D.pred V x)) = 0 := by
      rw [inner_sub_right, hdot, inner_skew_self (hM x), sub_zero]
    rw [frameVelocity, add_apply, generator_apply_base (hT x) hs, add_sub_cancel]
  -- the two sizes
  have hsize (x : g.X) : (∑ Y, |g.P D.φ D.incoming.K x Y| * ‖w Y‖) ≤
      B * D.H (2*a') w x := by
    rw [ConditionalData.H, Finset.mul_sum]
    refine Finset.sum_le_sum fun Y _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine le_trans ?_ ((hP x Y 0).trans ?_)
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg haa) (Nat.cast_nonneg _)
  have hHmono (x : g.X) : D.H (2*a') w x ≤ D.H a' w x := by
    refine Finset.sum_le_sum fun Y _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith)) (Nat.cast_nonneg _)
  have hH0 (x : g.X) : 0 ≤ D.H (2*a') w x :=
    Finset.sum_nonneg fun Y _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hMn (x : g.X) : ‖meanGenerator D V w x‖ ≤ 2 * (B * D.H (2*a') w x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsize x) zero_le_two)
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun Y _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((norm_generator_le _ _).trans_eq ?_) (abs_nonneg _)
    rw [show ‖(V Y : Amb (d+1))‖ = 1 by simp, mul_one]
  have hDn (x : g.X) : ‖dotT D V w x‖ ≤ 4/3 * (B * D.H (2*a') w x) := by
    rw [dotT, norm_smul, norm_inv, norm_norm]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num)
    · exact (inv_anti₀ (by norm_num) (hV x)).trans (by norm_num)
    · refine (norm_spinProj_le (hT x) _).trans (le_trans ?_ (hsize x))
      refine norm_sum_le_of_le _ fun Y _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
  have hAn (x : g.X) : ‖frameVelocity D V w x‖ ≤ 9 * B * D.H (2*a') w x := by
    have h1 : ‖dotT D V w x - meanGenerator D V w x (D.pred V x)‖ ≤
        ‖dotT D V w x‖ + ‖meanGenerator D V w x‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      simpa [hT x] using (meanGenerator D V w x).le_opNorm (D.pred V x)
    have h2 := norm_generator_le (D.pred V x)
      (dotT D V w x - meanGenerator D V w x (D.pred V x))
    rw [hT x, mul_one] at h2
    refine (norm_add_le _ _).trans ?_
    have := mul_nonneg hB.le (hH0 x)
    linarith [hMn x, hDn x]
  have hframe (x : g.X) (u : Amb d) :
      (gradVariation D V E w).frameDot x u = frameVelocity D V w x (E x u) := by
    obtain ⟨e, he⟩ := (hE x).2.1
    have hsum : ∑ j : Fin d, u j • E x (EuclideanSpace.single j 1) = E x u := by
      simp only [he]
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rw [← hsum, map_sum]
    simp only [gradVariation, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_smul, EuclideanSpace.inner_single_left, map_one, one_mul]
  refine ⟨⟨hw, fun x => ?_, fun x u u' => ?_, fun x u => ?_⟩, fun x => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) (hH0 x)) fun u => ?_
    obtain ⟨e, he⟩ := (hE x).2.1
    rw [hframe]
    refine ((frameVelocity D V w x).le_opNorm _).trans ?_
    rw [he, e.norm_map]
    exact mul_le_mul_of_nonneg_right (hAn x) (norm_nonneg _)
  · rw [hframe, hframe, hA x]
    ring
  · rw [deriv_pred D V E w hw x (hp x), hframe, ← hbase x, hA x]
    ring
  · refine ⟨hA x, hbase x, (hMn x).trans ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hHmono x) hB.le
    have h2 := mul_nonneg hB.le ((hH0 x).trans (hHmono x))
    linarith

end SigmaModel
