module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The power `‖d‖ ^ (5/2)` of a curve (CompactRegularFlowTests)

P2:L1625. First and second derivative of the chord power along a curve, also through zero, their
sizes, and the Hölder bound of order one half for the second derivative.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.CompactRegularFlowTests

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first derivative of `‖d‖ ^ (5/2)`, as a function of `d` and `d'`. -/
@[expose] noncomputable def normPow1 (a a1 : E) : ℝ := 5 / 2 * (√‖a‖ * ⟪a, a1⟫_ℝ)

/-- The second derivative of `‖d‖ ^ (5/2)`, as a function of `d`, `d'` and `d''`. -/
@[expose] noncomputable def normPow2 (a a1 a2 : E) : ℝ :=
  5 / 2 * (√‖a‖ * (‖a1‖ ^ 2 + ⟪a, a2⟫_ℝ) + 1 / 2 * (⟪a, a1⟫_ℝ ^ 2 / (‖a‖ * √‖a‖)))

theorem rpow_five_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (5 / 2 : ℝ) = x ^ 2 * √x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add_of_nonneg hx (by norm_num)
    (by norm_num)]
  norm_num

theorem normPow_deriv {d : ℝ → E} {d1 : E} {t : ℝ} (h : HasDerivAt d d1 t) :
    HasDerivAt (fun t => ‖d t‖ ^ (5 / 2 : ℝ)) (normPow1 (d t) d1) t := by
  have hF := hasFDerivAt_norm_rpow (d t) (p := (5 / 2 : ℝ)) (by norm_num)
  refine (hF.comp_hasDerivAt t h).congr_deriv ?_
  rw [show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, normPow1]
  ring

/-- The derivative of `√‖d‖ • d`, also where `d` vanishes. -/
private theorem vector_deriv {d : ℝ → E} {d1 : E} {t : ℝ} (h : HasDerivAt d d1 t) :
    HasDerivAt (fun t => √‖d t‖ • d t)
      (√‖d t‖ • d1 + (1 / 2 * (⟪d t, d1⟫_ℝ / (‖d t‖ * √‖d t‖))) • d t) t := by
  by_cases h0 : d t = 0
  · have hV : HasFDerivAt (fun v : E => √‖v‖ • v) (0 : E →L[ℝ] E) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, norm_zero, Real.sqrt_zero, smul_zero, sub_zero,
        zero_apply]
      have h1 : (fun v : E => √‖v‖) =o[nhds 0] (fun _ => (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hc : Continuous (fun v : E => √‖v‖) := continuous_norm.sqrt
        simpa using hc.tendsto 0
      have h2 := h1.smul_isBigO (Asymptotics.isBigO_refl (fun v : E => v) (nhds 0))
      simp only [one_smul] at h2
      exact h2
    rw [← h0] at hV
    have := hV.comp_hasDerivAt t h
    refine this.congr_deriv ?_
    simp [h0]
  · have hn : 0 < ‖d t‖ := norm_pos_iff.mpr h0
    have hsq := (h.norm_sq.sqrt (by positivity)).sqrt (Real.sqrt_pos.mpr (by positivity)).ne'
    have he : (fun s => √(√(‖d s‖ ^ 2))) = fun s => √‖d s‖ :=
      funext fun s => by rw [Real.sqrt_sq (norm_nonneg _)]
    rw [he, Real.sqrt_sq (norm_nonneg _)] at hsq
    refine (hsq.smul h).congr_deriv ?_
    congr 2
    have hs : 0 < √‖d t‖ := Real.sqrt_pos.mpr hn
    field_simp

theorem normPow1_deriv {d d1 : ℝ → E} {a2 : E} {t : ℝ} (h : HasDerivAt d (d1 t) t)
    (h1 : HasDerivAt d1 a2 t) :
    HasDerivAt (fun t => normPow1 (d t) (d1 t)) (normPow2 (d t) (d1 t) a2) t := by
  have hv := ((vector_deriv h).inner ℝ h1).const_mul (5 / 2 : ℝ)
  have he : (fun t => normPow1 (d t) (d1 t)) =
      fun t => 5 / 2 * ⟪√‖d t‖ • d t, d1 t⟫_ℝ := by
    funext s
    rw [normPow1, real_inner_smul_left]
  rw [he]
  refine hv.congr_deriv ?_
  simp only [normPow2, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-! ### Sizes -/

theorem quot_nonneg (a w : E) : 0 ≤ ⟪a, w⟫_ℝ ^ 2 / (‖a‖ * √‖a‖) :=
  div_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

theorem quot_le (a w : E) : ⟪a, w⟫_ℝ ^ 2 / (‖a‖ * √‖a‖) ≤ √‖a‖ * ‖w‖ ^ 2 := by
  refine div_le_of_le_mul₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) ?_
  have h := abs_real_inner_le_norm a w
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  have hs : √‖a‖ * √‖a‖ = ‖a‖ := Real.mul_self_sqrt (norm_nonneg _)
  calc _ ≤ (‖a‖ * ‖w‖) ^ 2 := h2
    _ = (√‖a‖ * √‖a‖) * (‖a‖ * ‖w‖ ^ 2) := by rw [hs]; ring
    _ = √‖a‖ * ‖w‖ ^ 2 * (‖a‖ * √‖a‖) := by ring

theorem abs_normPow1_le (a a1 : E) : |normPow1 a a1| ≤ 5 / 2 * (√‖a‖ * (‖a‖ * ‖a1‖)) := by
  rw [normPow1, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  gcongr
  exact abs_real_inner_le_norm _ _

theorem abs_normPow2_le (a a1 a2 : E) :
    |normPow2 a a1 a2| ≤ 5 / 2 * (√‖a‖ * (3 / 2 * ‖a1‖ ^ 2 + ‖a‖ * ‖a2‖)) := by
  have hq := quot_le a a1
  have hq0 := quot_nonneg a a1
  have hi := abs_le.mp (abs_real_inner_le_norm a a2)
  have hs := Real.sqrt_nonneg ‖a‖
  have h1 := mul_le_mul_of_nonneg_left hi.2 hs
  have h2 := mul_le_mul_of_nonneg_left hi.1 hs
  have h3 : 0 ≤ √‖a‖ * ‖a1‖ ^ 2 := mul_nonneg hs (sq_nonneg _)
  rw [normPow2, abs_le]
  constructor <;> linarith

/-! ### The Hölder bound -/

omit [InnerProductSpace ℝ E] in
private theorem abs_sqrt_norm_sub (a b : E) : |√‖a‖ - √‖b‖| ≤ √‖a - b‖ := by
  have key (x y : E) : √‖x‖ - √‖y‖ ≤ √‖x - y‖ := by
    have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_norm_add_norm_sub' x y
    have h2 : √‖x‖ ≤ √‖y‖ + √‖x - y‖ := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (norm_nonneg y), Real.sq_sqrt (norm_nonneg (x - y)),
        mul_nonneg (Real.sqrt_nonneg ‖y‖) (Real.sqrt_nonneg ‖x - y‖)]
    linarith
  rw [abs_le]
  have := key b a
  rw [norm_sub_rev] at this
  exact ⟨by linarith, key a b⟩

/-- The singular term of the second derivative is Hölder in the point. -/
private theorem quot_holder_of_le {a b w : E} (h : ‖b‖ ≤ ‖a‖) :
    |⟪a, w⟫_ℝ ^ 2 / (‖a‖ * √‖a‖) - ⟪b, w⟫_ℝ ^ 2 / (‖b‖ * √‖b‖)| ≤
      5 * ‖w‖ ^ 2 * √‖a - b‖ := by
  by_cases hb : b = 0
  · subst b
    simp only [inner_zero_left, norm_zero, Real.sqrt_zero, mul_zero, div_zero, sub_zero]
    rw [abs_of_nonneg (quot_nonneg a w)]
    refine (quot_le a w).trans ?_
    nlinarith [mul_nonneg (Real.sqrt_nonneg ‖a‖) (sq_nonneg ‖w‖)]
  have hs : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hr : 0 < ‖a‖ := hs.trans_le h
  have form (x : E) (hx : 0 < ‖x‖) :
      ⟪x, w⟫_ℝ ^ 2 / (‖x‖ * √‖x‖) = √‖x‖ * ⟪‖x‖⁻¹ • x, w⟫_ℝ ^ 2 := by
    have h0 : 0 < √‖x‖ := Real.sqrt_pos.mpr hx
    have h1 : √‖x‖ * √‖x‖ = ‖x‖ := Real.mul_self_sqrt hx.le
    rw [real_inner_smul_left]
    field_simp
    rw [sq (√‖x‖), h1]
  rw [form a hr, form b hs]
  set u := ‖a‖⁻¹ • a with hu
  set v := ‖b‖⁻¹ • b with hv
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hr)
  have hv1 : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hb
  have hd : ‖u - v‖ * ‖a‖ ≤ 2 * ‖a - b‖ := by
    have he : ‖a‖ • (u - v) = (a - b) + (‖b‖ - ‖a‖) • v := by
      have h1 : ‖a‖ • u = a := by rw [hu, smul_inv_smul₀ hr.ne']
      have h2 : ‖b‖ • v = b := by rw [hv, smul_inv_smul₀ hs.ne']
      rw [smul_sub, sub_smul, h1, h2]
      abel
    have h3 := congrArg norm he
    rw [norm_smul, norm_norm] at h3
    rw [mul_comm, h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_sub_comm]
    linarith [abs_norm_sub_norm_le a b]
  have hd2 : ‖u - v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hkey : √‖a‖ * ‖u - v‖ ≤ 2 * √‖a - b‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    have h1 : ‖a‖ * ‖u - v‖ * ‖u - v‖ ≤ (2 * ‖a - b‖) * 2 :=
      mul_le_mul (by linarith [mul_comm ‖u - v‖ ‖a‖]) hd2 (norm_nonneg _) (by positivity)
    nlinarith
  have hcoord (x : E) (hx : ‖x‖ = 1) : |⟪x, w⟫_ℝ| ≤ ‖w‖ := by
    simpa [hx] using abs_real_inner_le_norm x w
  have hA : |⟪u, w⟫_ℝ ^ 2| ≤ ‖w‖ ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord u hu1) 2
  have hB : |⟪u, w⟫_ℝ ^ 2 - ⟪v, w⟫_ℝ ^ 2| ≤ ‖u - v‖ * ‖w‖ * (2 * ‖w‖) := by
    have h1 : |⟪u, w⟫_ℝ - ⟪v, w⟫_ℝ| ≤ ‖u - v‖ * ‖w‖ := by
      rw [← inner_sub_left]
      exact abs_real_inner_le_norm _ _
    have h2 : |⟪u, w⟫_ℝ + ⟪v, w⟫_ℝ| ≤ 2 * ‖w‖ :=
      (abs_add_le _ _).trans (by linarith [hcoord u hu1, hcoord v hv1])
    rw [sq_sub_sq, abs_mul, mul_comm]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have he : √‖a‖ * ⟪u, w⟫_ℝ ^ 2 - √‖b‖ * ⟪v, w⟫_ℝ ^ 2 =
      (√‖a‖ - √‖b‖) * ⟪u, w⟫_ℝ ^ 2 + √‖b‖ * (⟪u, w⟫_ℝ ^ 2 - ⟪v, w⟫_ℝ ^ 2) := by ring
  have t1 : |(√‖a‖ - √‖b‖) * ⟪u, w⟫_ℝ ^ 2| ≤ √‖a - b‖ * ‖w‖ ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_sqrt_norm_sub a b) hA (abs_nonneg _) (Real.sqrt_nonneg _)
  have t2 : |√‖b‖ * (⟪u, w⟫_ℝ ^ 2 - ⟪v, w⟫_ℝ ^ 2)| ≤ 4 * √‖a - b‖ * ‖w‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √‖b‖ * |⟪u, w⟫_ℝ ^ 2 - ⟪v, w⟫_ℝ ^ 2|
        ≤ √‖a‖ * (‖u - v‖ * ‖w‖ * (2 * ‖w‖)) :=
          mul_le_mul (Real.sqrt_le_sqrt h) hB (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (√‖a‖ * ‖u - v‖) * (2 * ‖w‖ ^ 2) := by ring
      _ ≤ (2 * √‖a - b‖) * (2 * ‖w‖ ^ 2) := by gcongr
      _ = _ := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

theorem quot_holder (a b w : E) :
    |⟪a, w⟫_ℝ ^ 2 / (‖a‖ * √‖a‖) - ⟪b, w⟫_ℝ ^ 2 / (‖b‖ * √‖b‖)| ≤
      5 * ‖w‖ ^ 2 * √‖a - b‖ := by
  rcases le_total ‖b‖ ‖a‖ with h | h
  · exact quot_holder_of_le h
  · rw [abs_sub_comm, norm_sub_rev]
    exact quot_holder_of_le h

/-- Hölder bound of order one half for the second derivative, homogeneous in the size `M`. -/
theorem normPow2_holder {a a1 a2 b b1 b2 : E} {M t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : ‖a‖ ≤ M) (ha1 : ‖a1‖ ≤ M) (ha2 : ‖a2‖ ≤ M) (hb : ‖b‖ ≤ M) (hb1 : ‖b1‖ ≤ M)
    (hab : ‖a - b‖ ≤ M * t) (hab1 : ‖a1 - b1‖ ≤ M * t) (hab2 : ‖a2 - b2‖ ≤ M * t) :
    |normPow2 a a1 a2 - normPow2 b b1 b2| ≤ 25 * (M ^ 2 * √M) * √t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have htt : t ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  set r := √M with hr
  set s := √t with hs
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hab' : √‖a - b‖ ≤ r * s := by
    rw [hr, hs, ← Real.sqrt_mul hM]
    exact Real.sqrt_le_sqrt hab
  have hroot : |√‖a‖ - √‖b‖| ≤ r * s := (abs_sqrt_norm_sub a b).trans hab'
  have hbr : √‖b‖ ≤ r := Real.sqrt_le_sqrt hb
  have har : √‖a‖ ≤ r := Real.sqrt_le_sqrt ha
  -- the three terms
  have split (x y x' y' : ℝ) : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  have prod_le {p q P Q : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q) : |p * q| ≤ P * Q := by
    rw [abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  have hsr : |√‖b‖| ≤ r := by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  have T1 : |√‖a‖ * ‖a1‖ ^ 2 - √‖b‖ * ‖b1‖ ^ 2| ≤ 3 * (M ^ 2 * r) * s := by
    have h1 : |‖a1‖ ^ 2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ha1 2
    have h2 : |‖a1‖ ^ 2 - ‖b1‖ ^ 2| ≤ (M * s) * (2 * M) := by
      rw [sq_sub_sq, abs_mul, mul_comm]
      refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans (hab1.trans ?_)) ?_
        (abs_nonneg _) (mul_nonneg hM hs0)
      · exact mul_le_mul_of_nonneg_left htt hM
      · rw [abs_of_nonneg (by positivity)]
        linarith
    rw [split]
    exact (abs_add_le _ _).trans ((add_le_add (prod_le hroot h1) (prod_le hsr h2)).trans_eq
      (by ring))
  have T3 : |√‖a‖ * ⟪a, a2⟫_ℝ - √‖b‖ * ⟪b, b2⟫_ℝ| ≤ 3 * (M ^ 2 * r) * s := by
    have h1 : |⟪a, a2⟫_ℝ| ≤ M ^ 2 := by
      rw [sq]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ha ha2 (norm_nonneg _) hM)
    have h2 : |⟪a, a2⟫_ℝ - ⟪b, b2⟫_ℝ| ≤ (M * s) * M + M * (M * s) := by
      have he : ⟪a, a2⟫_ℝ - ⟪b, b2⟫_ℝ = ⟪a - b, a2⟫_ℝ + ⟪b, a2 - b2⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]
        ring
      have hMs : M * t ≤ M * s := mul_le_mul_of_nonneg_left htt hM
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hab.trans hMs) ha2 (norm_nonneg _) (mul_nonneg hM hs0))
      · exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hb (hab2.trans hMs) (norm_nonneg _) hM)
    rw [split]
    exact (abs_add_le _ _).trans ((add_le_add (prod_le hroot h1) (prod_le hsr h2)).trans_eq
      (by ring))
  have T2 : |⟪a, a1⟫_ℝ ^ 2 / (‖a‖ * √‖a‖) - ⟪b, b1⟫_ℝ ^ 2 / (‖b‖ * √‖b‖)| ≤
      7 * (M ^ 2 * r) * s := by
    have h1 : |⟪a, a1⟫_ℝ ^ 2 / (‖a‖ * √‖a‖) - ⟪a, b1⟫_ℝ ^ 2 / (‖a‖ * √‖a‖)| ≤
        2 * (M ^ 2 * r) * s := by
      rw [← sub_div]
      have he : (⟪a, a1⟫_ℝ ^ 2 - ⟪a, b1⟫_ℝ ^ 2) / (‖a‖ * √‖a‖) =
          ⟪a, a1 - b1⟫_ℝ * ⟪a, a1 + b1⟫_ℝ / (‖a‖ * √‖a‖) := by
        rw [sq_sub_sq, inner_sub_right, inner_add_right, mul_comm]
      have h3 : |⟪a, a1 - b1⟫_ℝ * ⟪a, a1 + b1⟫_ℝ / (‖a‖ * √‖a‖)| ≤
          √‖a‖ * (‖a1 - b1‖ * ‖a1 + b1‖) := by
        have hden : 0 ≤ ‖a‖ * √‖a‖ := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
        rw [abs_div, abs_of_nonneg hden]
        refine div_le_of_le_mul₀ hden (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) ?_
        refine (prod_le (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans_eq ?_
        have hss : √‖a‖ * √‖a‖ = ‖a‖ := Real.mul_self_sqrt (norm_nonneg _)
        linear_combination -(‖a‖ * ‖a1 - b1‖ * ‖a1 + b1‖) * hss
      rw [he]
      refine h3.trans ?_
      have h4 : ‖a1 - b1‖ ≤ M * s := hab1.trans (mul_le_mul_of_nonneg_left htt hM)
      have h5 : ‖a1 + b1‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
      exact (mul_le_mul har (mul_le_mul h4 h5 (norm_nonneg _) (mul_nonneg hM hs0))
        (by positivity) hr0).trans_eq (by ring)
    have h2 : |⟪a, b1⟫_ℝ ^ 2 / (‖a‖ * √‖a‖) - ⟪b, b1⟫_ℝ ^ 2 / (‖b‖ * √‖b‖)| ≤
        5 * (M ^ 2 * r) * s := by
      refine (quot_holder a b b1).trans ?_
      have h3 : ‖b1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hab' (Real.sqrt_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h := abs_sub_le (⟪a, a1⟫_ℝ ^ 2 / (‖a‖ * √‖a‖)) (⟪a, b1⟫_ℝ ^ 2 / (‖a‖ * √‖a‖))
      (⟪b, b1⟫_ℝ ^ 2 / (‖b‖ * √‖b‖))
    linarith
  have hpos : 0 ≤ M ^ 2 * r * s := by positivity
  rw [abs_le] at T1 T2 T3 ⊢
  unfold normPow2
  constructor <;> linarith [T1.1, T1.2, T2.1, T2.2, T3.1, T3.2]

end SigmaModel.CompactRegularFlowTests
