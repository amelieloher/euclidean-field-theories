module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Weight

/-! # The derivative of the pinned weight, and its `L¹` bound

For `CalCancelFirstDerivative` (P2:L4904–4912).  The derivative along the coarse line splits into
the derivative of the smooth exponent and the derivatives of the wall tests.  The latter are
positive densities, bounded by integration by parts on the sphere of one free spin. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Compact Stiff Cal
open scoped RealInnerProductSpace Topology

variable {g : Grid} {n : ℕ} {F : Frozen g n} {B : Finset g.Y} {V' w : g.Y → Amb n} {I : Set ℝ}

theorem wallFactor_beyond {t : Tests} {s : ℝ} (h : 2 * t.σ ^ 2 < s) : wallFactor t s = 0 := by
  unfold wallFactor
  rw [ite_eq_right (not_lt.2 h.le)]

theorem deriv_wallFactor_beyond {t : Tests} (ht : t.Valid) {s : ℝ} (h : 2 * t.σ ^ 2 < s) :
    deriv (wallFactor t) s = 0 := by
  by_contra hc
  exact absurd (of_deriv_wallFactor_ne_zero ht hc).2 (not_le.2 h)

/-- Near a point outside the chart the weight and its wall parts vanish. -/
theorem eventually_zero (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I)
    (hin : ¬ Inside F B V' w p) :
    ∀ᶠ p' in 𝓝 p, ww F B V' w p' = 0 ∧ ∀ x, qx F B V' w x p' = 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_wall hF L hp hin
  have hc : ContinuousAt (sigma F B V' w x) p := (contDiffAt_sigma hF L hp x).continuousAt
  filter_upwards [hc.eventually_const_lt hx] with p' hp'
  refine ⟨?_, fun x' => ?_⟩
  · unfold ww
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ x) (wallFactor_beyond hp'), zero_mul]
    · rfl
  · unfold qx
    split_ifs
    · by_cases h : x' = x
      · subst h
        rw [deriv_wallFactor_beyond hF.tests hp', neg_zero, mul_zero, zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ x⟩)
          (wallFactor_beyond hp'), mul_zero]
    · rfl

/-- The chart condition is open on the domain. -/
theorem eventually_inside (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I)
    (hin : Inside F B V' w p) : ∀ᶠ p' in 𝓝 p, Inside F B V' w p' := by
  have hc : ContinuousAt (fill F B V' w) p := (contDiffAt_fill hF L hp).continuousAt
  exact hc.eventually_mem ((isOpen_ambientChart_chart _).mem_nhds hin)

theorem hasFDerivAt_ww (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I) :
    HasFDerivAt (ww F B V' w)
      (ww F B V' w p • fderiv ℝ (delta F B V' w) p
        - ∑ x, qx F B V' w x p • fderiv ℝ (sigma F B V' w x) p) p := by
  classical
  by_cases hin : Inside F B V' w p
  swap
  · have h0 := (eventually_zero hF L hp hin).self_of_nhds
    have e : ww F B V' w p • fderiv ℝ (delta F B V' w) p
        - ∑ x, qx F B V' w x p • fderiv ℝ (sigma F B V' w x) p = 0 := by
      simp only [h0.1, h0.2, zero_smul, Finset.sum_const_zero, sub_zero]
    rw [e]
    refine (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq ?_
    exact (eventually_zero hF L hp hin).mono fun _ h => h.1
  have hσ : ∀ x, HasFDerivAt (sigma F B V' w x) (fderiv ℝ (sigma F B V' w x) p) p := fun x =>
    ((contDiffAt_sigma hF L hp x).differentiableAt one_ne_zero).hasFDerivAt
  have hw : ∀ x : Free g B,
      HasFDerivAt (fun p => wallFactor F.t (sigma F B V' w x p))
        (deriv (wallFactor F.t) (sigma F B V' w x p) • fderiv ℝ (sigma F B V' w x) p) p :=
    fun x => ((contDiff_wallFactor hF.tests).differentiable one_ne_zero
      _).hasDerivAt.comp_hasFDerivAt p (hσ x)
  have hδ : HasFDerivAt (delta F B V' w) (fderiv ℝ (delta F B V' w) p) p :=
    ((contDiffAt_delta hF L hp hin).differentiableAt one_ne_zero).hasFDerivAt
  have hm := (HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Free g B)))
    fun x _ => hw x).mul hδ.exp
  have e1 : ww F B V' w p = (∏ x : Free g B, wallFactor F.t (sigma F B V' w x p))
      * Real.exp (delta F B V' w p) := by
    unfold ww
    rw [ite_eq_left hin]
  have e2 : ∀ x, qx F B V' w x p = Real.exp (delta F B V' w p)
      * (-deriv (wallFactor F.t) (sigma F B V' w x p))
      * ∏ x' ∈ Finset.univ.erase x, wallFactor F.t (sigma F B V' w x' p) := by
    intro x
    unfold qx
    rw [ite_eq_left hin]
  have hev : ww F B V' w =ᶠ[𝓝 p] fun p => (∏ x : Free g B, wallFactor F.t (sigma F B V' w x p))
      * Real.exp (delta F B V' w p) := by
    filter_upwards [eventually_inside hF L hp hin] with p' hp'
    unfold ww
    rw [ite_eq_left hp']
  refine (hm.congr_of_eventuallyEq hev).congr_fderiv ?_
  rw [e1, Finset.smul_sum, mul_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [e2]
  refine ContinuousLinearMap.ext fun v => ?_
  set d := fderiv ℝ (sigma F B V' w x) p v with hd
  set P := ∏ j ∈ Finset.univ.erase x, wallFactor F.t (sigma F B V' w j p) with hP
  set E := Real.exp (delta F B V' w p)
  set D := deriv (wallFactor F.t) (sigma F B V' w x p)
  change E * (P * (D * d)) = -((E * -D * P) * d)
  ring

theorem contDiffOn_ww (hF : F.Smooth) (L : GoodLine F V' w I) :
    ContDiffOn ℝ 1 (ww F B V' w) (Dom B n I) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hin : Inside F B V' w p
  · have h : ContDiffAt ℝ 1 (fun p => (∏ x : Free g B, wallFactor F.t (sigma F B V' w x p))
        * Real.exp (delta F B V' w p)) p := by
      refine (contDiffAt_prod fun x _ => ?_).mul (contDiffAt_delta hF L hp hin).exp
      exact (contDiff_wallFactor hF.tests).contDiffAt.comp p (contDiffAt_sigma hF L hp x)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_inside hF L hp hin] with p' hp'
    classical
    unfold ww
    rw [ite_eq_left hp']
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((eventually_zero hF L hp hin).mono fun _ h => h.1)

theorem continuousOn_qx (hF : F.Smooth) (L : GoodLine F V' w I) (x : Free g B) :
    ContinuousOn (qx F B V' w x) (Dom B n I) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hin : Inside F B V' w p
  · have hσ : ∀ x, ContinuousAt (sigma F B V' w x) p := fun x =>
      (contDiffAt_sigma hF L hp x).continuousAt
    have h : ContinuousAt (fun p => Real.exp (delta F B V' w p)
        * (-deriv (wallFactor F.t) (sigma F B V' w x p))
        * ∏ x' ∈ Finset.univ.erase x, wallFactor F.t (sigma F B V' w x' p)) p := by
      refine ((contDiffAt_delta hF L hp hin).continuousAt.rexp.mul ?_).mul
        (tendsto_finsetProd _ fun x' _ => ?_)
      · exact (((contDiff_wallFactor hF.tests).continuous_deriv le_rfl).continuousAt.comp
          (hσ x)).neg
      · exact (contDiff_wallFactor hF.tests).continuous.continuousAt.comp (hσ x')
    refine h.congr ?_
    filter_upwards [eventually_inside hF L hp hin] with p' hp'
    classical
    unfold qx
    rw [ite_eq_left hp']
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    exact (eventually_zero hF L hp hin).mono fun _ h => (h.2 x).symm

/-- The derivative of the normalized spin along a tangent direction. -/
theorem hasDerivAt_hat_tangent {u X : Amb n} (hu : ‖u‖ = 1) (hX : ⟪u, X⟫ = 0) :
    HasDerivAt (fun τ : ℝ => hat (u + τ • X)) X 0 := by
  have hf : HasDerivAt (fun τ : ℝ => u + τ • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add u
  have h0 : u + (0 : ℝ) • X = u := by simp
  have h1 := hf.norm_sq
  rw [h0, hX, mul_zero] at h1
  have h2 : HasDerivAt (fun τ : ℝ => ‖u + τ • X‖) 0 0 := by
    have h := h1.sqrt (by simp [hu])
    rw [zero_div] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => (Real.sqrt_sq (norm_nonneg _)).symm)
  have h3 := h2.inv (by simp [hu])
  rw [neg_zero, zero_div] at h3
  have h4 := h3.smul hf
  simp only [Pi.inv_apply, hu, inv_one, one_smul, zero_smul, add_zero] at h4
  exact h4

private theorem hasDerivAt_along {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {p d : E}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun τ : ℝ => f (p + τ • d)) (fderiv ℝ f p d) 0 := by
  have hl : HasDerivAt (fun τ : ℝ => p + τ • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have h0 : p + (0 : ℝ) • d = p := by simp
  have h : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • d) := by
    rw [h0]
    exact hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hl

theorem sigma_apply (x : Free g B) (s : ℝ) (u : Free g B → Amb n) :
    sigma F B V' w x (s, u) = ‖hat (u x) - centre F V' w s x.1‖ ^ 2 / 2 := rfl

theorem mem_dom (h0 : (0 : ℝ) ∈ I) {u : Free g B → Amb n} (hu : ∀ x, ‖u x‖ = 1) :
    ((0 : ℝ), u) ∈ Dom B n I :=
  ⟨h0, fun x => by
    change u x ≠ 0
    rw [← norm_ne_zero_iff, hu x]
    exact one_ne_zero⟩

/-- The wall coordinate under a tangent variation of one free spin. -/
theorem fderiv_sigma_spin (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I)
    {u : Free g B → Amb n} (hu : ∀ x, ‖u x‖ = 1) (x x₀ : Free g B) {X : Amb n}
    (hX : ⟪u x₀, X⟫ = 0) :
    fderiv ℝ (sigma F B V' w x) (0, u) (0, Pi.single x₀ X)
      = if x = x₀ then -⟪centre F V' w 0 x₀.1, X⟫ else 0 := by
  have hp : ((0 : ℝ), u) ∈ Dom B n I := mem_dom h0 hu
  have h1 := hasDerivAt_along (d := ((0 : ℝ), Pi.single x₀ X))
    ((contDiffAt_sigma hF L hp x).differentiableAt one_ne_zero)
  have e : (fun τ : ℝ => sigma F B V' w x ((0, u) + τ • (0, Pi.single x₀ X)))
      = fun τ => ‖hat (u x + τ • (Pi.single x₀ X : Free g B → Amb n) x)
          - centre F V' w 0 x.1‖ ^ 2 / 2 := by
    funext τ
    have e1 : ((0 : ℝ), u) + τ • ((0 : ℝ), (Pi.single x₀ X : Free g B → Amb n))
        = (0, u + τ • (Pi.single x₀ X : Free g B → Amb n)) := by
      rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    rw [e1, sigma_apply, Pi.add_apply, Pi.smul_apply]
  rw [e] at h1
  refine h1.unique ?_
  by_cases h : x = x₀
  · subst h
    rw [ite_eq_left rfl, Pi.single_eq_same]
    have h2 := ((hasDerivAt_hat_tangent (hu x) hX).sub_const
      (centre F V' w 0 x.1)).norm_sq.div_const 2
    have h3 : u x + (0 : ℝ) • X = u x := by rw [zero_smul, add_zero]
    have h4 : 2 * ⟪hat (u x + (0 : ℝ) • X) - centre F V' w 0 x.1, X⟫ / 2
        = -⟪centre F V' w 0 x.1, X⟫ := by
      rw [h3, hat_of_unit (hu x), inner_sub_left, hX]
      ring
    rw [h4] at h2
    exact h2
  · rw [ite_eq_right h, Pi.single_eq_of_ne h]
    simp only [smul_zero, add_zero]
    exact hasDerivAt_const _ _

/-- The wall coordinate along the coarse line. -/
theorem abs_fderiv_sigma_line (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I)
    {u : Free g B → Amb n} (hu : ∀ x, ‖u x‖ = 1) (x : Free g B) :
    |fderiv ℝ (sigma F B V' w x) (0, u) (1, 0)|
      ≤ ‖deriv (fun s => centre F V' w s x.1) 0‖ := by
  have hp : ((0 : ℝ), u) ∈ Dom B n I := mem_dom h0 hu
  set h := deriv (fun s => centre F V' w s x.1) 0 with hh
  have hc : HasDerivAt (fun s => centre F V' w s x.1) h 0 :=
    ((contDiffAt_centre hF L h0 x.1).differentiableAt one_ne_zero).hasDerivAt
  have horth : ⟪centre F V' w 0 x.1, h⟫ = 0 := by
    have h1 := hc.norm_sq
    have h2 : HasDerivAt (fun s => ‖centre F V' w s x.1‖ ^ 2) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [L.isOpen.mem_nhds h0] with s hs
      rw [norm_centre L hs, one_pow]
    have h3 := h1.unique h2
    linarith
  have h1 := hasDerivAt_along (d := ((1 : ℝ), (0 : Free g B → Amb n)))
    ((contDiffAt_sigma hF L hp x).differentiableAt one_ne_zero)
  have h2 := (hc.const_sub (hat (u x))).norm_sq.div_const 2
  have h3 : 2 * ⟪hat (u x) - centre F V' w 0 x.1, -h⟫ / 2 = -⟪u x, h⟫ := by
    rw [hat_of_unit (hu x), inner_neg_right, inner_sub_left, horth]
    ring
  rw [h3] at h2
  have e : (fun τ : ℝ => sigma F B V' w x ((0, u) + τ • (1, 0)))
      = fun τ => ‖hat (u x) - centre F V' w τ x.1‖ ^ 2 / 2 := by
    funext τ
    have e1 : ((0 : ℝ), u) + τ • ((1 : ℝ), (0 : Free g B → Amb n)) = (τ, u) := by
      rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one, zero_add]
    rw [e1, sigma_apply]
  rw [e] at h1
  have h4 : fderiv ℝ (sigma F B V' w x) (0, u) (1, 0) = -⟪u x, h⟫ := h1.unique h2
  rw [h4, abs_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hu x, one_mul]

end SigmaModel.CalCancelFirstDerivative
