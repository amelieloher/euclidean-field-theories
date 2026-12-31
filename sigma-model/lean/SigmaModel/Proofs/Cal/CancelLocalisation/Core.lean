module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Estimate

/-! # The `L¹` bound for the derivative of the pinned weight

For `CalCancelFirstDerivative` (P2:L4904–4912): the integral of the absolute derivative of the
pinned weight along the coarse line is at most a polynomial constant times its mass, and so the
derivative of the normalized integral of a bounded test function is bounded. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Compact Stiff Cal
open scoped RealInnerProductSpace Topology

variable {g : Grid} {n : ℕ} {F : Frozen g n} {B : Finset g.Y} {V' w : g.Y → Amb n} {I : Set ℝ}

private theorem coe_norm {X : Type*} (q : Config X n) (x : X) : ‖(q x : Amb n)‖ = 1 :=
  norm_eq_of_mem_sphere (q x)

private theorem continuousOn_slice {E : Type*} [TopologicalSpace E]
    {f : ℝ × (Free g B → Amb n) → E} (h0 : (0 : ℝ) ∈ I) (hf : ContinuousOn f (Dom B n I)) :
    ContinuousOn (fun u : Free g B → Amb n => f (0, u)) {u | ∀ x, u x ≠ 0} :=
  hf.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn fun _ hu => ⟨h0, hu⟩

/-- The slice of the weight at the base point is `C¹`, with the derivative of the weight. -/
private theorem slice_ww (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I) :
    ContDiffOn ℝ 1 (fun u => ww F B V' w (0, u)) {u : Free g B → Amb n | ∀ x, u x ≠ 0} :=
  (contDiffOn_ww hF L).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hu => ⟨h0, hu⟩

private theorem fderiv_slice (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I)
    {u : Free g B → Amb n} (hu : ∀ x, ‖u x‖ = 1) (d : Free g B → Amb n) :
    fderiv ℝ (fun u => ww F B V' w (0, u)) u d
      = fderiv ℝ (ww F B V' w) (0, u) (0, d) := by
  have h := (hasFDerivAt_ww hF L (mem_dom (B := B) h0 hu)).comp u
    ((hasFDerivAt_const (0 : ℝ) u).prodMk (hasFDerivAt_id u))
  change fderiv ℝ (ww F B V' w ∘ Prod.mk (0 : ℝ)) u d = _
  rw [h.fderiv, (hasFDerivAt_ww hF L (mem_dom (B := B) h0 hu)).fderiv]
  rfl

private theorem fderiv_ww_apply (hF : F.Smooth) (L : GoodLine F V' w I) {p} (hp : p ∈ Dom B n I)
    (d : ℝ × (Free g B → Amb n)) :
    fderiv ℝ (ww F B V' w) p d
      = ww F B V' w p * fderiv ℝ (delta F B V' w) p d
        - ∑ x, qx F B V' w x p * fderiv ℝ (sigma F B V' w x) p d := by
  rw [(hasFDerivAt_ww hF L hp).fderiv]
  change ww F B V' w p * fderiv ℝ (delta F B V' w) p d
    - (∑ x, qx F B V' w x p • fderiv ℝ (sigma F B V' w x) p) d = _
  rw [sum_apply]
  rfl

/-- On the support of the wall part the spin is at a definite angle to its centre. -/
private theorem qx_angle (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I)
    {u : Free g B → Amb n} (hu : ∀ x, ‖u x‖ = 1) (x : Free g B) :
    F.t.σ ^ 2 / 2 * qx F B V' w x (0, u)
      ≤ qx F B V' w x (0, u) * (1 - ⟪centre F V' w 0 x.1, u x⟫ ^ 2) := by
  classical
  have hq := qx_nonneg F B V' w hF x (0, u)
  rcases eq_or_lt_of_le hq with h | h
  · rw [← h, mul_zero, zero_mul]
  have hd : deriv (wallFactor F.t) (sigma F B V' w x (0, u)) ≠ 0 := by
    intro hc
    refine h.ne' ?_
    unfold qx
    split_ifs
    · rw [hc, neg_zero, mul_zero, zero_mul]
    · rfl
  have hs := of_deriv_wallFactor_ne_zero hF.tests hd
  set e := centre F V' w 0 x.1 with he
  have he1 : ‖e‖ = 1 := norm_centre L h0 x.1
  have hσ : sigma F B V' w x (0, u) = 1 - ⟪e, u x⟫ := by
    rw [sigma_apply, hat_of_unit (hu x), ← he, norm_sub_sq_real, hu x, he1, real_inner_comm]
    ring
  rw [hσ] at hs
  have hσ2 : F.t.σ ^ 2 ≤ 1 / 4 := by
    nlinarith [hF.σ_le, hF.σ_pos]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hq
  have h1 : 1 - ⟪e, u x⟫ ^ 2 = (1 - ⟪e, u x⟫) * (2 - (1 - ⟪e, u x⟫)) := by ring
  rw [h1]
  have h2 : 1 ≤ 2 - (1 - ⟪e, u x⟫) := by linarith [hs.2]
  have h3 := mul_le_mul hs.1 h2 zero_le_one (le_trans (by positivity) hs.1)
  rwa [mul_one] at h3

/-- **The bound on one wall part**, by integration by parts on the sphere of its spin. -/
private theorem integral_qx_le (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I)
    (hn : 0 < n) {Kr : ℝ}
    (hKr : ∀ u : Config (Free g B) n, Inside F B V' w (0, fun x => (u x : Amb n)) →
      ∀ (x₀ : Free g B) (X : Amb n), ‖X‖ ≤ 1 → ⟪(u x₀ : Amb n), X⟫ = 0 →
        |fderiv ℝ (delta F B V' w) (0, fun x => (u x : Amb n)) (0, Pi.single x₀ X)| ≤ Kr)
    (x₀ : Free g B) :
    (∫ u : Config (Free g B) n, qx F B V' w x₀ (0, fun x => (u x : Amb n))
        ∂productUnif (Free g B) n)
      ≤ 2 / F.t.σ ^ 2 * ((n : ℝ) - 1 + Kr)
        * ∫ u : Config (Free g B) n, ww F B V' w (0, fun x => (u x : Amb n))
          ∂productUnif (Free g B) n := by
  set μ := productUnif (Free g B) n with hμ
  set e := centre F V' w 0 x₀.1 with he
  have he1 : ‖e‖ = 1 := norm_centre L h0 x₀.1
  set W : (Free g B → Amb n) → ℝ := fun u => ww F B V' w (0, u) with hW
  set Q : (Free g B → Amb n) → ℝ := fun u => qx F B V' w x₀ (0, u) with hQ
  have hWc : ContinuousOn W {u | ∀ x, u x ≠ 0} := (slice_ww hF L h0).continuousOn
  have hQc : ContinuousOn Q {u | ∀ x, u x ≠ 0} :=
    continuousOn_slice h0 (continuousOn_qx hF L x₀)
  have hWi : Integrable (fun u : Config (Free g B) n => W (fun x => (u x : Amb n))) μ :=
    integrable_sphere hn hWc
  have hQi : Integrable (fun u : Config (Free g B) n => Q (fun x => (u x : Amb n))) μ :=
    integrable_sphere hn hQc
  have hibp := sphere_ibp x₀ hn (slice_ww (B := B) hF L h0) he1
  have hpt : ∀ u : Config (Free g B) n,
      F.t.σ ^ 2 / 2 * Q (fun x => (u x : Amb n)) - Kr * W (fun x => (u x : Amb n))
        ≤ fderiv ℝ W (fun x => (u x : Amb n))
          (Pi.single x₀ (e - ⟪e, (u x₀ : Amb n)⟫ • (u x₀ : Amb n))) := by
    intro u
    set v : Free g B → Amb n := fun x => (u x : Amb n) with hv
    have hv1 : ∀ x, ‖v x‖ = 1 := coe_norm u
    set c := ⟪e, v x₀⟫ with hc
    set X := e - c • v x₀ with hX
    change F.t.σ ^ 2 / 2 * Q v - Kr * W v ≤ fderiv ℝ W v (Pi.single x₀ X)
    have hvv : ⟪v x₀, v x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv1, one_pow]
    have hXo : ⟪v x₀, X⟫ = 0 := by
      rw [hX, inner_sub_right, real_inner_smul_right, hvv, hc, real_inner_comm, mul_one,
        sub_self]
    have heX : ⟪e, X⟫ = 1 - c ^ 2 := by
      rw [hX, inner_sub_right, real_inner_smul_right, ← hc, real_inner_self_eq_norm_sq, he1]
      ring
    have hXn : ‖X‖ ≤ 1 := by
      have h : ‖X‖ ^ 2 = 1 - c ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rewrite 1 [hX]
        rw [inner_sub_left, real_inner_smul_left, hXo, heX, mul_zero, sub_zero]
      nlinarith [norm_nonneg X, sq_nonneg c]
    rw [show fderiv ℝ W v (Pi.single x₀ X) = _ from fderiv_slice hF L h0 hv1 _,
      fderiv_ww_apply hF L (mem_dom h0 hv1)]
    have hs : ∑ x, qx F B V' w x (0, v)
          * fderiv ℝ (sigma F B V' w x) (0, v) (0, Pi.single x₀ X)
        = -(Q v * (1 - c ^ 2)) := by
      rw [Finset.sum_eq_single x₀]
      · rw [fderiv_sigma_spin hF L h0 hv1 x₀ x₀ hXo, ite_eq_left rfl, ← he, heX, mul_neg]
      · intro x _ hx
        rw [fderiv_sigma_spin hF L h0 hv1 x x₀ hXo, ite_eq_right hx, mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    rw [hs, sub_neg_eq_add]
    have h1 : F.t.σ ^ 2 / 2 * Q v ≤ Q v * (1 - c ^ 2) := qx_angle hF L h0 hv1 x₀
    have h2 : -(Kr * W v) ≤ ww F B V' w (0, v)
        * fderiv ℝ (delta F B V' w) (0, v) (0, Pi.single x₀ X) := by
      by_cases hin : Inside F B V' w (0, v)
      · have h3 := (abs_le.1 (hKr u hin x₀ X hXn hXo)).1
        have h4 := mul_le_mul_of_nonneg_left h3 (ww_nonneg F B V' w (0, v))
        rw [mul_neg, mul_comm] at h4
        exact h4
      · have h3 : ww F B V' w (0, v) = 0 := by
          classical
          unfold ww
          rw [ite_eq_right hin]
        simp [W, h3]
    linarith
  have hdi : Integrable (fun u : Config (Free g B) n => fderiv ℝ W (fun x => (u x : Amb n))
      (Pi.single x₀ (e - ⟪e, (u x₀ : Amb n)⟫ • (u x₀ : Amb n)))) μ := by
    refine integrable_sphere (F := fun v => fderiv ℝ W v
      (Pi.single x₀ (e - ⟪e, v x₀⟫ • v x₀))) hn ?_
    refine ((slice_ww hF L h0).continuousOn_fderiv_of_isOpen isOpen_nonzero le_rfl).clm_apply
      (Continuous.continuousOn ?_)
    exact (continuous_single (A := fun _ : Free g B => Amb n) x₀).comp (by fun_prop)
  have h1 := integral_mono ((hQi.const_mul (F.t.σ ^ 2 / 2)).sub (hWi.const_mul Kr)) hdi hpt
  rw [integral_sub' (hQi.const_mul _) (hWi.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  have hci : Integrable (fun u : Config (Free g B) n =>
      ⟪e, (u x₀ : Amb n)⟫ * W (fun x => (u x : Amb n))) μ :=
    integrable_sphere (F := fun v => ⟪e, v x₀⟫ * W v) hn
      (((continuous_const.inner (continuous_apply x₀)).continuousOn).mul hWc)
  have h2 : (∫ u : Config (Free g B) n, ⟪e, (u x₀ : Amb n)⟫ * W (fun x => (u x : Amb n)) ∂μ)
      ≤ ∫ u : Config (Free g B) n, W (fun x => (u x : Amb n)) ∂μ := by
    refine integral_mono hci hWi fun u => ?_
    refine mul_le_of_le_one_left (ww_nonneg F B V' w _) ?_
    refine (real_inner_le_norm _ _).trans ?_
    rw [he1, coe_norm, one_mul]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 := h1.trans (hibp.le.trans (mul_le_mul_of_nonneg_left h2 hn1))
  have hσ := hF.σ_pos
  have h4 : F.t.σ ^ 2 / 2 * (∫ u : Config (Free g B) n, Q (fun x => (u x : Amb n)) ∂μ)
      ≤ ((n : ℝ) - 1 + Kr)
        * ∫ u : Config (Free g B) n, W (fun x => (u x : Amb n)) ∂μ := by
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 / F.t.σ ^ 2 by positivity)
  have h6 : 2 / F.t.σ ^ 2 * (F.t.σ ^ 2 / 2) = 1 := by
    field_simp
  rw [← mul_assoc, h6, one_mul, ← mul_assoc] at h5
  exact h5

/-- **The `L¹` bound** for the derivative along the coarse line. -/
theorem integral_abs_deriv_le (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I)
    (hn : 0 < n) {Ks Kr KS : ℝ} (hKS0 : 0 ≤ KS)
    (hKS : ∀ x : Free g B, ‖deriv (fun s => centre F V' w s x.1) 0‖ ≤ KS)
    (hKs : ∀ u : Config (Free g B) n, Inside F B V' w (0, fun x => (u x : Amb n)) →
      |fderiv ℝ (delta F B V' w) (0, fun x => (u x : Amb n)) (1, 0)| ≤ Ks)
    (hKr : ∀ u : Config (Free g B) n, Inside F B V' w (0, fun x => (u x : Amb n)) →
      ∀ (x₀ : Free g B) (X : Amb n), ‖X‖ ≤ 1 → ⟪(u x₀ : Amb n), X⟫ = 0 →
        |fderiv ℝ (delta F B V' w) (0, fun x => (u x : Amb n)) (0, Pi.single x₀ X)| ≤ Kr) :
    (∫ u : Config (Free g B) n, |fderiv ℝ (ww F B V' w) (0, fun x => (u x : Amb n)) (1, 0)|
        ∂productUnif (Free g B) n)
      ≤ (Ks + Fintype.card (Free g B) * (KS * (2 / F.t.σ ^ 2 * ((n : ℝ) - 1 + Kr))))
        * ∫ u : Config (Free g B) n, ww F B V' w (0, fun x => (u x : Amb n))
          ∂productUnif (Free g B) n := by
  set μ := productUnif (Free g B) n with hμ
  have hWi : Integrable (fun u : Config (Free g B) n =>
      ww F B V' w (0, fun x => (u x : Amb n))) μ :=
    integrable_sphere (F := fun v => ww F B V' w (0, v)) hn (slice_ww hF L h0).continuousOn
  have hQi : ∀ x, Integrable (fun u : Config (Free g B) n =>
      qx F B V' w x (0, fun x => (u x : Amb n))) μ := fun x =>
    integrable_sphere (F := fun v => qx F B V' w x (0, v)) hn
      (continuousOn_slice h0 (continuousOn_qx hF L x))
  have hDi : Integrable (fun u : Config (Free g B) n =>
      |fderiv ℝ (ww F B V' w) (0, fun x => (u x : Amb n)) (1, 0)|) μ := by
    refine (integrable_sphere (F := fun v => fderiv ℝ (ww F B V' w) (0, v) (1, 0)) hn ?_).abs
    exact continuousOn_slice (f := fun p => fderiv ℝ (ww F B V' w) p (1, 0)) h0
      (((contDiffOn_ww hF L).continuousOn_fderiv_of_isOpen (isOpen_dom L.isOpen)
        le_rfl).clm_apply continuousOn_const)
  have hpt : ∀ u : Config (Free g B) n,
      |fderiv ℝ (ww F B V' w) (0, fun x => (u x : Amb n)) (1, 0)|
        ≤ Ks * ww F B V' w (0, fun x => (u x : Amb n))
          + KS * ∑ x, qx F B V' w x (0, fun x => (u x : Amb n)) := by
    intro u
    set v : Free g B → Amb n := fun x => (u x : Amb n) with hv
    have hv1 : ∀ x, ‖v x‖ = 1 := coe_norm u
    rw [fderiv_ww_apply hF L (mem_dom h0 hv1)]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (ww_nonneg F B V' w _)]
      by_cases hin : Inside F B V' w (0, v)
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hKs u hin) (ww_nonneg F B V' w _)
      · have h3 : ww F B V' w (0, v) = 0 := by
          classical
          unfold ww
          rw [ite_eq_right hin]
        rw [h3, zero_mul, mul_zero]
    · rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_of_nonneg (qx_nonneg F B V' w hF x _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((abs_fderiv_sigma_line hF L h0 hv1 x).trans (hKS x)) (qx_nonneg F B V' w hF x _)
  have hsi : Integrable (fun u : Config (Free g B) n =>
      ∑ x, qx F B V' w x (0, fun x => (u x : Amb n))) μ :=
    integrable_finsetSum _ fun x _ => hQi x
  refine (integral_mono hDi ((hWi.const_mul Ks).add (hsi.const_mul KS)) hpt).trans ?_
  rw [integral_add' (hWi.const_mul Ks) (hsi.const_mul KS), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun x _ => hQi x]
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    integral_qx_le hF L h0 hn hKr x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hKS0
  refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
  ring

/-- **The derivative of the normalized integral** of a bounded function of the free spins. -/
theorem exists_hasDerivAt_quotient (hF : F.Smooth) (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I)
    (hn : 0 < n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : Config (Free g B) n → E} (hG : StronglyMeasurable G) {M K : ℝ} (hM : ∀ u, ‖G u‖ ≤ M)
    (hZ : 0 < ∫ u : Config (Free g B) n, ww F B V' w (0, fun x => (u x : Amb n))
      ∂productUnif (Free g B) n)
    (hK : (∫ u : Config (Free g B) n, |fderiv ℝ (ww F B V' w) (0, fun x => (u x : Amb n)) (1, 0)|
        ∂productUnif (Free g B) n)
      ≤ K * ∫ u : Config (Free g B) n, ww F B V' w (0, fun x => (u x : Amb n))
        ∂productUnif (Free g B) n) :
    ∃ D : E, HasDerivAt (fun s =>
        (∫ u : Config (Free g B) n, ww F B V' w (s, fun x => (u x : Amb n))
          ∂productUnif (Free g B) n)⁻¹
        • ∫ u : Config (Free g B) n, ww F B V' w (s, fun x => (u x : Amb n)) • G u
          ∂productUnif (Free g B) n) D 0 ∧ ‖D‖ ≤ 2 * M * K := by
  set μ := productUnif (Free g B) n with hμ
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    unfold productUnif
    infer_instance
  obtain ⟨u₀⟩ : Nonempty (Config (Free g B) n) := nonempty_of_isProbabilityMeasure μ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u₀)
  obtain ⟨r, hr, hrI⟩ : ∃ r > 0, Icc (-r) r ⊆ I := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 L.isOpen 0 h0
    refine ⟨ε / 2, half_pos hε, fun s hs => h ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.2 hs).trans_lt (half_lt_self hε)
  let c : ℝ → Config (Free g B) n → ℝ × (Free g B → Amb n) :=
    fun s u => (s, fun x => (u x : Amb n))
  have hc : Continuous (fun p : ℝ × Config (Free g B) n => c p.1 p.2) := by
    fun_prop
  have hcD : ∀ s ∈ Icc (-r) r, ∀ u, c s u ∈ Dom B n I :=
    fun s hs u => ⟨hrI hs, coe_nonzero u⟩
  let W : ℝ → Config (Free g B) n → ℝ := fun s u => ww F B V' w (c s u)
  let W' : ℝ → Config (Free g B) n → ℝ := fun s u => fderiv ℝ (ww F B V' w) (c s u) (1, 0)
  have hWc : ∀ s ∈ Icc (-r) r, Continuous (W s) := fun s hs =>
    (contDiffOn_ww hF L).continuousOn.comp_continuous
      (hc.comp (Continuous.prodMk_right s)) fun u => hcD s hs u
  have hW'c : ContinuousOn (fun p : ℝ × Config (Free g B) n => W' p.1 p.2)
      (Icc (-r) r ×ˢ univ) :=
    (((contDiffOn_ww hF L).continuousOn_fderiv_of_isOpen (isOpen_dom L.isOpen)
      le_rfl).clm_apply continuousOn_const).comp hc.continuousOn fun p hp => hcD p.1 hp.1 p.2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).prod
    (isCompact_univ (X := Config (Free g B) n)) |>.exists_bound_of_continuousOn hW'c
  have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hW'0 : Continuous (W' 0) := by
    have h := hW'c.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn
      (fun u (_ : u ∈ univ) => (⟨h0r, mem_univ u⟩ : ((0 : ℝ), u) ∈ Icc (-r) r ×ˢ univ))
    exact continuousOn_univ.1 h
  have hmem : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
  have hder : ∀ u, ∀ s ∈ Ioo (-r) r, HasDerivAt (fun s => W s u) (W' s u) s := by
    intro u s hs
    have h1 := hasFDerivAt_ww hF L (hcD s (Ioo_subset_Icc_self hs) u)
    have h2 := h1.fderiv
    rw [← h2] at h1
    have h3 : HasDerivAt (fun s => c s u) ((1 : ℝ), (0 : Free g B → Amb n)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
    exact h1.comp_hasDerivAt s h3
  have hWi : Integrable (W 0) μ :=
    (hWc 0 h0r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW'i : Integrable (W' 0) μ :=
    hW'0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := W) (F' := W')
    (x₀ := (0 : ℝ)) (s := Ioo (-r) r) (bound := fun _ => C) hmem
    (Filter.eventually_of_mem hmem fun s hs =>
      (hWc s (Ioo_subset_Icc_self hs)).aestronglyMeasurable_of_compactSpace)
    hWi hW'0.aestronglyMeasurable_of_compactSpace
    (Filter.Eventually.of_forall fun u s hs =>
      hC (s, u) ⟨Ioo_subset_Icc_self hs, mem_univ _⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun u s hs => hder u s hs)
  have hNm : ∀ f : Config (Free g B) n → ℝ, Continuous f →
      AEStronglyMeasurable (fun u => f u • G u) μ := fun f hf =>
    (hf.stronglyMeasurable.smul hG).aestronglyMeasurable
  have hNi : Integrable (fun u => W 0 u • G u) μ := by
    refine (hWi.norm.mul_const M).mono' (hNm _ (hWc 0 h0r)) (Filter.Eventually.of_forall
      fun u => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM u) (norm_nonneg _)
  have hNd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s u => W s u • G u) (F' := fun s u => W' s u • G u)
    (x₀ := (0 : ℝ)) (s := Ioo (-r) r) (bound := fun _ => C * M) hmem
    (Filter.eventually_of_mem hmem fun s hs => hNm _ (hWc s (Ioo_subset_Icc_self hs)))
    hNi (hNm _ hW'0)
    (Filter.Eventually.of_forall fun u s hs => by
      rw [norm_smul]
      have h := hC (s, u) ⟨Ioo_subset_Icc_self hs, mem_univ _⟩
      exact mul_le_mul h (hM u) (norm_nonneg _) ((norm_nonneg _).trans h))
    (integrable_const _)
    (Filter.Eventually.of_forall fun u s hs => (hder u s hs).smul_const (G u))
  set Z := ∫ u, W 0 u ∂μ with hZdef
  set Z' := ∫ u, W' 0 u ∂μ with hZ'def
  set N := ∫ u, W 0 u • G u ∂μ with hNdef
  set N' := ∫ u, W' 0 u • G u ∂μ with hN'def
  have hZpos : 0 < Z := hZ
  have hq := (hZd.2.inv hZpos.ne').smul hNd.2
  refine ⟨_, hq, ?_⟩
  have hA : (∫ u, |W' 0 u| ∂μ) ≤ K * Z := hK
  have h1 : ‖N'‖ ≤ (K * Z) * M := by
    refine (norm_integral_le_of_norm_le (hW'i.abs.mul_const M)
      (Filter.Eventually.of_forall fun u => ?_)).trans ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM u) (abs_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hA hM0
  have h2 : |Z'| ≤ K * Z := by
    refine le_trans ?_ hA
    exact abs_integral_le_integral_abs
  have h3 : ‖N‖ ≤ Z * M := by
    refine (norm_integral_le_of_norm_le (hWi.mul_const M)
      (Filter.Eventually.of_forall fun u => ?_)).trans (integral_mul_const _ _).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W 0 u from ww_nonneg F B V' w _)]
    exact mul_le_mul_of_nonneg_left (hM u) (ww_nonneg F B V' w _)
  change ‖Z⁻¹ • N' + (-Z' / Z ^ 2) • N‖ ≤ 2 * M * K
  have hK0 : 0 ≤ K * Z := (integral_nonneg fun u => abs_nonneg _).trans hA
  have h4 : ‖Z⁻¹ • N'‖ ≤ M * K := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hZpos.le]
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hZpos.le)).trans (le_of_eq ?_)
    field_simp
  have h5 : ‖(-Z' / Z ^ 2) • N‖ ≤ M * K := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg Z)]
    refine (mul_le_mul (div_le_div_of_nonneg_right h2 (sq_nonneg Z)) h3 (norm_nonneg _)
      (div_nonneg hK0 (sq_nonneg Z))).trans (le_of_eq ?_)
    field_simp
  refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
  ring

end SigmaModel.CalCancelFirstDerivative
