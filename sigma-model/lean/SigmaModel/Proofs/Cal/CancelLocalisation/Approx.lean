module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Weight
public import SigmaModel.Proofs.Cal.CancelRemainder.Path
public import SigmaModel.Proofs.Stiff.ChainConditional
public import SigmaModel.Defs.Cal.Averages

/-! # Strictly good approximants of good fields

For `CalCancelFirstDerivative`: the recursion gives the smoothed test only on fields whose chords
in the patch are at most `3 ε`, so its derivative is first computed where they are smaller, and
then passed to the limit.  The approximants contract the patch towards its central spin. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Compact Stiff Cal
open scoped RealInnerProductSpace Topology

variable {n R : ℕ}

private theorem siteDist_le_of_mem [NeZero R] {x z : Site R R} {m : ℕ}
    (h : z ∈ Compact.ball x m) : siteDist z x ≤ 2 * m :=
  Bg.PathGeometry.dist_comm x z ▸ ChainConditional.siteDist_le_of_mem_ball (x := x) h

/-- A bound for the derivative along tangent fields on the strictly good fields holds on all
good fields. -/
theorem norm_fderiv_le_of_strict [NeZero R] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Site R R → Amb n) → E} {U : Set (Site R R → Amb n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x : Site R R} {m : ℕ} {ε a : ℝ} (hε : 0 < ε)
    (hm : 6 * m * ε ≤ 1) (hgU : ∀ V : Config (Site R R) n,
      (∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → chord V e ≤ 3 * ε) →
      (fun z => (V z : Amb n)) ∈ U) (ρ : Site R R → ℝ)
    (h : ∀ V : Config (Site R R) n,
      (∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → chord V e < 3 * ε) →
      ∀ w : Site R R → Amb n, (∀ z, ⟪(V z : Amb n), w z⟫ = 0 ∧ ‖w z‖ ≤ ρ z) →
      ‖fderiv ℝ f (fun z => (V z : Amb n)) w‖ ≤ a)
    (V : Config (Site R R) n)
    (hV : ∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → chord V e ≤ 3 * ε)
    (w : Site R R → Amb n) (hw : ∀ z, ⟪(V z : Amb n), w z⟫ = 0 ∧ ‖w z‖ ≤ ρ z) :
    ‖fderiv ℝ f (fun z => (V z : Amb n)) w‖ ≤ a := by
  classical
  set e : Amb n := (V x : Amb n) with he
  have he1 : ‖e‖ = 1 := norm_eq_of_mem_sphere (V x)
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  set G : Site R R → ℝ := fun z => ⟪(V z : Amb n), e⟫ with hG
  set p : Site R R → Amb n := fun z => (V z : Amb n) - G z • e with hp
  have hep : ∀ z, ⟪e, p z⟫ = 0 := by
    intro z
    simp only [hp, hG]
    rw [inner_sub_right, real_inner_smul_right, hee, mul_one, real_inner_comm, sub_self]
  have hpsq : ∀ z, ‖p z‖ ^ 2 = 1 - G z ^ 2 := by
    intro z
    have h1 : ‖(V z : Amb n)‖ = 1 := norm_eq_of_mem_sphere (V z)
    simp only [hp]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, h1, he1, mul_one, one_pow,
      Real.norm_eq_abs, sq_abs]
    simp only [hG]
    ring
  have hGpos : ∀ z ∈ Compact.ball x m, 0 < G z := by
    intro z hz
    have h1 := CalCancelRemainder.norm_sub_centre_le (V := V) (x := x) (z := z) (m := m)
      (δ := 3 * ε) (by positivity) hV hz
    have h2 : (siteDist z x : ℝ) ≤ 2 * m := by exact_mod_cast siteDist_le_of_mem hz
    have h3 : ‖(V z : Amb n) - e‖ ≤ 1 := by
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
      linarith
    have h4 : ‖(V z : Amb n) - e‖ ^ 2 = 2 - 2 * G z := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere (V z), he1]
      simp only [hG]
      ring
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    linarith
  set H : ℝ → Site R R → ℝ := fun t z => Real.sqrt (1 - t ^ 2 * ‖p z‖ ^ 2) with hH
  set v : ℝ → Site R R → Amb n := fun t z =>
    if z ∈ Compact.ball x m then H t z • e + t • p z else (V z : Amb n) with hv
  have hrad : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, G z ^ 2 ≤ 1 - t ^ 2 * ‖p z‖ ^ 2 := by
    intro t ht z
    have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    have h2 := mul_le_of_le_one_left (sq_nonneg ‖p z‖) h1
    linarith [hpsq z]
  have hunit : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, ‖v t z‖ = 1 := by
    intro t ht z
    simp only [hv]
    split_ifs
    · have h0 : 0 ≤ 1 - t ^ 2 * ‖p z‖ ^ 2 := le_trans (sq_nonneg _) (hrad t ht z)
      have h1 : ‖H t z • e + t • p z‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hep, norm_smul,
          norm_smul, he1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
        simp only [hH]
        rw [Real.sq_sqrt h0]
        ring
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    · exact norm_eq_of_mem_sphere (V z)
  have hv1 : v 1 = fun z => (V z : Amb n) := by
    funext z
    simp only [hv]
    split_ifs with hz
    · have h1 : H 1 z = G z := by
        simp only [hH]
        rw [one_pow, one_mul, hpsq, sub_sub_cancel, Real.sqrt_sq (hGpos z hz).le]
      rw [h1, one_smul]
      simp only [hp]
      abel
    · rfl
  have hvc : Continuous v := by
    refine continuous_pi fun z => ?_
    simp only [hv]
    split_ifs
    · simp only [hH]
      fun_prop
    · exact continuous_const
  have hchord : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ b : Bond R, b.1 ∈ Compact.ball x m →
      b.tip ∈ Compact.ball x m → ‖v t b.1 - v t b.tip‖ < 3 * ε := by
    intro t ht b h1 h2
    have hc := hV b h1 h2
    unfold chord at hc
    refine lt_of_le_of_lt (b := t * ‖(V b.1 : Amb n) - (V b.tip : Amb n)‖) ?_
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc ht.1.le)
        (mul_lt_of_lt_one_left (by positivity) ht.2))
    have hsplit : ∀ (s : ℝ) (q : Amb n), ⟪e, q⟫ = 0 →
        ‖s • e + q‖ ^ 2 = s ^ 2 + ‖q‖ ^ 2 := by
      intro s q hq
      rw [norm_add_sq_real, real_inner_smul_left, hq, norm_smul, he1, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have hqo : ⟪e, p b.1 - p b.tip⟫ = 0 := by
      rw [inner_sub_right, hep, hep, sub_zero]
    have hvb : ∀ z ∈ Compact.ball x m, v t z = H t z • e + t • p z := fun z hz =>
      ite_eq_left hz
    have e1 : v t b.1 - v t b.tip
        = (H t b.1 - H t b.tip) • e + t • (p b.1 - p b.tip) := by
      rw [hvb _ h1, hvb _ h2, sub_smul, smul_sub t (p b.1) (p b.tip)]
      abel
    have e2 : (V b.1 : Amb n) - (V b.tip : Amb n)
        = (G b.1 - G b.tip) • e + (p b.1 - p b.tip) := by
      simp only [hp]
      rw [sub_smul]
      abel
    have hH2 : ∀ z, H t z ^ 2 = 1 - t ^ 2 * ‖p z‖ ^ 2 := fun z =>
      Real.sq_sqrt (le_trans (sq_nonneg _) (hrad t ht z))
    have hHG : ∀ z ∈ Compact.ball x m, G z ≤ H t z := fun z hz =>
      (Real.le_sqrt (hGpos z hz).le (le_trans (sq_nonneg _) (hrad t ht z))).2 (hrad t ht z)
    have hdiff : |H t b.1 - H t b.tip| ≤ t ^ 2 * |G b.1 - G b.tip| := by
      have hs : 0 < H t b.1 + H t b.tip :=
        add_pos ((hGpos _ h1).trans_le (hHG _ h1)) ((hGpos _ h2).trans_le (hHG _ h2))
      have hg0 : 0 ≤ G b.1 + G b.tip := (add_pos (hGpos _ h1) (hGpos _ h2)).le
      have h3 : (H t b.1 - H t b.tip) * (H t b.1 + H t b.tip)
          = t ^ 2 * ((G b.1 - G b.tip) * (G b.1 + G b.tip)) := by
        linear_combination hH2 b.1 - hH2 b.tip - t ^ 2 * hpsq b.1 + t ^ 2 * hpsq b.tip
      refine le_of_mul_le_mul_right ?_ hs
      have h4 := congrArg (fun y => |y|) h3
      simp only [abs_mul] at h4
      rw [abs_of_pos hs, abs_of_nonneg (sq_nonneg t), abs_of_nonneg hg0] at h4
      rw [h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add (hHG _ h1) (hHG _ h2))
        (mul_nonneg (sq_nonneg t) (abs_nonneg _))
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg ht.1.le (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, e1, e2, hsplit _ (t • (p b.1 - p b.tip)) (by
      rw [real_inner_smul_right, hqo, mul_zero]), hsplit _ _ hqo, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_add]
    refine add_le_add ?_ le_rfl
    have h5 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, mul_pow, sq_abs] at h5
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact pow_le_of_le_one (sq_nonneg t) (pow_le_one₀ ht.1.le ht.2.le) two_ne_zero
  set wt : ℝ → Site R R → Amb n := fun t z => w z - ⟪v t z, w z⟫ • v t z with hwt
  have hwc : Continuous wt := by
    refine continuous_pi fun z => ?_
    have h1 : Continuous fun t => v t z := (continuous_apply z).comp hvc
    fun_prop
  have hw1 : wt 1 = w := by
    funext z
    have h1 : v 1 z = (V z : Amb n) := congrFun hv1 z
    simp only [hwt, h1, (hw z).1, zero_smul, sub_zero]
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖fderiv ℝ f (v t) (wt t)‖ ≤ a := by
    intro t ht
    have hne : ∀ z, v t z ≠ 0 := fun z => by
      rw [← norm_pos_iff, hunit t ht]
      exact one_pos
    set Vt : Config (Site R R) n := units (v t) hne with hVt
    have hc : (fun z => (Vt z : Amb n)) = v t := funext fun z => hat_of_unit (hunit t ht z)
    rw [← hc]
    refine h Vt (fun b h1 h2 => ?_) (wt t) fun z => ?_
    · change ‖(Vt b.1 : Amb n) - (Vt b.tip : Amb n)‖ < 3 * ε
      rw [congrFun hc b.1, congrFun hc b.tip]
      exact hchord t ht b h1 h2
    · rw [congrFun hc z]
      have h1 : ⟪v t z, v t z⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hunit t ht, one_pow]
      have ho : ⟪v t z, wt t z⟫ = 0 := by
        simp only [hwt]
        rw [inner_sub_right, real_inner_smul_right, h1, mul_one, sub_self]
      refine ⟨ho, le_trans ?_ (hw z).2⟩
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      have h2 : ‖wt t z‖ ^ 2 = ‖w z‖ ^ 2 - ⟪v t z, w z⟫ ^ 2 := by
        simp only [hwt]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hunit t ht, mul_one,
          Real.norm_eq_abs, sq_abs, real_inner_comm]
        ring
      rw [h2]
      exact sub_le_self _ (sq_nonneg _)
  have hmem : (fun z => (V z : Amb n)) ∈ U := hgU V hV
  have hcont : ContinuousAt (fun t => fderiv ℝ f (v t) (wt t)) 1 := by
    have h1 : ContinuousAt (fderiv ℝ f) (v 1) := by
      rw [hv1]
      exact (hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hmem)
    exact (h1.comp hvc.continuousAt).clm_apply hwc.continuousAt
  have hlim := (hcont.norm.tendsto).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  rw [hv1, hw1] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact hbound t ht

end SigmaModel.CalCancelFirstDerivative
