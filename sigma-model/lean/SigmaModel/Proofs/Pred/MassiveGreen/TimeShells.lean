module

public import SigmaModel.Proofs.Pred.MassiveGreen.HeatIntegral
public import SigmaModel.Proofs.Step.Array.Polynomial

/-!
# Dyadic time shells for the massive Green function
P2:L2423, using the heat kernel route.
-/

public section

namespace SigmaModel.MassiveGreen

open MeasureTheory Set SigmaModel.Pred

variable {κ : Lattice → ℝ} {δ C m : ℝ} (H : HeatData κ δ C)

theorem HeatData.diff_integrable (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hm : 0 < m)
    (ds : List (Fin 2)) (x : Lattice) :
    IntegrableOn (fun t => Real.exp (-m*t) * latticeDiff ds (H.p t) x) (Ioi 0) := by
  induction ds generalizing x with
  | nil => exact H.integrable hδ hC hm x
  | cons j ds ih =>
    -- Forward differences commute.
    have he (f : Lattice → ℝ) :
        latticeDiff (j :: ds) f x =
          latticeDiff ds f (x + unitStep j) - latticeDiff ds f x := by
      rw [latticeDiff, PredictionArray.latticeDiff_sub]
      simp_rw [add_comm _ (unitStep j)]
      rw [PredictionArray.latticeDiff_translate]
    simp only [he, mul_sub]
    exact (ih _).sub (ih _)

theorem HeatData.diff_green (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hm : 0 < m)
    (ds : List (Fin 2)) (x : Lattice) :
    latticeDiff ds (H.green m) x =
      ∫ t in Ioi 0, Real.exp (-m*t) * latticeDiff ds (H.p t) x := by
  induction ds generalizing x with
  | nil => rfl
  | cons j ds ih =>
    have he (f : Lattice → ℝ) :
        latticeDiff (j :: ds) f x =
          latticeDiff ds f (x + unitStep j) - latticeDiff ds f x := by
      rw [latticeDiff, PredictionArray.latticeDiff_sub]
      simp_rw [add_comm _ (unitStep j)]
      rw [PredictionArray.latticeDiff_translate]
    simp only [he, ih, mul_sub]
    exact (integral_sub (H.diff_integrable hδ hC hm ds _)
      (H.diff_integrable hδ hC hm ds _)).symm

private theorem heat_amp {b R t : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hR : 1 ≤ R) (ht : R ^ 2 ≤ 1 + t) (ds : List (Fin 2)) (hj : ds.length ≤ 2) :
    C / (1 + t) * ((Real.sqrt (1+t))⁻¹ + b/R)^ds.length ≤
      4*C / R^2 * (R⁻¹)^ds.length := by
  have hp : 0 < 1+t := by nlinarith
  have hRp : 0 < R := by linarith
  have hs : R ≤ Real.sqrt (1+t) := by
    rw [Real.le_sqrt (by positivity) hp.le]
    exact ht
  have hsi : (Real.sqrt (1+t))⁻¹ ≤ R⁻¹ := by
    exact (inv_le_inv₀ (hRp.trans_le hs) hRp).mpr hs
  have hsum : (Real.sqrt (1+t))⁻¹ + b/R ≤ 2 * R⁻¹ := by
    have hb' : b/R ≤ R⁻¹ := by rw [div_eq_mul_inv]; simpa using
      mul_le_mul_of_nonneg_right hb₁ (inv_nonneg.mpr hRp.le)
    linarith
  have hbase : C/(1+t) ≤ C/R^2 := by gcongr
  calc
    _ ≤ C/R^2 * (2*R⁻¹)^ds.length := by
      gcongr
    _ = C/R^2 * 2^ds.length * (R⁻¹)^ds.length := by rw [mul_pow]; ring
    _ ≤ _ := by
      have hh : (2:ℝ)^ds.length ≤ 4 := by
        interval_cases ds.length <;> norm_num
      calc
        _ ≤ C/R^2 * 4 * (R⁻¹)^ds.length := by gcongr
        _ = _ := by ring

private theorem interval_shell (hδ : 0 < δ) (hC : 0 < C) (hm : 0 < m)
    {b R : ℝ} (hb : 0 < b) (hbδ : b ≤ δ) (hb₁ : b ≤ 1) (hR : 1 ≤ R)
    (ds : List (Fin 2)) (hj : ds.length ≤ 2) (x : Lattice) :
    (∫ t in Ioc (R^2-1) ((2*R)^2-1),
      ‖Real.exp (-m*t) * latticeDiff ds (H.p t) x‖) ≤
        12*C*Real.exp (4*C*b^2) * (R⁻¹)^ds.length *
          Real.exp (-(b/R)*stepNorm x) := by
  let A := 4*C/R^2*(R⁻¹)^ds.length * Real.exp (-(b/R)*stepNorm x + 4*C*b^2)
  have hRp : 0 < R := by linarith
  have h0 : 0 ≤ R^2-1 := by nlinarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hi := IntegrableOn.mono_set (H.diff_integrable hδ.le hC.le hm ds x).norm
    (show Ioc (R^2-1) ((2*R)^2-1) ⊆ Ioi 0 from fun t ht =>
      h0.trans_lt ht.1)
  calc
    _ ≤ ∫ _t in Ioc (R^2-1) ((2*R)^2-1), A := by
      apply integral_mono_ae hi (integrableOn_const (by simp [Real.volume_Ioc]))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 := (h0.trans_lt ht.1).le
      have hbR : 0 ≤ b/R := by positivity
      have hbRδ : b/R ≤ δ := (div_le_self hb.le hR).trans hbδ
      have h := H.bound t (b/R) ht0 hbR hbRδ ds hj x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-m*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have htime : C*t*(b/R)^2 ≤ 4*C*b^2 := by
        have ht' : t ≤ 4*R^2 := by nlinarith [ht.2]
        calc
          _ ≤ C*(4*R^2)*(b/R)^2 := by gcongr
          _ = _ := by field_simp
      calc
        _ ≤ 1 * |latticeDiff ds (H.p t) x| := by gcongr
        _ ≤ A := by
          rw [one_mul]
          apply h.trans
          dsimp only [A]
          have hta : R^2-1 < t := ht.1
          exact mul_le_mul (heat_amp (t := t) hC.le hb hb₁ hR (by linarith) ds hj)
            (Real.exp_le_exp.mpr (by linarith only [htime])) (Real.exp_nonneg _)
            (by positivity)
    _ = _ := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by nlinarith)]
      simp only [smul_eq_mul, A, Real.exp_add]
      field_simp
      ring

private theorem tail_shell (hδ : 0 < δ) (hC : 0 < C) {b R L : ℝ}
    (hb : 0 < b) (hbδ : b ≤ δ) (hb₁ : b ≤ 1) (hR : 1 ≤ R)
    (hLR : R ≤ L) (hL : L ≤ 2*R) (hbC : C*b^2 ≤ 1/8)
    (ds : List (Fin 2)) (hj : ds.length ≤ 2) (x : Lattice) :
    (∫ t in Ioi (R^2-1),
      ‖Real.exp (-(L^2)⁻¹*t) * latticeDiff ds (H.p t) x‖) ≤
        32*C * (R⁻¹)^ds.length * Real.exp (-(b/R)*stepNorm x) := by
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := hRp.trans_le hLR
  let m := (L^2)⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have h0 : 0 ≤ R^2-1 := by nlinarith
  let A := 4*C/R^2*(R⁻¹)^ds.length * Real.exp (-(b/R)*stepNorm x)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hi := (integrableOn_exp_mul_Ioi (a := -(m/2)) (by linarith) (R^2-1)).const_mul A
  have hmass : C*(b/R)^2 ≤ m/2 := by
    dsimp [m]
    have hsq : L^2 ≤ 4*R^2 := by nlinarith
    rw [div_pow, ← mul_div_assoc]
    have hprod : C*b^2 * L^2 ≤ R^2/2 := by
      calc
        _ ≤ C*b^2*(4*R^2) := by gcongr
        _ ≤ (1/8)*(4*R^2) := by gcongr
        _ = _ := by ring
    field_simp
    nlinarith only [hprod]
  calc
    _ ≤ ∫ t in Ioi (R^2-1), A * Real.exp (-(m/2)*t) := by
      apply integral_mono_ae
        (IntegrableOn.mono_set (H.diff_integrable hδ.le hC.le hm ds x).norm
          (show Ioi (R^2-1) ⊆ Ioi 0 from fun t ht => h0.trans_lt ht)) hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 := (h0.trans_lt ht).le
      have h := H.bound t (b/R) ht0 (by positivity)
        ((div_le_self hb.le hR).trans hbδ) ds hj x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (-m*t) * (C/(1+t) * ((Real.sqrt (1+t))⁻¹+b/R)^ds.length *
            Real.exp (-(b/R)*stepNorm x+C*t*(b/R)^2)) := by gcongr
        _ ≤ A * Real.exp (-(m/2)*t) := by
          have ht' : R^2-1 < t := ht
          have ha := heat_amp (t := t) hC.le hb hb₁ hR (by linarith) ds hj
          have hex : Real.exp (-m*t + (-(b/R)*stepNorm x+C*t*(b/R)^2)) ≤
              Real.exp (-(b/R)*stepNorm x + -(m/2)*t) := by
            rw [Real.exp_le_exp]
            nlinarith [mul_le_mul_of_nonneg_right hmass ht0]
          calc
            _ = (C/(1+t)*((Real.sqrt (1+t))⁻¹+b/R)^ds.length) *
                Real.exp (-m*t + (-(b/R)*stepNorm x+C*t*(b/R)^2)) := by
              simp_rw [Real.exp_add]
              ring
            _ ≤ (4*C/R^2*(R⁻¹)^ds.length) * Real.exp (-(b/R)*stepNorm x + -(m/2)*t) :=
              mul_le_mul ha hex (Real.exp_nonneg _) (by positivity)
            _ = _ := by dsimp only [A]; rw [Real.exp_add]; ring
    _ = A * (-Real.exp (-(m/2)*(R^2-1))/(-(m/2))) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(m/2) < 0)]
    _ ≤ A * (2/m) := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [neg_div_neg_eq]
      have h : Real.exp (-(m/2)*(R^2-1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        _ ≤ 1/(m/2) := div_le_div_of_nonneg_right h (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      have hsq : L^2 ≤ 4*R^2 := by nlinarith
      dsimp only [A, m]
      rw [div_inv_eq_mul]
      calc
        _ = (8*C*(L^2/R^2)) * (R⁻¹)^ds.length *
            Real.exp (-(b/R)*stepNorm x) := by ring
        _ ≤ _ := by
          have hh : L^2/R^2 ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
          have hcoeff : 8*C*(L^2/R^2) ≤ 32*C := by nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (Real.exp_nonneg _)

private theorem sum_shells (hδ : 0 < δ) (hC : 0 < C) (hm : 0 < m)
    {b : ℝ} (hb : 0 < b) (hbδ : b ≤ δ) (hb₁ : b ≤ 1)
    (ds : List (Fin 2)) (hj : ds.length ≤ 2) (x : Lattice) (N : ℕ) :
    (∫ t in Ioc 0 (((2:ℝ)^N)^2 - 1),
      ‖Real.exp (-m*t) * latticeDiff ds (H.p t) x‖) ≤
        ∑ k ∈ Finset.range N, 12*C*Real.exp (4*C*b^2) *
          (((2:ℝ)^k)⁻¹)^ds.length * Real.exp (-(b/(2:ℝ)^k)*stepNorm x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let R : ℝ := 2^N
    have hR : 1 ≤ R := one_le_pow₀ (n := N) (by norm_num : (1:ℝ) ≤ 2)
    have h0 : 0 ≤ R^2-1 := by nlinarith
    have h01 : R^2-1 ≤ (2*R)^2-1 := by nlinarith
    have hi : IntegrableOn (fun t => ‖Real.exp (-m*t) * latticeDiff ds (H.p t) x‖)
        (Ioi 0) := (H.diff_integrable hδ.le hC.le hm ds x).norm
    rw [show (2:ℝ)^(N+1) = 2*R by rw [pow_succ]; dsimp [R]; ring,
      Finset.sum_range_succ]
    change (∫ t in Ioc 0 ((2*R)^2-1), _) ≤ _ + _
    rw [← Ioc_union_Ioc_eq_Ioc h0 h01, setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi.mono_set (fun t ht => ht.1)) (hi.mono_set (fun t ht => h0.trans_lt ht.1))]
    exact add_le_add ih (interval_shell H hδ hC hm hb hbδ hb₁ hR ds hj x)

theorem HeatData.green_shells (hδ : 0 < δ) (hC : 0 < C) {b : ℝ}
    (hb : 0 < b) (hbδ : b ≤ δ) (hb₁ : b ≤ 1) (hbC : C*b^2 ≤ 1/8)
    (L : ℕ) (hL : 2 ≤ L) (ds : List (Fin 2)) (hj : ds.length ≤ 2)
    (x : Lattice) :
    |latticeDiff ds (H.green (((L:ℝ)^2)⁻¹)) x| ≤
      (32*C*Real.exp (4*C*b^2)) * ∑ k ∈ Finset.range (Nat.log 2 L + 1),
        (((2:ℝ)^k)⁻¹)^ds.length *
          Real.exp (-(b/(2:ℝ)^k)*stepNorm x) := by
  let N := Nat.log 2 L
  let R : ℝ := 2^N
  let m := ((L:ℝ)^2)⁻¹
  have hLp : 0 < (L:ℝ) := by positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hR : 1 ≤ R := one_le_pow₀ (n := N) (by norm_num : (1:ℝ) ≤ 2)
  have hRL : R ≤ L := by
    dsimp [R, N]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
  have hLR : (L:ℝ) ≤ 2*R := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
    rw [pow_succ, mul_comm] at ht
    dsimp [R, N]
    exact_mod_cast ht.le
  have h0 : 0 ≤ R^2-1 := by nlinarith
  let F (t : ℝ) := ‖Real.exp (-m*t) * latticeDiff ds (H.p t) x‖
  have hi : IntegrableOn F (Ioi 0) := (H.diff_integrable hδ.le hC.le hm ds x).norm
  have hsplit : Ioc 0 (R^2-1) ∪ Ioi (R^2-1) = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases hh : t ≤ R^2-1
      · exact Or.inl ⟨h, hh⟩
      · exact Or.inr (lt_of_not_ge hh)
  rw [H.diff_green hδ.le hC.le hm]
  calc
    _ ≤ ∫ t in Ioi 0, F t := norm_integral_le_integral_norm _
    _ = (∫ t in Ioc 0 (R^2-1), F t) + ∫ t in Ioi (R^2-1), F t := by
      rw [← hsplit, setIntegral_union _ measurableSet_Ioi
        (hi.mono_set fun t ht => ht.1) (hi.mono_set fun t ht => h0.trans_lt ht)]
      exact Set.disjoint_left.mpr fun t ht ht' => (not_lt_of_ge ht.2) ht'
    _ ≤ (∑ k ∈ Finset.range N, 12*C*Real.exp (4*C*b^2) *
          (((2:ℝ)^k)⁻¹)^ds.length * Real.exp (-(b/(2:ℝ)^k)*stepNorm x)) +
        32*C * (R⁻¹)^ds.length * Real.exp (-(b/R)*stepNorm x) :=
      add_le_add (sum_shells H hδ hC hm hb hbδ hb₁ ds hj x N)
        (tail_shell H hδ hC hb hbδ hb₁ hR hRL hLR hbC ds hj x)
    _ ≤ _ := by
      change _ ≤ (32*C*Real.exp (4*C*b^2)) * ∑ k ∈ Finset.range (N+1), _
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hex : 1 ≤ Real.exp (4*C*b^2) := Real.one_le_exp (by positivity)
      apply add_le_add
      · apply Finset.sum_le_sum
        intro k hk
        have h : 12*C ≤ 32*C := by linarith
        rw [← mul_assoc]
        gcongr
      · dsimp [R]
        calc
          _ = 32*C * ((((2:ℝ)^N)⁻¹)^ds.length * Real.exp (-(b/(2:ℝ)^N)*stepNorm x)) := by
            ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hh := mul_le_mul_of_nonneg_left hex (show 0 ≤ 32*C by positivity)
            simpa using hh

end SigmaModel.MassiveGreen
