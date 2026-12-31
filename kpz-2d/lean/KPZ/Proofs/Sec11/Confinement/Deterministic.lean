module

public import KPZ.Statements.Sec11.LimitSpace

/-! The maximisation estimate of Lemma 11.14 follows from the quadratic cost and a
linear bound on the rescaled gain. -/

open Set
open scoped ENNReal

namespace KPZ.Confinement

private theorem initialGrowth_pointwise {f : C(Plane, ℝ)} {n : ℝ} (hn : 0 < n)
    (hf : initialGrowth f n ≤ 2) (y : Plane) :
    |f y - f 0| ≤ (initialGrowth f n).toReal * (n + ‖y‖) := by
  have hfin : initialGrowth f n ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hf
  have hd : 0 < n + ‖y‖ := add_pos_of_pos_of_nonneg hn (norm_nonneg y)
  apply (div_le_iff₀ hd).mp
  have h := le_iSup (fun x : Plane => ENNReal.ofReal (|f x - f 0| / (n + ‖x‖))) y
  have he := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hd.le)] at he

private theorem normalized_displacement {M A b r : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (hA₂ : A ≤ 2) (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hr : 0 ≤ r)
    (h : r ^ 2 ≤ M * (A + b ^ 2) * (1 + r)) :
    r ≤ Real.sqrt (M * (2 + 6 * M)) * (Real.sqrt A + b) := by
  have hb₂ : b ^ 2 ≤ 1 := by nlinarith only [hb, hb₁, mul_nonneg hb (sub_nonneg.mpr hb₁)]
  have hrough : r ^ 2 ≤ (3 * M) * (1 + r) := by
    refine h.trans ?_
    have hAb : A + b ^ 2 ≤ 3 := by linarith only [hA₂, hb₂]
    simpa only [mul_comm M 3] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAb hM.le) (by linarith : 0 ≤ 1 + r)
  have hr' : r ≤ 1 + 6 * M := by
    by_cases hr₁ : r ≤ 1
    · linarith
    have hh : r ^ 2 ≤ (6 * M) * r := by
      exact hrough.trans (by nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr (le_of_not_ge hr₁))])
    have hh' : r * r ≤ (6 * M) * r := by simpa only [pow_two] using hh
    have := le_of_mul_le_mul_right hh' (lt_trans zero_lt_one (lt_of_not_ge hr₁))
    linarith
  have hsq : r ^ 2 ≤ (M * (2 + 6 * M)) * (Real.sqrt A + b) ^ 2 := by
    calc
      _ ≤ M * (A + b ^ 2) * (1 + r) := h
      _ ≤ M * (A + b ^ 2) * (2 + 6 * M) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hr']) (by positivity)
      _ = (M * (2 + 6 * M)) * (A + b ^ 2) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [Real.sq_sqrt hA, mul_nonneg (Real.sqrt_nonneg A) hb]
  have hroot := Real.sq_sqrt (show 0 ≤ M * (2 + 6 * M) by positivity)
  have hbound : r ^ 2 ≤ (Real.sqrt (M * (2 + 6 * M)) * (Real.sqrt A + b)) ^ 2 := by
    rwa [mul_pow, hroot]
  exact le_of_sq_le_sq hbound (by positivity)

/-- A bound for every start that scores at least as well as the origin gives both
attainment on a compact ball and the claimed bound for all maximisers. -/
public theorem slow_maximizers_of_gain {k K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n s t : ℝ} (hst : s < t) (L : Landscape) (x : Plane)
      (f : C(Plane, ℝ)), 1 ≤ n → t - s ≤ 3 * n → ‖x‖ ≤ k → initialGrowth f n ≤ 2 →
      (∀ y : Plane, |landscapeGain L s t hst y x| ≤ K * n ^ (-2 / 25 : ℝ) * (n + ‖y‖)) →
      ∃ a : ℝ, IsAttainedMax (fun y => f y + landscapeValue L s t hst y x) a ∧
        ∀ y, f y + landscapeValue L s t hst y x = a →
          ‖y‖ ≤ C * n * (Real.sqrt (initialGrowth f n).toReal + n ^ (-1 / 25 : ℝ)) := by
  let M := 12 * (1 + 2 * K) + 4 * k ^ 2
  let C := Real.sqrt (M * (2 + 6 * M))
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n s t hst L x f hn hd hx hf hG
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let A := (initialGrowth f n).toReal
  let b := n ^ (-1 / 25 : ℝ)
  let e := n ^ (-2 / 25 : ℝ)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hA₂ : A ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hf
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hbe : b ^ 2 = e := by
    dsimp [b, e]
    rw [sq, ← Real.rpow_add hn₀]
    congr 1
    norm_num
  have he : 0 ≤ e := hbe ▸ sq_nonneg b
  have hne : 1 ≤ n ^ 2 * e := by
    dsimp [e]
    rw [← Real.rpow_natCast n 2, ← Real.rpow_add hn₀]
    apply Real.one_le_rpow hn
    norm_num
  let F := fun y => f y + landscapeValue L s t hst y x
  let R := C * n * (Real.sqrt A + b)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hconfine (y : Plane) (hy : F 0 ≤ F y) : ‖y‖ ≤ R := by
    have hf' := (le_abs_self (f y - f 0)).trans (initialGrowth_pointwise hn₀ hf y)
    have hGy := (le_abs_self _).trans (hG y)
    have hG₀ := (neg_abs_le (landscapeGain L s t hst 0 x)).trans' (neg_le_neg (hG 0))
    rw [norm_zero, add_zero] at hG₀
    have hG₀' : -(K * e * (n + ‖y‖)) ≤ landscapeGain L s t hst 0 x :=
      (neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg y))
        (mul_nonneg hK he))).trans hG₀
    have hcompare :
        ‖y - x‖ ^ 2 / (2 * (t - s)) ≤
          (A + 2 * K * e) * (n + ‖y‖) + ‖x‖ ^ 2 / (2 * (t - s)) := by
      change f 0 + landscapeValue L s t hst 0 x ≤ f y + landscapeValue L s t hst y x at hy
      unfold landscapeGain at hGy hG₀'
      rw [zero_sub, norm_neg] at hG₀'
      change f y - f 0 ≤ A * (n + ‖y‖) at hf'
      change _ ≤ K * e * (n + ‖y‖) at hGy
      linarith only [hy, hf', hGy, hG₀']
    have hd₀ : 0 < 2 * (t - s) := by linarith only [hst]
    have hmove : ‖y - x‖ ^ 2 ≤ (A + 2 * K * e) * (n + ‖y‖) * (6 * n) + ‖x‖ ^ 2 := by
      have hh := (div_le_iff₀ hd₀).mp hcompare
      rw [add_mul, div_mul_cancel₀ _ hd₀.ne'] at hh
      have hnonneg : 0 ≤ (A + 2 * K * e) * (n + ‖y‖) := by positivity
      exact hh.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (by linarith only [hd]) hnonneg) _)
    have htriangle : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa only [add_comm] using norm_le_insert' y x
    have hnorm : ‖y‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
      have hh := pow_le_pow_left₀ (norm_nonneg y) htriangle 2
      nlinarith only [hh, sq_nonneg (‖y - x‖ - ‖x‖)]
    have hx₂ : ‖x‖ ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hquadratic : ‖y‖ ^ 2 ≤ 12 * n * (A + 2 * K * e) * (n + ‖y‖) + 4 * k ^ 2 := by
      linarith only [hnorm, hmove, hx₂]
    let r := ‖y‖ / n
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hyr : ‖y‖ = r * n := by dsimp [r]; exact (div_mul_cancel₀ _ hn₀.ne').symm
    have hscaled : r ^ 2 ≤ M * (A + e) * (1 + r) := by
      have hcoeff : A + 2 * K * e ≤ (1 + 2 * K) * (A + e) := by
        nlinarith only [he, mul_nonneg hK hA]
      have hconst : 1 ≤ n ^ 2 * ((A + e) * (1 + r)) := by
        refine hne.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg n))
        nlinarith only [hA, mul_nonneg (add_nonneg hA he) hr]
      apply le_of_mul_le_mul_right (a := n ^ 2) _ (by positivity)
      calc
        r ^ 2 * n ^ 2 = ‖y‖ ^ 2 := by rw [hyr, mul_pow]
        _ ≤ _ := hquadratic
        _ = 12 * (A + 2 * K * e) * (1 + r) * n ^ 2 + 4 * k ^ 2 := by rw [hyr]; ring
        _ ≤ 12 * ((1 + 2 * K) * (A + e)) * (1 + r) * n ^ 2 +
            4 * k ^ 2 * (n ^ 2 * ((A + e) * (1 + r))) := by
          refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) hconst)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num))
              (by linarith)) (sq_nonneg n)
        _ = M * (A + e) * (1 + r) * n ^ 2 := by dsimp [M]; ring
    rw [← hbe] at hscaled
    have hfinal := normalized_displacement hM hA hA₂ hb hb₁ hr hscaled
    rw [hyr]
    simpa only [R, C, mul_right_comm] using mul_le_mul_of_nonneg_right hfinal hn₀.le
  have hball : (0 : Plane) ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_self]
    exact hR
  have hcont : Continuous F := by
    change Continuous (fun y => f y + L (⟨(s, t), hst⟩, (y, x)))
    fun_prop
  obtain ⟨p, _, hp⟩ :=
    (isCompact_closedBall (0 : Plane) R).exists_isMaxOn ⟨0, hball⟩ hcont.continuousOn
  have hmax (y : Plane) : F y ≤ F p := by
    by_cases hy : F 0 ≤ F y
    · exact hp (by simpa only [Metric.mem_closedBall, dist_zero_right] using hconfine y hy)
    · exact (le_of_not_ge hy).trans (hp hball)
  refine ⟨F p, ⟨hmax, ⟨p, rfl⟩⟩, fun y hy => hconfine y ?_⟩
  change F y = F p at hy
  rw [hy]
  exact hmax 0

end KPZ.Confinement
