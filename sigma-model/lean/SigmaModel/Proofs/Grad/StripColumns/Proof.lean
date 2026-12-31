module

public import SigmaModel.Proofs.Grad.StripColumns.Column
public import SigmaModel.Proofs.Grad.StripColumns.Sums
public import SigmaModel.Proofs.Grad.IrregularWeights.Plane

/-!
# `GradStripColumns`: replacement of both columns and of the incoming weights (P2:L3254–3277)

Both columns of the reference product are placed at the block `Y`, by translation invariance of
the reference weight. The difference of the two products splits into the incoming error, which
gains `L^(-3/4)` from the strip average, and the two column errors, which gain `L^(-1/2)`.
-/

public section

namespace SigmaModel.GradStripColumns

open Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Grad

/-- The exponential decay absorbs the polynomial and slow exponential growth in the distance of
the two blocks, when that distance is at most `k + n/L + 2 + k'`. -/
private theorem absorb_columns {a s aW k k' n r L : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hsa : s ≤ a / 8) (hsW : s ≤ aW / 2) (hL : 2 ≤ L) (hLa : 2 * a / s ≤ L)
    (hk' : 0 ≤ k') (hk : 0 ≤ k) (hn : 0 ≤ n) (hr : 0 ≤ r) (hr' : r ≤ k + n / L + 2 + k') :
    (1 + r) ^ 2 * Real.exp (a * r / L) *
        (Real.exp (-(a / 2) * k) * Real.exp (-(a / 2) * k')) ≤
      (2 + 16 / s ^ 2) * Real.exp (4 * s) * Real.exp (-s * r) * Real.exp (-(a / 4) * k) *
        Real.exp (aW * n) := by
  have hL0 : 0 < L := by linarith
  have hpoly : (1 + r) ^ 2 ≤ (2 + 16 / s ^ 2) * Real.exp (s * r / 2) := by
    have h1 := Real.pow_div_factorial_le_exp (s * r / 2) (by positivity) 2
    norm_num at h1
    have h2 : r ^ 2 ≤ 8 / s ^ 2 * Real.exp (s * r / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [h1]
    have h3 := Real.one_le_exp (show 0 ≤ s * r / 2 by positivity)
    calc (1 + r) ^ 2 ≤ 2 + 2 * r ^ 2 := by nlinarith only [sq_nonneg (r - 1)]
      _ ≤ 2 * Real.exp (s * r / 2) + 2 * (8 / s ^ 2 * Real.exp (s * r / 2)) := by linarith
      _ = _ := by ring
  have hslow : a * r / L ≤ s * r / 2 := by
    rw [div_le_iff₀ hL0]
    rw [div_le_iff₀ hs] at hLa
    nlinarith only [mul_le_mul_of_nonneg_right hLa hr]
  have hnL : n / L ≤ n / 2 := div_le_div_of_nonneg_left hn two_pos hL
  have hfast : s * r / 2 + a * r / L + (-(a / 2) * k + -(a / 2) * k') ≤
      s * r / 2 + (4 * s + -s * r + -(a / 4) * k + aW * n) - s * r / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 2 * s by positivity)
    have h2 := mul_le_mul_of_nonneg_right hsa hk
    have h3 := mul_le_mul_of_nonneg_right hsa hk'
    have h4 := mul_le_mul_of_nonneg_left hnL (show 0 ≤ 2 * s by positivity)
    have h5 := mul_le_mul_of_nonneg_right (show s ≤ aW by linarith) hn
    nlinarith only [h1, h2, h3, h4, h5, hslow, mul_nonneg ha.le hk']
  calc (1 + r) ^ 2 * Real.exp (a * r / L) *
        (Real.exp (-(a / 2) * k) * Real.exp (-(a / 2) * k'))
      ≤ (2 + 16 / s ^ 2) * Real.exp (s * r / 2) * Real.exp (a * r / L) *
          (Real.exp (-(a / 2) * k) * Real.exp (-(a / 2) * k')) := by gcongr
    _ = (2 + 16 / s ^ 2) *
          Real.exp (s * r / 2 + a * r / L + (-(a / 2) * k + -(a / 2) * k')) := by
        simp only [Real.exp_add]
        ring
    _ ≤ (2 + 16 / s ^ 2) * Real.exp (4 * s + -s * r + -(a / 4) * k + aW * n) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith only [hfast]
    _ = _ := by
        simp only [Real.exp_add]
        ring

/-- The same for the incoming error, which keeps a decay in the fine distance. -/
private theorem absorb_incoming {a s k k' n r L : ℝ} (hs : 0 < s)
    (hsa : s ≤ a / 8) (hL : 2 ≤ L) (hk' : 0 ≤ k') (hk : 0 ≤ k) (hn : 0 ≤ n)
    (hr' : r ≤ k + n / L + 2 + k') :
    Real.exp (-(a / 2) * k) * Real.exp (-(a / 2) * k') * Real.exp (-s * n) ≤
      Real.exp (2 * s) * Real.exp (-s * r) * Real.exp (-(a / 4) * k) *
        Real.exp (-(s / 2) * n) := by
  simp only [← Real.exp_add]
  rw [Real.exp_le_exp]
  have hnL : n / L ≤ n / 2 := div_le_div_of_nonneg_left hn two_pos hL
  have h1 := mul_le_mul_of_nonneg_left (hr'.trans (by linarith : k + n / L + 2 + k' ≤
    k + n / 2 + 2 + k')) hs.le
  have h2 := mul_le_mul_of_nonneg_right hsa hk
  have h3 := mul_le_mul_of_nonneg_right hsa hk'
  have ha : 0 ≤ a := by linarith
  nlinarith only [h1, h2, h3, mul_nonneg ha hk, mul_nonneg ha hk']

/-- The pointwise bound of the difference of the two products. -/
private theorem pair_le {g gb : Grid} {φ : ℝ → ℝ} {C Cb W Wb : Lattice → Lattice → ℝ}
    {α a B Bp s aW : ℝ} (h : Columns g gb φ C Cb α a B Bp) (hs : 0 < s) (hsa : s ≤ a / 8)
    (hsW : s ≤ aW / 2) (hLa : 2 * a / s ≤ g.L)
    (hnear : ∀ x y, |W x y - Wb x y| ≤ (g.L : ℝ) ^ (-(1/4 : ℝ)) *
      gradCutWeight g.fine x * Real.exp (-s * stepNorm (x - y)))
    (Y Z x y : Lattice) :
    |g.liftP φ C x Y * W x y * g.liftP φ C y Z -
        gb.liftP φ Cb (x - shift g Y) Y * Wb x y * gb.liftP φ Cb (y - shift g Y) Z| ≤
      Real.exp (-s * stepNorm (Y - Z)) * Real.exp (-(a / 4) * stepNorm (g.liftIndex x - Y)) *
        ((columnConst α a B Bp * B + (B + columnConst α a B Bp) * columnConst α a B Bp) *
              (2 + 16 / s ^ 2) * Real.exp (4 * s) * (Real.sqrt g.L)⁻¹ *
              gradCutWeight g.coarse Y *
            (Real.exp (aW * stepNorm (x - y)) * |Wb x y|) +
          B ^ 2 * Real.exp (2 * s) * (g.L : ℝ) ^ (-(1/4 : ℝ)) *
            (gradCutWeight g.fine x * Real.exp (-(s / 2) * stepNorm (x - y)))) := by
  have ha := h.a_pos
  have hB := h.B_pos
  have hF := h.const_nonneg
  set F := columnConst α a B Bp with hFdef
  have hL : (2 : ℝ) ≤ g.L := by exact_mod_cast h.legal.2.1
  set k := stepNorm (g.liftIndex x - Y) with hk
  set k' := stepNorm (g.liftIndex y - Z) with hk'
  set n := stepNorm (x - y) with hn
  set r := stepNorm (Y - Z) with hr
  have hr' : (r : ℝ) ≤ k + n / g.L + 2 + k' := by
    have h1 := index_dist_le h.legal x y
    have h2 : r ≤ k + stepNorm (g.liftIndex x - g.liftIndex y) + k' := by
      simp only [hr, hk, hk', stepNorm, Pi.sub_apply]
      omega
    have h3 : (r : ℝ) ≤ k + stepNorm (g.liftIndex x - g.liftIndex y) + k' := by exact_mod_cast h2
    linarith
  set ψ := gradCutWeight g.coarse Y with hψ
  have hψ0 : 0 < ψ := cutWeight_pos _ _
  set q := (Real.sqrt g.L)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hqψ : q * ψ ≤ 1 := by
    have h1 : q ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      rw [Real.one_le_sqrt]
      linarith
    exact (mul_le_of_le_one_left hψ0.le h1).trans (cutWeight_le_one _ _)
  set ek := Real.exp (-(a / 2) * k) with hek
  set ek' := Real.exp (-(a / 2) * k') with hek'
  set G := (1 + (r : ℝ)) ^ 2 * Real.exp (a * r / g.L) with hG
  have hG1 : 1 ≤ G :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      (Real.one_le_exp (by positivity))
  set P := g.liftP φ C x Y with hP
  set P' := g.liftP φ C y Z with hP'
  set Q := gb.liftP φ Cb (x - shift g Y) Y with hQ
  set Q' := gb.liftP φ Cb (y - shift g Y) Z with hQ'
  have hdecay (m : ℕ) : Real.exp (-a * m) ≤ Real.exp (-(a / 2) * m) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) m)]
  have bP : |P| ≤ B * ek := (h.column_le x Y).trans (mul_le_mul_of_nonneg_left (hdecay _) hB.le)
  have bP' : |P'| ≤ B * ek' :=
    (h.column_le y Z).trans (mul_le_mul_of_nonneg_left (hdecay _) hB.le)
  have bE : |P - Q| ≤ F * (q * ψ) * ek := by
    refine (h.shifted_le x Y Y).trans_eq ?_
    have h0 : stepNorm (Y - Y) = 0 := by simp [stepNorm]
    rw [h0]
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one, mul_zero, zero_div, Real.exp_zero,
      ← hFdef, ← hk, ← hψ, ← hq, ← hek]
    ring
  have bE' : |P' - Q'| ≤ F * (q * ψ) * G * ek' := by
    refine (h.shifted_le y Y Z).trans_eq ?_
    rw [hG]
    ring
  have bQ : |Q| ≤ (B + F) * ek := by
    have h1 := abs_sub_abs_le_abs_sub Q P
    rw [abs_sub_comm] at h1
    have h2 : F * (q * ψ) * ek ≤ F * ek :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hF hqψ) (Real.exp_pos _).le
    linarith
  have hcol : |(P - Q) * Wb x y * P' + Q * Wb x y * (P' - Q')| ≤
      (F * B + (B + F) * F) * (q * ψ) * |Wb x y| * (G * (ek * ek')) := by
    have h1 : |(P - Q) * Wb x y * P'| ≤ F * (q * ψ) * ek * |Wb x y| * (B * ek') := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right bE (abs_nonneg _)) bP' (abs_nonneg _)
        (by positivity)
    have h2 : |Q * Wb x y * (P' - Q')| ≤
        (B + F) * ek * |Wb x y| * (F * (q * ψ) * G * ek') := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right bQ (abs_nonneg _)) bE' (abs_nonneg _)
        (by positivity)
    have h3 : F * (q * ψ) * ek * |Wb x y| * (B * ek') ≤
        F * (q * ψ) * ek * |Wb x y| * (B * ek') * G :=
      le_mul_of_one_le_right (by positivity) hG1
    refine (abs_add_le _ _).trans ((add_le_add (h1.trans h3) h2).trans_eq ?_)
    ring
  have hinc : |P * (W x y - Wb x y) * P'| ≤ B ^ 2 * (g.L : ℝ) ^ (-(1/4 : ℝ)) *
      gradCutWeight g.fine x * (ek * ek' * Real.exp (-s * n)) := by
    have hψf := cutWeight_pos g.fine x
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul bP (hnear x y) (abs_nonneg _) (by positivity)) bP'
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← hn]
    ring
  have hsum : P * W x y * P' - Q * Wb x y * Q' =
      ((P - Q) * Wb x y * P' + Q * Wb x y * (P' - Q')) + P * (W x y - Wb x y) * P' := by ring
  have A1 := absorb_columns (aW := aW) ha hs hsa hsW hL hLa (Nat.cast_nonneg k')
    (Nat.cast_nonneg k) (Nat.cast_nonneg n) (Nat.cast_nonneg r) hr'
  have A2 := absorb_incoming (a := a) hs hsa hL (Nat.cast_nonneg k') (Nat.cast_nonneg k)
    (Nat.cast_nonneg n) hr'
  rw [← hek, ← hek', ← hG] at A1
  rw [← hek, ← hek'] at A2
  have hψf := cutWeight_pos g.fine x
  rw [hsum]
  refine (abs_add_le _ _).trans ((add_le_add
    (hcol.trans (mul_le_mul_of_nonneg_left A1 (by positivity)))
    (hinc.trans (mul_le_mul_of_nonneg_left A2 (by positivity)))).trans_eq ?_)
  ring

/-- Summation of the pointwise bound over both fine variables. -/
private theorem pair_sum {g : Grid} (hg : g.Legal) {c s aW BW E C₁ C₂ : ℝ} (hc : 0 < c)
    (hs : 0 < s) (hE : 0 ≤ E) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBW : 0 ≤ BW)
    {Wb : Lattice → Lattice → ℝ}
    (hWs : ∀ x, Summable (fun y => Real.exp (aW * stepNorm (x - y)) * |Wb x y|))
    (hWb : ∀ x, (∑' y, Real.exp (aW * stepNorm (x - y)) * |Wb x y|) ≤ BW)
    (Y : Lattice) (T : Lattice × Lattice → ℝ)
    (hT : ∀ x y, |T (x, y)| ≤ E * Real.exp (-c * stepNorm (g.liftIndex x - Y)) *
      (C₁ * (Real.exp (aW * stepNorm (x - y)) * |Wb x y|) +
        C₂ * (gradCutWeight g.fine x * Real.exp (-(s / 2) * stepNorm (x - y))))) :
    |∑' p, T p| ≤ E * (C₁ * BW * (4 * latticeSum c * (g.L : ℝ) ^ 2) +
      C₂ * (∑' z : Lattice, Real.exp (-(s / 2) * stepNorm z)) *
        (64 * latticeSum c * (g.L : ℝ) ^ (3/2 : ℝ) * gradCutWeight g.coarse Y)) := by
  set S := ∑' z : Lattice, Real.exp (-(s / 2) * stepNorm z) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hexp (x : Lattice) :
      HasSum (fun y : Lattice => Real.exp (-(s / 2) * stepNorm (x - y))) S :=
    (Equiv.subLeft x).hasSum_iff.mpr
      (Pred.ShortestLift.summable_stepNorm_exp (half_pos hs)).hasSum
  let e (x : Lattice) := Real.exp (-c * stepNorm (g.liftIndex x - Y))
  let F (p : Lattice × Lattice) := E * e p.1 *
    (C₁ * (Real.exp (aW * stepNorm (p.1 - p.2)) * |Wb p.1 p.2|) +
      C₂ * (gradCutWeight g.fine p.1 * Real.exp (-(s / 2) * stepNorm (p.1 - p.2))))
  have he (x : Lattice) : 0 ≤ e x := (Real.exp_pos _).le
  have hF0 (p : Lattice × Lattice) : 0 ≤ F p := by
    have := (cutWeight_pos g.fine p.1).le
    have := he p.1
    positivity
  have hrow (x : Lattice) : HasSum (fun y => F (x, y))
      (E * e x * (C₁ * (∑' y, Real.exp (aW * stepNorm (x - y)) * |Wb x y|) +
        C₂ * (gradCutWeight g.fine x * S))) :=
    ((((hWs x).hasSum).mul_left C₁).add
      (((hexp x).mul_left (gradCutWeight g.fine x)).mul_left C₂)).mul_left (E * e x)
  have hrow_le (x : Lattice) : (∑' y, F (x, y)) ≤
      E * C₁ * BW * e x + E * C₂ * S * (e x * gradCutWeight g.fine x) := by
    rw [(hrow x).tsum_eq]
    have h1 := mul_le_mul_of_nonneg_left (hWb x) hC₁
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl)
      (mul_nonneg hE (he x))).trans_eq ?_
    ring
  have h1 := sum_index hg hc Y
  have h2 := sum_index_cut hg hc Y
  have hmaj : Summable (fun x => E * C₁ * BW * e x +
      E * C₂ * S * (e x * gradCutWeight g.fine x)) :=
    (h1.1.mul_left _).add (h2.1.mul_left _)
  have hout : Summable (fun x => ∑' y, F (x, y)) :=
    hmaj.of_nonneg_of_le (fun x => tsum_nonneg fun y => hF0 _) hrow_le
  have hF : Summable F :=
    (summable_prod_of_nonneg hF0).mpr ⟨fun x => (hrow x).summable, hout⟩
  have hbound : ‖∑' p, T p‖ ≤ ∑' p, F p :=
    tsum_of_norm_bounded hF.hasSum fun p => by
      rw [Real.norm_eq_abs]
      exact hT p.1 p.2
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  rw [hF.tsum_prod]
  refine (hout.tsum_le_tsum hrow_le hmaj).trans ?_
  rw [(h1.1.mul_left _).tsum_add (h2.1.mul_left _), tsum_mul_left, tsum_mul_left]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1.2 (by positivity))
    (mul_le_mul_of_nonneg_left h2.2 (by positivity))).trans_eq ?_
  ring

/-- The powers of `L` in the sum of the three terms. -/
private theorem power_count {L A₁ A₂ : ℝ} (hL : 1 ≤ L) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hbig : (2 * (A₁ + A₂)) ^ 4 ≤ L) :
    L⁻¹ ^ 2 * (A₁ * (Real.sqrt L)⁻¹ * L ^ 2 + A₂ * L ^ (-(1/4 : ℝ)) * L ^ (3/2 : ℝ)) ≤
      L ^ (-(1/4 : ℝ)) / 2 := by
  have hL0 : 0 < L := by linarith
  set t := L ^ (1/4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hL0 _
  have h4 : t ^ 4 = L := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have ht1 : 1 ≤ t := Real.one_le_rpow hL (by norm_num)
  have hq : L ^ (-(1/4 : ℝ)) = t⁻¹ := by rw [ht, Real.rpow_neg hL0.le]
  have hsq : Real.sqrt L = t ^ 2 := by
    rw [← h4, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h32 : L ^ (3/2 : ℝ) = t ^ 6 := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hL0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, hsq, ← h4]
    ring
  have hA : 2 * (A₁ + A₂) ≤ t := by
    refine (pow_le_pow_iff_left₀ (by positivity) ht0.le four_ne_zero).mp ?_
    rw [h4]
    exact hbig
  rw [hq, hsq, h32, ← h4]
  have he : (t ^ 4)⁻¹ ^ 2 * (A₁ * (t ^ 2)⁻¹ * (t ^ 4) ^ 2 + A₂ * t⁻¹ * t ^ 6) =
      (A₁ + A₂ * t⁻¹) * (t ^ 2)⁻¹ := by
    field_simp
  rw [he]
  have h1 : A₂ * t⁻¹ ≤ A₂ := mul_le_of_le_one_right hA₂ (inv_le_one_of_one_le₀ ht1)
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl h1) (by positivity)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h2 : t⁻¹ / 2 * t ^ 2 = t / 2 := by field_simp
  rw [h2]
  linarith

end SigmaModel.GradStripColumns

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Grad SigmaModel.GradStripColumns

/-- Replacement of both columns and of the incoming weights. P2:L3254–3277. -/
theorem GradStripColumns.proof : GradStripColumns.Stmt := by
  intro a B A D α rate aW BW Bp ha hB _ _ hα _ haW hBW hBp
  refine ⟨min (a / 8) (aW / 2), lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans_lt (by linarith), fun s hs hs₀ => ?_⟩
  have hsa : s ≤ a / 8 := hs₀.trans (min_le_left _ _)
  have hsW : s ≤ aW / 2 := hs₀.trans (min_le_right _ _)
  set F := columnConst α a B Bp with hFdef
  have hF : 0 ≤ F := by
    rw [hFdef]
    unfold columnConst
    positivity
  set C₁ := (F * B + (B + F) * F) * (2 + 16 / s ^ 2) * Real.exp (4 * s) with hC₁
  set C₂ := B ^ 2 * Real.exp (2 * s) with hC₂
  set K := latticeSum (a / 4) with hK
  set S := ∑' z : Lattice, Real.exp (-(s / 2) * stepNorm z) with hS
  have hK0 : 0 ≤ K := latticeSum_nonneg _
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set A₁ := C₁ * BW * (4 * K) with hA₁
  set A₂ := C₂ * S * (64 * K) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨max 2 (max ⌈2 * a / s⌉₊ ⌈(2 * (A₁ + A₂)) ^ 4⌉₊), le_max_left _ _, ?_⟩
  intro g gb φ Kn Kb C Cb W Wb hL hin Y Z
  obtain ⟨_, hside, hrem, _, hg, hgb, _, _, _, hcmp, _, hWbinv, _, _, hWb, hnear⟩ := hin
  have hLa : 2 * a / s ≤ g.L :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hL)
  have hLbig : (2 * (A₁ + A₂)) ^ 4 ≤ g.L :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hL)
  have h : Columns g gb φ C Cb α a B Bp :=
    ⟨hg.1, hgb.1, hside, hrem, hα, ha, hB, hBp, hg.2.2.2.2.2.2.1, hgb.2.2.2.2.2.2.1, hcmp⟩
  have hL1 : (1 : ℝ) ≤ g.L := by
    exact_mod_cast (show 1 ≤ g.L by have := hg.1.2.1; omega)
  have hL0 : (0 : ℝ) < g.L := by linarith
  -- the incoming weights of both grids are localised
  have hWbx (x y : Lattice) : |Wb x y| ≤ BW * Real.exp (-s * stepNorm (x - y)) := by
    have h1 : Real.exp (aW * stepNorm (x - y)) * |Wb x y| ≤ BW :=
      ((hWb x).1.le_tsum y fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans
        (hWb x).2
    have h2 : Real.exp (s * stepNorm (x - y)) * |Wb x y| ≤ BW :=
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (show s ≤ aW by linarith) (Nat.cast_nonneg _))) (abs_nonneg _)).trans h1
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h2
  have hWx (x y : Lattice) : |W x y| ≤ (BW + 1) * Real.exp (-s * stepNorm (x - y)) := by
    have h1 : (g.L : ℝ) ^ (-(1/4 : ℝ)) * gradCutWeight g.fine x ≤ 1 :=
      (mul_le_of_le_one_left (cutWeight_pos _ _).le
        (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))).trans (cutWeight_le_one _ _)
    have h2 := (hnear x y).trans (mul_le_of_le_one_left (Real.exp_pos _).le h1)
    have h3 := abs_add_le (W x y - Wb x y) (Wb x y)
    rw [sub_add_cancel] at h3
    linarith [hWbx x y]
  have hs1 := GradIrregularWeights.summable_push_terms g h.legal ha hs (g.liftP φ C) W
    h.column_le hWx Y Z
  have hs2 := GradIrregularWeights.summable_push_terms gb h.legalb ha hs (gb.liftP φ Cb) Wb
    h.columnb_le hWbx Y Z
  -- both columns of the reference product are placed at the block `Y`
  let v : Lattice × Lattice := (shift g Y, shift g Y)
  let Q (p : Lattice × Lattice) : ℝ :=
    gb.liftP φ Cb (p.1 - shift g Y) Y * Wb p.1 p.2 * gb.liftP φ Cb (p.2 - shift g Y) Z
  have hQ : Q = (fun p : Lattice × Lattice =>
      gb.liftP φ Cb p.1 Y * Wb p.1 p.2 * gb.liftP φ Cb p.2 Z) ∘ Equiv.subRight v := by
    funext p
    have h1 : Wb p.1 p.2 = Wb (p.1 - shift g Y) (p.2 - shift g Y) := by
      have := hWbinv (p.1 - shift g Y) (p.2 - shift g Y) (shift g Y)
      rwa [sub_add_cancel, sub_add_cancel] at this
    simp only [Q, h1]
    rfl
  have hQs : Summable Q := hQ ▸ (Equiv.subRight v).summable_iff.mpr hs2
  have hQt : (∑' p, Q p) =
      ∑' p : Lattice × Lattice, gb.liftP φ Cb p.1 Y * Wb p.1 p.2 * gb.liftP φ Cb p.2 Z := by
    rw [hQ]
    exact (Equiv.subRight v).tsum_eq (fun p : Lattice × Lattice =>
      gb.liftP φ Cb p.1 Y * Wb p.1 p.2 * gb.liftP φ Cb p.2 Z)
  have hdiff : planeWeightPush g.L (g.liftP φ C) W Y Z -
      planeWeightPush g.L (gb.liftP φ Cb) Wb Y Z = (g.L : ℝ)⁻¹ ^ 2 *
        ∑' p : Lattice × Lattice,
          (g.liftP φ C p.1 Y * W p.1 p.2 * g.liftP φ C p.2 Z - Q p) := by
    unfold planeWeightPush
    rw [GradIrregularWeights.kerMul_two_sided _ _ _ _ hs1,
      GradIrregularWeights.kerMul_two_sided _ _ _ _ hs2, ← hQt, ← mul_sub,
      hs1.tsum_sub hQs]
  set ψ := gradCutWeight g.coarse Y with hψ
  have hψ0 : 0 < ψ := cutWeight_pos _ _
  set E := Real.exp (-s * stepNorm (Y - Z)) with hE
  have hsum := pair_sum (g := g) h.legal (c := a / 4) (s := s) (aW := aW) (BW := BW)
    (E := E) (C₁ := C₁ * (Real.sqrt g.L)⁻¹ * ψ) (C₂ := C₂ * (g.L : ℝ) ^ (-(1/4 : ℝ)))
    (by positivity) hs (Real.exp_pos _).le (by positivity) (by positivity) hBW.le
    (fun x => (hWb x).1) (fun x => (hWb x).2) Y
    (fun p => g.liftP φ C p.1 Y * W p.1 p.2 * g.liftP φ C p.2 Z - Q p)
    (fun x y => pair_le h hs hsa hsW hLa hnear Y Z x y)
  rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
  rw [← hK, ← hS, ← hψ]
  have hp := power_count hL1 hA₁0 hA₂0 hLbig
  have he : (g.L : ℝ)⁻¹ ^ 2 * (E * (C₁ * (Real.sqrt g.L)⁻¹ * ψ * BW * (4 * K * (g.L : ℝ) ^ 2) +
      C₂ * (g.L : ℝ) ^ (-(1/4 : ℝ)) * S * (64 * K * (g.L : ℝ) ^ (3/2 : ℝ) * ψ))) =
      E * ψ * ((g.L : ℝ)⁻¹ ^ 2 * (A₁ * (Real.sqrt g.L)⁻¹ * (g.L : ℝ) ^ 2 +
        A₂ * (g.L : ℝ) ^ (-(1/4 : ℝ)) * (g.L : ℝ) ^ (3/2 : ℝ))) := by
    rw [hA₁, hA₂]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hp (mul_nonneg (Real.exp_pos _).le hψ0.le)).trans_eq ?_
  ring

end SigmaModel

end
