module

public import SigmaModel.Proofs.Mob.RadialReduction.ShortInterval

/-! L5188–L5191. The logarithmic reference interval and its uniform strength bounds. -/

public section

namespace SigmaModel.MobRadialReduction

theorem interval_data {n L N i c : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {M M₀ β blog Bmin : ℝ}
    (hM : 2 < M) (hM₀ : 0 ≤ M₀) (hmin : 1 < Bmin) (hexp : Real.exp 1 ≤ Bmin)
    (hlog : blog ≤ Bmin) (b B : ℕ → ℝ)
    (hsc : ∀ u ≤ N, IsRemaining n β ((L:ℝ)^u) (B u) ∧ |b u-B u| ≤ M₀)
    (hj : i+c ≤ N) (hBj : Bmin ≤ B (i+c))
    (hcompare : ∀ b ≥ blog, ∀ (i u : ℕ) (β B B' : ℝ),
      IsRemaining n β ((L:ℝ)^i) b → IsRemaining n β ((L:ℝ)^u) B →
      1 ≤ B → |B'-B| ≤ M₀ →
      ((i-u:ℕ):ℝ)+((u-i:ℕ):ℝ) ≤ ((M+3)/Real.log L+1+c)*Real.log b →
      b/2 ≤ B' ∧ B' ≤ 2*b) :
    let bstar := B i
    let l := i-⌈(M+3)*Real.log bstar/Real.log L⌉₊
    let j := i+c
    Bmin ≤ bstar ∧ 1 < bstar ∧ l ≤ i ∧
    (l = 0 ∨ bstar^(M+3) ≤ (L:ℝ)^(i-l)) ∧
    (∀ u ≤ j, Bmin ≤ B u) ∧
    (∀ u, l ≤ u → u ≤ j → bstar/2 ≤ b u ∧ b u ≤ 2*bstar) ∧
    (∀ u, l ≤ u → u ≤ j → bstar/2 ≤ B u ∧ B u ≤ 2*bstar) ∧
    ((i-l:ℕ):ℝ)+c ≤ ((M+3)/Real.log L+1+c)*Real.log bstar := by
  intro bstar l j
  have hBabove (u : ℕ) (hu : u ≤ j) : Bmin ≤ B u := hBj.trans
    (SpinPredictionBounds.remaining_anti hn hL (hsc u (hu.trans hj)).1 (hsc j hj).1 hu)
  have hbstar : Bmin ≤ bstar := hBabove i (by dsimp [j]; omega)
  have hb₁ := hmin.trans_le hbstar
  have hiN : i ≤ N := by omega
  obtain ⟨hli,hdepth,hpow⟩ := reference_depth hL hb₁ (by linarith only [hM] : 0 < M+3) i
  have hlogb : 1 ≤ Real.log bstar := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hexp.trans hbstar)
  refine ⟨hbstar,hb₁,hli,hpow,hBabove,?_,?_,?_⟩
  · intro u hlu huj
    have hdist := reference_interval_distance (i := i) (shift := c) hL
      (by linarith only [hM] : 0 ≤ M+3) hlogb u hlu huj
    exact hcompare bstar (hlog.trans hbstar) i u β (B u) (b u) (hsc i hiN).1
      (hsc u (huj.trans hj)).1 (hmin.le.trans (hBabove u huj))
      (hsc u (huj.trans hj)).2 hdist
  · intro u hlu huj
    have hdist := reference_interval_distance (i := i) (shift := c) hL
      (by linarith only [hM] : 0 ≤ M+3) hlogb u hlu huj
    exact hcompare bstar (hlog.trans hbstar) i u β (B u) (B u) (hsc i hiN).1
      (hsc u (huj.trans hj)).1 (hmin.le.trans (hBabove u huj))
      (by simpa only [sub_self,abs_zero] using hM₀) hdist
  · have hdepth' : ((i-l:ℕ):ℝ) ≤ (M+3)*Real.log bstar/Real.log L+1 := hdepth
    calc
      _ ≤ (M+3)*Real.log bstar/Real.log L+1+c := by linarith only [hdepth']
      _ ≤ _ := by
        rw [mul_comm (M+3) (Real.log bstar),mul_div_assoc]
        nlinarith only [hlogb,mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (sub_nonneg.mpr hlogb)]

end SigmaModel.MobRadialReduction
