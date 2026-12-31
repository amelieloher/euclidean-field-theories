module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.Taylor.Final6

public section

namespace YMFlow.M1.Taylor

/-- Statement 6.5 (Taylor bound for `Y^s`): `Y^s - Y_0 = act - haar + Σ_f lik_f` (`Ys_sub_Y0`); the action term
is bounded by `act_bound` (Statements 2.16, 2.19, 6.3, 6.4(d)), the Haar term by the chart bounds of Fact 2.5(c),
the likelihood terms by `likFun_bounds` (smoothness of `q_i`, Fact 2.6(d)) and by the locality of `q_i` (at most
`4 |XB|` coarse links see a fine link; a term depends on `B_f` only). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧ _root_.YMFlow.Facts.Haar.ChartStmt N) → (_root_.YMFlow.Facts.Calc.DiagStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧ _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N) → (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Normal.Stmt N ε K) → (_root_.YMFlow.DerivNorm.Stmt N) → (_root_.YMFlow.PerRule.Stmt N) → (_root_.YMFlow.Data.Stmt N ε K) → _root_.YMFlow.Taylor.Stmt N ε K := by
  intro N ε K _hHaar hCalc hSU hNormal hDN hPR hData H
  obtain ⟨-, hED, hEB, -⟩ := hCalc
  obtain ⟨Ca, hCa0, hAct⟩ := act_data hData.2.2.2.1 hPR hDN hNormal
  obtain ⟨Cf, hCf0, hFine⟩ := lik_fine_sum (K := K) hSU hEB
  obtain ⟨C1, hC10, hCo1⟩ := lik_coarse_one (K := K) hSU hEB
  obtain ⟨C2, hC20, hCo2⟩ := lik_coarse_two (K := K) hSU hEB
  obtain ⟨cJ, CH, hcJ, hCH⟩ := H.bounds
  have hCH0 : 0 ≤ CH := by
    have h0 := (hCH 0 (by rw [norm_zero]; linarith [H.r_pos])).2
    exact le_trans (ContinuousLinearMap.opNorm_nonneg _) h0
  have hr4 : 0 < H.r / 4 := by linarith [H.r_pos]
  refine ⟨min 1 (min (H.r / 4) (K.δ₀ / 8)), Ca + CH + Cf + C1 + C2,
    lt_min one_pos (lt_min hr4 (by linarith [K.δ₀_pos])), min_le_left _ _, ?_⟩
  intro F m hm1 r s hr hs hsc A B hAt hA hB
  have hr0 : 0 < r := by linarith
  have hsr : s * r ≤ min 1 (min (H.r / 4) (K.δ₀ / 8)) := by
    rw [le_div_iff₀ hr0] at hsc; exact hsc
  have hsr1 : s * r ≤ 1 := hsr.trans (min_le_left _ _)
  have hsrH : s * r ≤ H.r / 4 := hsr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsrδ : s * r ≤ K.δ₀ / 8 := hsr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs1 : s ≤ 1 := by nlinarith
  have hsA : ∀ e, ‖s • A e‖ ≤ s * r := fun e => by
    rw [norm_smul, Real.norm_of_nonneg hs.le]; exact mul_le_mul_of_nonneg_left (hA e) hs.le
  have hH : ∀ e, ‖s • A e‖ < H.r := fun e => (hsA e).trans_lt (by linarith [H.r_pos])
  obtain ⟨hW, hw3, hsym, hbd⟩ := hAct F m hm1.prev s hs hs1
  have hYD := Ys_sub_Y0_eq hSU hED hEB F m hm1 H hs.ne' hW
  have hside := F.side_succ hm1
  have hΦ : ContDiffAt ℝ 2 (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      F.Ys m hm1 H s p.1 p.2) (A, B) := by
    have h1 := (Dfull_contDiffAt (Kc := F.Kt m hm1.prev) hSU hEB H hr hs hsrδ hw3 A B hA hB hH).add
      (Y0_contDiff F m hm1 (n := 2)).contDiffAt (x := (A, B))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    have := hYD p.1 p.2
    linarith
  refine ⟨⟨hs, hAt, hH⟩, ?_, ?_, ?_⟩
  · intro k es Xs
    have hΦ1 : ContDiffAt ℝ 1 (fun p : Field (Torus (F.side m)) (Lie N) ×
        Field (Torus (F.side (m + 1))) (Lie N) => F.Ys m hm1 H s p.1 p.2) (A, B) :=
      hΦ.of_le (by norm_num)
    have hF : ContDiffAt ℝ 1 (fun A' => F.Ys m hm1 H s A' B) A :=
      ContDiffAt.comp (g := fun p : Field (Torus (F.side m)) (Lie N) ×
          Field (Torus (F.side (m + 1))) (Lie N) => F.Ys m hm1 H s p.1 p.2)
        (f := fun A' : Field (Torus (F.side m)) (Lie N) => (A', B)) A hΦ1
        (contDiff_id.prodMk contDiff_const).contDiffAt
    exact slice_contDiffAt (fun i => (es i).1) Xs hF
  · intro k es Xs
    have hF : ContDiffAt ℝ 2 (fun B' => F.Ys m hm1 H s A B') B :=
      ContDiffAt.comp (g := fun p : Field (Torus (F.side m)) (Lie N) ×
          Field (Torus (F.side (m + 1))) (Lie N) => F.Ys m hm1 H s p.1 p.2)
        (f := fun B' : Field (Torus (F.side (m + 1))) (Lie N) => (A, B')) B hΦ
        (contDiff_const.prodMk contDiff_id).contDiffAt
    exact slice_contDiffAt es Xs hF
  · intro e _ f f' X X' hX hX'
    have hr2 : 0 ≤ s * r ^ 2 := by positivity
    -- the fine direction
    have e1 : (fun A' => F.Ys m hm1 H s A' B - F.Y0 m hm1 A' B) =
        fun A' => Dfull K (F.Wterm m hm1.prev) (F.Kt m hm1.prev) H (F.side m) (F.side (m + 1)) s (A', B) :=
      funext fun A' => hYD A' B
    have e2 : (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') =
        fun B' => Dfull K (F.Wterm m hm1.prev) (F.Kt m hm1.prev) H (F.side m) (F.side (m + 1)) s (A, B') :=
      funext fun B' => hYD A B'
    have T1 : |dirDeriv (fun A' => F.Ys m hm1 H s A' B - F.Y0 m hm1 A' B) A ![e] ![X]| ≤
        (Ca + CH + Cf) * s * r ^ 2 := by
      rw [e1, Dfull_fine hSU hEB H hr hs hsrδ hw3 hsym A B hA hB hH e X]
      have a1 := hbd A r hA e X hX
      have a2 := dirDeriv_haarF H K.b hs A (fun e => (hsA e).trans (by linarith)) (fun x hx => (hCH x hx).2) e X
      have a3 := hFine _ _ hside r s hr hs hsrδ A B hA hB e X hX
      have a4 : CH * (s * ‖X‖) ≤ CH * s * r ^ 2 := by
        have : s * ‖X‖ ≤ s * r ^ 2 := mul_le_mul_of_nonneg_left (hX.trans (by nlinarith)) hs.le
        nlinarith [mul_le_mul_of_nonneg_left this hCH0]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_sub _ _ |>.trans (add_le_add a1 (a2.trans a4))) a3).trans (le_of_eq ?_)
      ring
    have T2 : |dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![f] ![X]| ≤
        C1 * s * r ^ 2 := by
      rw [e2, Dfull_coarse hSU hEB H hr hs hsrδ A B hA hB (j := 1) one_ne_zero (by norm_num) ![f] ![X]]
      exact hCo1 _ _ r s hr hs hsrδ A B hA hB f X hX
    have T3 : |dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![f, f'] ![X, X']| ≤
        C2 * s * r ^ 2 := by
      rw [e2, Dfull_coarse hSU hEB H hr hs hsrδ A B hA hB (j := 2) (by norm_num) (by norm_num) ![f, f'] ![X, X']]
      exact hCo2 _ _ r s hr hs hsrδ A B hA hB f f' X X' hX hX'
    calc _ ≤ (Ca + CH + Cf) * s * r ^ 2 + C1 * s * r ^ 2 + C2 * s * r ^ 2 := by linarith
      _ = _ := by ring

end YMFlow.M1.Taylor
