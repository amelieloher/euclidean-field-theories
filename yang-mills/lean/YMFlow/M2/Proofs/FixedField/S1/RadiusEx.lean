module

public import YMFlow.M2.Proofs.FixedField.S1.Radius

/-!
# l.fixedfield, Step 1: every torus has a radius `δ` and a constant `C`
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.Taylor (Fphi_contDiffAt)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem exists_logJ_bound (H : HaarChart N) : ∃ CJ : ℝ, ∀ x : Lie N, ‖x‖ ≤ H.r / 4 →
    |Real.log (H.J x / H.J 0)| ≤ CJ := by
  have hsub : closedBall (0 : Lie N) (H.r / 4) ⊆ ball 0 H.r :=
    closedBall_subset_ball (by linarith [H.r_pos])
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
  have hc : ContinuousOn (fun x => Real.log (H.J x / H.J 0)) (closedBall (0 : Lie N) (H.r / 4)) := by
    refine ContinuousOn.log ((H.J_smooth.continuousOn.mono hsub).div_const _) fun x hx => ?_
    exact (div_pos (H.J_pos x (hsub hx)) hJ0).ne'
  obtain ⟨CJ, hCJ⟩ := (isCompact_closedBall (0 : Lie N) (H.r / 4)).exists_bound_of_continuousOn hc
  exact ⟨CJ, fun x hx => by
    simpa [Real.norm_eq_abs] using hCJ x (by simpa [mem_closedBall, dist_zero_right] using hx)⟩

theorem exists_rad (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (H : HaarChart N) : ∃ δ C : ℝ, Rad K W Lc H δ C := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨δ1, hδ1, h1⟩ := ball_of_eventually ((eventually_good
    (contDiffAt_Bch (N := N) (ι := Link (Torus (K.fineSide Lc))) 7)).and eventually_expSU_Bch)
  obtain ⟨δ2, hδ2, h2⟩ := ball_of_eventually ((Fphi_contDiffAt K (W 0) Lc 6).eventually (by simp))
  obtain ⟨δ3, hδ3, h3⟩ := ball_of_eventually (eventually_all.2 fun h : Fin (q + 1) =>
    eventually_good (psiW_contDiffAt (W h).toLocalTerms (K.fineSide Lc) 7))
  obtain ⟨δ4, hδ4, h4⟩ := ball_of_eventually (eventually_expSU_inj (N := N))
  obtain ⟨δ5, hδ5, h5⟩ := exists_log_small hN one_pos
  obtain ⟨CJ, hCJ⟩ := exists_logJ_bound H
  set Cψ := ∑ h : Fin (q + 1), (‖psiW (W h).toLocalTerms (0 : Fld K Lc)‖ +
    ‖fderiv ℝ (psiW (W h).toLocalTerms) (0 : Fld K Lc)‖ + 1) with hCψ
  have hψ : ∀ h : Fin (q + 1), ‖psiW (W h).toLocalTerms (0 : Fld K Lc)‖ +
      ‖fderiv ℝ (psiW (W h).toLocalTerms) (0 : Fld K Lc)‖ + 1 ≤ Cψ := fun h =>
    Finset.single_le_sum (f := fun h : Fin (q + 1) => ‖psiW (W h).toLocalTerms (0 : Fld K Lc)‖ +
      ‖fderiv ℝ (psiW (W h).toLocalTerms) (0 : Fld K Lc)‖ + 1)
      (fun h _ => by positivity) (Finset.mem_univ h)
  have hCψ0 : 0 ≤ Cψ := Finset.sum_nonneg fun h _ => by positivity
  set CB := ‖fderiv ℝ (Bch (N := N) (ι := Link (Torus (K.fineSide Lc)))) 0‖ + 1
  set C := 1 + CB + Cψ + |CJ|
  have hpN : 0 < Real.pi / N := by have := Real.pi_pos; positivity
  set δ := min (min (δ1 / 2) (δ2 / 2)) (min (δ3 / 2) (min δ4 (min δ5 (min (Real.pi / N) (H.r / 4)))))
  have hδ : 0 < δ := by
    have := H.r_pos
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (lt_min hδ4
      (lt_min hδ5 (lt_min hpN (by positivity)))))
  have d1' : δ ≤ δ1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2' : δ ≤ δ2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3' : δ ≤ δ3 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d1 : 2 * δ ≤ δ1 := by linarith
  have d2 : 2 * δ ≤ δ2 := by linarith
  have d3 : 2 * δ ≤ δ3 := by linarith
  have d0 : δ ≤ min δ4 (min δ5 (min (Real.pi / N) (H.r / 4))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have d4 : δ ≤ δ4 := d0.trans (min_le_left _ _)
  have d5 : δ ≤ δ5 := d0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d6 : δ ≤ Real.pi / N := d0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have d7 : δ ≤ H.r / 4 := d0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCB : CB ≤ C := by simp only [C]; linarith [abs_nonneg CJ]
  have hCψC : Cψ ≤ C := by simp only [C]; linarith [abs_nonneg CJ, norm_nonneg (fderiv ℝ (Bch (N := N) (ι := Link (Torus (K.fineSide Lc)))) 0)]
  refine ⟨δ, C, ⟨hδ, ?_, d6, by linarith [H.r_pos], fun p hp => (h1 p (hp.trans d1)).1.1,
    fun p hp => (h1 p (hp.trans d1)).2, fun p hp => ((h1 p (hp.trans d1)).1.2.2.le).trans hCB,
    fun x y hx hy => h4 (x, y) (by rw [Prod.norm_def]; exact max_le (hx.trans d4) (hy.trans d4)),
    fun V hV => ⟨(h5 V (hV.trans d5)).1, (h5 V (hV.trans d5)).2.2⟩,
    fun w hw => h2 w (hw.trans d2), fun h A hA => (h3 A (hA.trans d3) h).1, fun h A hA => ?_,
    fun x hx => (hCJ x (hx.trans d7)).trans (by simp only [C]; linarith [le_abs_self CJ, norm_nonneg (fderiv ℝ (Bch (N := N) (ι := Link (Torus (K.fineSide Lc)))) 0)])⟩⟩
  · simp only [C]; linarith [abs_nonneg CJ, norm_nonneg (fderiv ℝ (Bch (N := N) (ι := Link (Torus (K.fineSide Lc)))) 0)]
  · obtain ⟨-, hA1, hA2⟩ := h3 A (hA.trans d3) h
    have := hψ h
    refine ⟨?_, ?_⟩
    · rw [← Real.norm_eq_abs]
      linarith [norm_nonneg (fderiv ℝ (psiW (W h).toLocalTerms) (0 : Fld K Lc))]
    · linarith [norm_nonneg (psiW (W h).toLocalTerms (0 : Fld K Lc))]

end YMFlow.M2.Proofs.FixedField.S1
