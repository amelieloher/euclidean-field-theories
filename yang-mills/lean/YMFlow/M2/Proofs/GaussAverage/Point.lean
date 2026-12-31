module

public import YMFlow.M2.Proofs.GaussAverage.Every
import YMFlow.Lib.SUChart.SUChart04

/-!
# l.gaussaverage, helper: the pointwise bound at one field (09:38)

At a field `F` and a tuple `(e₁, es)`: if every link of `es` is within distance `R` of `e₁` and `|F| ≤ Λ` on
the ball of radius `R` around `e₁`, the derivative of `𝓡` is that at the field `F` cut off outside the ball
(at most `G`, the bound of the norm at the fields `|·| ≤ Λ`) up to the far terms (`2E(R)`); if `|F| > Λ`
somewhere in the ball it is at most `E(0)`; if a link of `es` is at distance `ρ ≥ R`, at most `E(ρ)`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The field `F` cut off outside the ball of radius `R` around `e₁`. -/
@[expose] def trunc (e₁ : Link ℤ) (R : ℕ) (F : Field ℤ (Lie N)) : Field ℤ (Lie N) :=
  fun f => if ldist e₁ f < R then F f else 0

/-- The bad fields: `|F_f| > Λ` at some link `f` of the ball of radius `R` around `e₁`. -/
@[expose] def badSet (e₁ : Link ℤ) (R : ℕ) (Λ : ℝ) : Set (Field ℤ (Lie N)) :=
  {F | ∃ f, ldist e₁ f < R ∧ Λ < ‖F f‖}

/-- The deterministic part of the bound. -/
@[expose] def alphaB (G : ℝ≥0∞) (c C β : ℝ) (R : ℕ) (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ) :
    ℝ≥0∞ :=
  if rho e₁ es < R then G + 2 * ENNReal.ofReal (Eb c C β R)
  else ENNReal.ofReal (Eb c C β (rho e₁ es))

/-- The part of the bound on the bad event. -/
@[expose] def betaB (c C β : ℝ) (R : ℕ) (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ) : ℝ≥0∞ :=
  if rho e₁ es < R then ENNReal.ofReal (Eb c C β 0) else 0

variable {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}

/-- A term which depends on no link at distance `≥ R` has the same derivatives at `F` and at its cut-off. -/
theorem dirDeriv_trunc {i : ι} {S : Finset (Link ℤ)}
    (hS : ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {e₁ : Link ℤ} {R : ℕ} (hi : i ∉ farSet r e₁ R) (F : Field ℤ (Lie N)) {l : ℕ}
    (E : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    dirDeriv (r i) F E Xs = dirDeriv (r i) (trunc e₁ R F) E Xs := by
  have hU : ∀ e, e ∉ {f : Link ℤ | ldist e₁ f < R} → ¬ DependsOnLink (r i) e := by
    intro e he hd
    simp only [Set.mem_setOf_eq, not_lt] at he
    exact hi ⟨e, hd, by exact_mod_cast he⟩
  refine dirDeriv_congr_of_dep (dep_of_finite hS hU) (fun e he => ?_) E Xs
  simp only [Set.mem_setOf_eq] at he
  simp [trunc, he]

/-- **The pointwise bound** at one field. -/
theorem point_bound (hev : EveryFieldFam c C β r)
    (hdep : ∀ i, ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → r i B = r i B')
    {j : ℕ} (hj : j < 6) {Λ : ℝ} (hΛ : 0 ≤ Λ) {G : ℝ≥0∞} (e₁ : Link ℤ)
    (hgood : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Λ) → ∀ es : Fin j → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) B (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤ G)
    (R : ℕ) (F : Field ℤ (Lie N)) (es : Fin j → Link ℤ) :
    coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) F (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤
      alphaB G c C β R e₁ es + (badSet e₁ R Λ).indicator (fun _ => betaB c C β R e₁ es) F := by
  set E : Fin (j + 1) → Link ℤ := Fin.cons e₁ es
  have hall : coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) F E Xs) ≤ ∑' i, dirDerivSup (r i) F E :=
    coordDerivMax_tsum_le r F E
  by_cases hρ : rho e₁ es < R
  · by_cases hb : F ∈ badSet e₁ R Λ
    · rw [Set.indicator_of_mem hb, betaB, if_pos hρ]
      exact (hall.trans (tsum_sup_le hev hj F e₁ es le_rfl (Nat.cast_nonneg _))).trans le_add_self
    · rw [Set.indicator_of_notMem hb, add_zero, alphaB, if_pos hρ]
      simp only [badSet, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hb
      set T := trunc e₁ R F
      have hT : ∀ f, ‖T f‖ ≤ Λ := fun f => by
        simp only [T, trunc]; split_ifs with h
        · exact hb f h
        · simpa using hΛ
      have hfar1 := tsum_far_le hev hj F e₁ es (R := R) (Nat.cast_nonneg _)
      have hfar2 := tsum_far_le hev hj T e₁ es (R := R) (Nat.cast_nonneg _)
      refine iSup_le fun as => ?_
      set Xs : Fin (j + 1) → Lie N := fun k => lieBasis N (as k)
      have hX : ∀ k, ‖Xs k‖ ≤ 1 := fun k => (Lib.SUChart.norm_lieBasis _).le
      set x := fun i => dirDeriv (r i) F E Xs
      set y := fun i => dirDeriv (r i) T E Xs
      have hx : Summable x := (summable_abs hev hj F E Xs).of_abs
      have hy : Summable y := (summable_abs hev hj T E Xs).of_abs
      have hxy : ∀ i, ‖x i - y i‖ₑ ≤ (farSet r e₁ R).indicator
          (fun i => dirDerivSup (r i) F E + dirDerivSup (r i) T E) i := by
        intro i
        by_cases hi : i ∈ farSet r e₁ R
        · rw [Set.indicator_of_mem hi]
          exact (enorm_sub_le).trans (add_le_add (enorm_le_dirDerivSup _ _ _ hX)
            (enorm_le_dirDerivSup _ _ _ hX))
        · obtain ⟨S, hS⟩ := hdep i
          rw [Set.indicator_of_notMem hi, show x i = y i from dirDeriv_trunc hS hi F E Xs, sub_self]
          simp
      have hsplit : ∑' i, x i = ∑' i, y i + ∑' i, (x i - y i) := by
        rw [hx.tsum_sub hy]; ring
      rw [← enorm_eq_nnnorm]
      change ‖∑' i, x i‖ₑ ≤ _
      rw [hsplit]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (le_iSup (fun as : Fin (j + 1) → LieIdx N =>
          (‖∑' i, dirDeriv (r i) T E (fun k => lieBasis N (as k))‖₊ : ℝ≥0∞)) as).trans (hgood T hT es)
      · calc ‖∑' i, (x i - y i)‖ₑ ≤ ∑' i, ‖x i - y i‖ₑ := enorm_tsum_le_tsum_enorm
          _ ≤ ∑' i, (farSet r e₁ R).indicator (fun i => dirDerivSup (r i) F E + dirDerivSup (r i) T E) i :=
              ENNReal.tsum_le_tsum hxy
          _ = ∑' i, (farSet r e₁ R).indicator (fun i => dirDerivSup (r i) F E) i +
              ∑' i, (farSet r e₁ R).indicator (fun i => dirDerivSup (r i) T E) i := by
              rw [← ENNReal.tsum_add]
              refine tsum_congr fun i => ?_
              by_cases hi : i ∈ farSet r e₁ R
              · simp [Set.indicator_of_mem hi]
              · simp [Set.indicator_of_notMem hi]
          _ ≤ _ := by rw [two_mul]; exact add_le_add hfar1 hfar2
  · rw [alphaB, if_neg hρ, betaB, if_neg hρ, Set.indicator_zero]
    simp only [add_zero]
    exact hall.trans (tsum_sup_le hev hj F e₁ es (Nat.cast_nonneg _) le_rfl)

end YMFlow.M2.Proofs.GaussAverage
