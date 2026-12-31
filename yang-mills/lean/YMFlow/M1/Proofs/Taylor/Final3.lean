module

public import YMFlow.M1.Proofs.Taylor.Final2

/-!
# The likelihood sum in coarse directions (for Statement 6.5)

A term of the likelihood sum depends on `B'` through `B'_f` only: the first derivative in the direction
`f` and the second derivatives in the directions `f, f'` involve the term of `f` only (`f = f'`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem likB_contDiffAt {j : ℕ} (L : ℕ+) (z : Pt ℤ) (i : Dir) (s : ℝ) (A : Field (Torus L) (Lie N))
    {R : Type} [CommRing R] [DecidableEq R] [Fintype (Link R)] (B : Field R (Lie N)) (f : Link R)
    (hg : ContDiffAt ℝ j (likFun K i s) (Tf K L z (A, B f))) :
    ContDiffAt ℝ j (fun B' : Field R (Lie N) => likFun K i s (Tf K L z (A, B' f))) B := by
  have e : (fun B' : Field R (Lie N) => likFun K i s (Tf K L z (A, B' f))) =
      fun B' => likFun K i s (Tf K L z (A, 0) + MBf K L z f B') := by
    funext B'; rw [MBf_apply, ← Tf_split_B]
  rw [e]
  have h1 : ContDiffAt ℝ j (likFun K i s) (Tf K L z (A, 0) + MBf K L z f B) := by
    rw [MBf_apply, ← Tf_split_B]; exact hg
  exact ContDiffAt.comp (g := likFun K i s) (f := fun B' : Field R (Lie N) => Tf K L z (A, 0) + MBf K L z f B')
    B h1 (contDiffAt_const.add (MBf K L z f).contDiff.contDiffAt)

theorem atLink_apply_ne {R : Type} [DecidableEq R] {f f' : Link R} (h : f' ≠ f) (X : Lie N) :
    atLink f X f' = 0 := by simp [atLink, h]

theorem Tf_zero_zero (L : ℕ+) (z : Pt ℤ) : Tf K L z (0, (0 : Lie N)) = 0 := by
  have : ((0 : Field (Torus L) (Lie N)), (0 : Lie N)) = 0 := rfl
  rw [this, map_zero]

/-- The data of a likelihood term at `(A, B f)`: smoothness and the bounds. -/
theorem lik_term_data (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N) {Lc L : ℕ+} {r s : ℝ}
    (hr : 1 ≤ r) (hs : 0 < s) (A : Field (Torus L) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, ‖A e‖ ≤ r) (hB : ∀ f, ‖B f‖ ≤ r) (f : Link (Torus Lc)) (hsr : s * r ≤ K.δ₀ / 8) :
    ‖Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)‖ ≤ r ∧
      ContDiffAt ℝ 2 (likFun K f.2 s) (Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)) := by
  have hr0 : 0 ≤ r := by linarith
  have hw : ‖Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)‖ ≤ r := norm_Tf_pair_le _ hA (hB f) hr0
  refine ⟨hw, likFun_contDiffAt hSU hEB f.2 s ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  have := mul_le_mul_of_nonneg_left hw hs.le
  linarith [K.δ₀_pos]

theorem lik_coarse_one (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Lc L : ℕ+) (r s : ℝ), 1 ≤ r → 0 < s → s * r ≤ K.δ₀ / 8 →
      ∀ (A : Field (Torus L) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      ∀ (f : Link (Torus Lc)) (X : Lie N), ‖X‖ ≤ 1 →
      |dirDeriv (fun B' : Field (Torus Lc) (Lie N) => ∑ f'' : Link (Torus Lc), likFun K f''.2 s
          (Tf K L (coarseZ K.b (liftPt f''.1)) (A, B' f''))) B ![f] ![X]| ≤ C * s * r ^ 2 := by
  classical
  obtain ⟨Cl, hCl0, hCl⟩ := likFun_bounds (K := K) hSU hEB
  refine ⟨Cl, hCl0, ?_⟩
  intro Lc L r s hr hs hsr A B hA hB f X hX
  have hd : ∀ f'' : Link (Torus Lc), ContDiffAt ℝ 1 (fun B' : Field (Torus Lc) (Lie N) => likFun K f''.2 s
      (Tf K L (coarseZ K.b (liftPt f''.1)) (A, B' f''))) B := fun f'' =>
    likB_contDiffAt L _ f''.2 s A B f''
      ((lik_term_data hSU hEB hr hs A B hA hB f'' hsr).2.of_le (by exact_mod_cast (by norm_num : (1:ℕ) ≤ 2)))
  rw [dirDeriv_sum Finset.univ _ B ![f] ![X] (fun f'' _ => by simpa using hd f'')]
  rw [Finset.sum_eq_single f]
  · obtain ⟨hw, hc⟩ := lik_term_data hSU hEB hr hs A B hA hB f hsr
    rw [dirDeriv_likB L _ f.2 s A B f ![f] ![X] (hc.of_le (by norm_num))]
    have e1 : (fun k : Fin 1 => Tf K L (coarseZ K.b (liftPt f.1)) (0, atLink (![f] k) (![X] k) f)) =
        ![Tf K L (coarseZ K.b (liftPt f.1)) (0, atLink f X f)] := by
      funext k; fin_cases k; rfl
    rw [e1]
    exact (hCl f.2 s r _ hs hr hw hsr).1 _ (norm_Tf_B_le L _ f f hX)
  · intro f'' _ hne
    obtain ⟨hw, hc⟩ := lik_term_data hSU hEB hr hs A B hA hB f'' hsr
    rw [dirDeriv_likB L _ f''.2 s A B f'' ![f] ![X] (hc.of_le (by norm_num))]
    have e1 : (fun k : Fin 1 => Tf K L (coarseZ K.b (liftPt f''.1)) (0, atLink (![f] k) (![X] k) f'')) =
        fun _ => (0 : Wp K) := by
      funext k; fin_cases k
      simp [atLink_apply_ne hne, Tf_zero_zero]
    rw [e1]; exact iter1_zero _ _
  · simp

theorem lik_coarse_two (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Lc L : ℕ+) (r s : ℝ), 1 ≤ r → 0 < s → s * r ≤ K.δ₀ / 8 →
      ∀ (A : Field (Torus L) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      ∀ (f f' : Link (Torus Lc)) (X X' : Lie N), ‖X‖ ≤ 1 → ‖X'‖ ≤ 1 →
      |dirDeriv (fun B' : Field (Torus Lc) (Lie N) => ∑ f'' : Link (Torus Lc), likFun K f''.2 s
          (Tf K L (coarseZ K.b (liftPt f''.1)) (A, B' f''))) B ![f, f'] ![X, X']| ≤ C * s * r ^ 2 := by
  classical
  obtain ⟨Cl, hCl0, hCl⟩ := likFun_bounds (K := K) hSU hEB
  refine ⟨Cl, hCl0, ?_⟩
  intro Lc L r s hr hs hsr A B hA hB f f' X X' hX hX'
  have hd : ∀ f'' : Link (Torus Lc), ContDiffAt ℝ 2 (fun B' : Field (Torus Lc) (Lie N) => likFun K f''.2 s
      (Tf K L (coarseZ K.b (liftPt f''.1)) (A, B' f''))) B := fun f'' =>
    likB_contDiffAt L _ f''.2 s A B f'' (lik_term_data hSU hEB hr hs A B hA hB f'' hsr).2
  rw [dirDeriv_sum Finset.univ _ B ![f, f'] ![X, X'] (fun f'' _ => by simpa using hd f'')]
  have hterm : ∀ f'' : Link (Torus Lc), dirDeriv (fun B' : Field (Torus Lc) (Lie N) => likFun K f''.2 s
      (Tf K L (coarseZ K.b (liftPt f''.1)) (A, B' f''))) B ![f, f'] ![X, X'] =
      iteratedFDeriv ℝ 2 (likFun K f''.2 s) (Tf K L (coarseZ K.b (liftPt f''.1)) (A, B f''))
        ![Tf K L (coarseZ K.b (liftPt f''.1)) (0, atLink f X f''),
          Tf K L (coarseZ K.b (liftPt f''.1)) (0, atLink f' X' f'')] := by
    intro f''
    rw [dirDeriv_likB L _ f''.2 s A B f'' ![f, f'] ![X, X'] (lik_term_data hSU hEB hr hs A B hA hB f'' hsr).2]
    congr 1
    funext k; fin_cases k <;> rfl
  simp only [hterm]
  by_cases hff : f = f'
  · subst hff
    rw [Finset.sum_eq_single f]
    · obtain ⟨hw, -⟩ := lik_term_data hSU hEB hr hs A B hA hB f hsr
      exact (hCl f.2 s r _ hs hr hw hsr).2 _ _ (norm_Tf_B_le L _ f f hX) (norm_Tf_B_le L _ f f hX')
    · intro f'' _ hne
      simp only [atLink_apply_ne hne, Tf_zero_zero]
      exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl
    · simp
  · rw [Finset.sum_eq_zero]
    · simpa using mul_nonneg (mul_nonneg hCl0 hs.le) (sq_nonneg r)
    · intro f'' _
      by_cases h1 : f'' = f
      · subst h1
        have : atLink f' X' f'' = 0 := atLink_apply_ne hff X'
        simp only [this, Tf_zero_zero]
        exact ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) rfl
      · simp only [atLink_apply_ne h1, Tf_zero_zero]
        exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl

end YMFlow.M1.Taylor
