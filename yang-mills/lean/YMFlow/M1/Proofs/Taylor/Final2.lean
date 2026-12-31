module

public import YMFlow.M1.Proofs.Taylor.Final1
import YMFlow.Lib.Taylor.Taylor10

/-!
# The sums of the likelihood terms (for Statement 6.5)

Bounds of the derivatives of `Σ_f likFun_f(T_f(A', B'_f))` in a fine direction (at most `4 |XB|` coarse
links see a fine link) and in one or two coarse directions (only the term of `f` depends on `B'_f`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem norm_Tf_pair_le {L : ℕ+} {r : ℝ} {A : Field (Torus L) (Lie N)} {b : Lie N} (z : Pt ℤ)
    (hA : ∀ e, ‖A e‖ ≤ r) (hb : ‖b‖ ≤ r) (hr : 0 ≤ r) : ‖Tf K L z (A, b)‖ ≤ r :=
  (norm_Tf_le K L z _).trans (max_le ((pi_norm_le_iff_of_nonneg hr).2 hA) hb)

theorem iter1_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (g : W → ℝ) (w : W) :
    iteratedFDeriv ℝ 1 g w (fun _ : Fin 1 => (0 : W)) = 0 :=
  ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 1) rfl

/-- The fine-direction sum. -/
theorem lik_fine_sum (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Lc L : ℕ+) (_h : (L : ℕ) = K.b * Lc) (r s : ℝ), 1 ≤ r → 0 < s → s * r ≤ K.δ₀ / 8 →
      ∀ (A : Field (Torus L) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      ∀ (e : Link (Torus L)) (X : Lie N), ‖X‖ ≤ 1 →
      |∑ f : Link (Torus Lc), dirDeriv (fun A' => likFun K f.2 s
          (Tf K L (coarseZ K.b (liftPt f.1)) (A', B f))) A ![e] ![X]| ≤ C * s * r ^ 2 := by
  classical
  obtain ⟨Cl, hCl0, hCl⟩ := likFun_bounds (K := K) hSU hEB
  refine ⟨Cl * (4 * (Lib.Taylor.XB K).card), by positivity, ?_⟩
  intro Lc L h r s hr hs hsr A B hA hB e X hX
  have hr0 : 0 ≤ r := by linarith
  let S := Finset.univ.filter (fun f : Link (Torus Lc) =>
      ∃ g ∈ Lib.Taylor.XB K, projLink L (g.1 + coarseZ K.b (liftPt f.1), g.2) = e)
  have hS : S.card ≤ 4 * (Lib.Taylor.XB K).card := card_seen K.b_pos h (Lib.Taylor.XB K) e
  have hterm : ∀ f : Link (Torus Lc), |dirDeriv (fun A' => likFun K f.2 s
      (Tf K L (coarseZ K.b (liftPt f.1)) (A', B f))) A ![e] ![X]| ≤ Cl * s * r ^ 2 := by
    intro f
    have hw : ‖Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)‖ ≤ r := norm_Tf_pair_le _ hA (hB f) hr0
    have hsw : ‖s • Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)‖ < K.δ₀ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      have := mul_le_mul_of_nonneg_left hw hs.le
      linarith [K.δ₀_pos]
    rw [dirDeriv_likA L _ f.2 s A (B f) ![e] ![X]
      ((likFun_contDiffAt hSU hEB f.2 s hsw).of_le (by norm_num))]
    have e1 : (fun k : Fin 1 => Tf K L (coarseZ K.b (liftPt f.1)) (atLink (![e] k) (![X] k), 0)) =
        ![Tf K L (coarseZ K.b (liftPt f.1)) (atLink e X, 0)] := by
      funext k; fin_cases k; rfl
    rw [e1]
    exact (hCl f.2 s r _ hs hr hw hsr).1 _ (norm_Tf_atLink_le L _ e hX)
  have hzero : ∀ f ∈ (Finset.univ : Finset (Link (Torus Lc))), f ∉ S →
      dirDeriv (fun A' => likFun K f.2 s
        (Tf K L (coarseZ K.b (liftPt f.1)) (A', B f))) A ![e] ![X] = 0 := by
    intro f _ hf
    have hw : ‖Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)‖ ≤ r := norm_Tf_pair_le _ hA (hB f) hr0
    have hsw : ‖s • Tf K L (coarseZ K.b (liftPt f.1)) (A, B f)‖ < K.δ₀ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      have := mul_le_mul_of_nonneg_left hw hs.le
      linarith [K.δ₀_pos]
    rw [dirDeriv_likA L _ f.2 s A (B f) ![e] ![X]
      ((likFun_contDiffAt hSU hEB f.2 s hsw).of_le (by norm_num))]
    have hn : ¬ ∃ g ∈ Lib.Taylor.XB K, projLink L (g.1 + coarseZ K.b (liftPt f.1), g.2) = e := by
      simpa [S] using hf
    have e1 : (fun k : Fin 1 => Tf K L (coarseZ K.b (liftPt f.1)) (atLink (![e] k) (![X] k), 0)) =
        fun _ => (0 : Wp K) := by
      funext k; fin_cases k; exact Tf_atLink_eq_zero L _ e X hn
    rw [e1]; exact iter1_zero _ _
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ f ∈ S, |dirDeriv (fun A' => likFun K f.2 s
        (Tf K L (coarseZ K.b (liftPt f.1)) (A', B f))) A ![e] ![X]| ≤ ∑ f ∈ S, Cl * s * r ^ 2 :=
        Finset.sum_le_sum fun f _ => hterm f
    _ = S.card * (Cl * s * r ^ 2) := by simp
    _ ≤ (4 * (Lib.Taylor.XB K).card : ℕ) * (Cl * s * r ^ 2) := by
        gcongr
    _ = Cl * (4 * (Lib.Taylor.XB K).card) * s * r ^ 2 := by push_cast; ring

end YMFlow.M1.Taylor
