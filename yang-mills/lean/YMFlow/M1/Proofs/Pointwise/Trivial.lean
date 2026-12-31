module

public import YMFlow.M1.Proofs.Pointwise.Assemble
import YMFlow.Lib.Misc.Misc19

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

section Triv

variable (hs : Subsingleton (SU N)) {R : Type}

include hs in
theorem triv_const (f : Field R (SU N) → ℝ) (U U' : Field R (SU N)) : f U = f U' :=
  congrArg f (Subsingleton.elim _ _)

include hs in
theorem triv_curve (f : Field R (SU N) → ℝ) (U : Field R (SU N)) (A : Field R (Lie N)) :
    ContDiff ℝ 2 (fun t : ℝ => f (expMul (t • A) U)) ∧
      ∀ s, iteratedDeriv 2 (fun t : ℝ => f (expMul (t • A) U)) s = 0 := by
  have : (fun t : ℝ => f (expMul (t • A) U)) = fun _ => f 1 := funext fun t => triv_const hs f _ _
  rw [this]
  exact ⟨contDiff_const, fun s => iteratedDeriv_const⟩

include hs in
theorem triv_mixed (f : Field R (SU N) → ℝ) {k : ℕ} (hk : 1 ≤ k) (As : Fin k → Field R (Lie N))
    (U : Field R (SU N)) : mixedDeriv f As U = 0 := by
  have : (fun s : Fin k → ℝ => f (expSeq As s U)) = fun _ => f 1 :=
    funext fun t => triv_const hs f _ _
  unfold mixedDeriv
  rw [this, iteratedFDeriv_const_of_ne (by omega)]
  rfl

variable [DecidableEq R]

include hs in
theorem triv_isCk (k : WithTop ℕ∞) (f : Field R (SU N) → ℝ) (X : Finset (Link R)) : IsCk k f X := by
  intro U
  have : chart f X U = fun _ => f 1 := funext fun a => triv_const hs f _ _
  rw [this]
  exact contDiffAt_const

end Triv

theorem core_small (hN : N < 2) (hWeak : Weak.Stmt N ε K) : _root_.YMFlow.Pointwise.Stmt N ε K := by
  have hs := Lib.Misc.subsingleton_SU hN
  set κb := kappa N * Real.log K.b with hκb
  set Cw : ℝ := 1 + |2 * κb| / 3 with hCw
  have hCw1 : 1 ≤ Cw := by have := abs_nonneg (2 * κb); rw [hCw]; linarith
  have hC : Cw ≤ Cw + |K.C| := by have := abs_nonneg K.C; linarith
  refine ⟨Cw + |K.C|, fun F m hm hm1 => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h3 : 3 ≤ F.βs (m' + 1) := (F.adm (m' + 1) hm).three_le
  have hweak := hWeak F m' hm
  have hw2 : F.βs m' ≤ F.βs (m' + 1) + 2 * κb := hweak.2
  have hγα : F.βs m' ≤ Cw * F.βs (m' + 1) := weak_part h3 hweak.1 hw2
  have hα0 : 0 < F.βs (m' + 1) := by linarith
  have hC0 : 0 ≤ Cw + |K.C| := by linarith [abs_nonneg K.C]
  unfold _root_.YMFlow.Pointwise.Body
  refine ⟨⟨?_, ?_, ?_⟩, triv_isCk hs _ _ _, triv_isCk hs _ _ _, fun U => ?_, fun U A => ?_,
    fun k hk1 hk6 es As hAs U => ?_⟩
  · simpa only [Nat.add_sub_cancel] using hweak.1
  · simp only [Nat.add_sub_cancel]
    rw [mul_assoc]; exact hweak.2
  · simp only [Nat.add_sub_cancel]
    exact hγα.trans (mul_le_mul_of_nonneg_right hC hα0.le)
  · refine (upsilon_le F (m' + 1) hm U).trans ?_
    have hN0 : 0 ≤ F.βs (m' + 1) ^ 2 * (plaqCount (F.tau (m' + 1) hm) U : ℝ) := by positivity
    have : K.C ≤ Cw + |K.C| := by have := le_abs_self K.C; linarith
    nlinarith
  · obtain ⟨hc, h2⟩ := triv_curve hs (F.Upsilon (m' + 1) hm) U A
    refine ⟨hc, fun s => ?_⟩
    rw [h2 s]
    have : 0 ≤ ∑ e, ‖A e‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : 0 ≤ (Cw + |K.C|) * F.βs (m' + 1) * ∑ e, ‖A e‖ ^ 2 := by positivity
    linarith
  · rw [triv_mixed hs _ hk1 As U, triv_mixed hs _ hk1 As U]
    simp only [abs_zero, add_zero]
    positivity

end YMFlow.M1.Pointwise
