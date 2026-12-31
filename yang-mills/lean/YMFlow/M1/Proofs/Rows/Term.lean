module

public import YMFlow.M1.Proofs.Rows.Chart
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Taylor.Taylor09

/-!
# The terms `α (a_Y(θ_x U) - a_Y(θ_x 1))` of the torus sum (Statement 5.6)

Such a term depends only on the links of `torusImage x Y`, has six continuous derivatives in them
when `a_Y` is smooth, and `‖D^j F‖_∞ ≤ 2 α ‖a_Y‖_{C^6}` for `j ≤ 6`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Rows

variable {N : ℕ} {L : ℕ+}

/-- The term `α (f(θ_x U) - f(θ_x 1))`. -/
def termFn (β : ℝ) (f : Field ℤ (SU N) → ℝ) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) : ℝ :=
  β * (torusTerm f x U - torusTerm f x (1 : Field (Torus L) (SU N)))

theorem termFn_dependsOn (β : ℝ) {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn f (Y : Set (Link ℤ))) (x : Pt (Torus L)) :
    DependsOn (termFn β f x) (torusImage x Y : Set (Link (Torus L))) := by
  intro U U' h
  unfold termFn
  rw [torusTerm_dependsOn hdep x U U' h]

theorem termFn_isCk (β : ℝ) {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn f (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Y)
    (x : Pt (Torus L)) : IsCk 6 (termFn β f x) (torusImage x Y) := by
  intro U
  have h1 : ContDiffAt ℝ 6 (chart f Y (translate (liftPt x) (periodic L U))) (Psi x Y 0) := by
    rw [map_zero]
    exact (hCk _).of_le (Lib.Taylor.le_smooth 6)
  have h2 := ContDiffAt.comp (0 : torusImage x Y → Lie N) h1 (Psi x Y).contDiff.contDiffAt
  have h3 : chart (termFn β f x) (torusImage x Y) U =
      fun b => β * (chart (torusTerm f x) (torusImage x Y) U b - torusTerm f x 1) := rfl
  rw [h3, chart_term f Y hdep]
  exact contDiffAt_const.mul (h2.sub contDiffAt_const)

theorem norm_derivX_termFn_le {β : ℝ} (hβ : 0 ≤ β) {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn f (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Y)
    (hc : cNorm f Y 6 ≠ ⊤) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) {j : ℕ} (hj : j ≤ 6) :
    ‖derivX (termFn β f x) (torusImage x Y) U j‖ ≤ 2 * β * (cNorm f Y 6).toReal := by
  have hc0 : 0 ≤ (cNorm f Y 6).toReal := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · unfold derivX
    rw [norm_iteratedFDeriv_zero, Lib.Graphs.chart_zero, Real.norm_eq_abs]
    unfold termFn
    rw [abs_mul, abs_of_nonneg hβ]
    have h1 := Lib.SUChart.abs_le_cNorm f Y (translate (liftPt x) (periodic L U)) hc
    have h2 := Lib.SUChart.abs_le_cNorm f Y (translate (liftPt x) (periodic L (1 : Field (Torus L) (SU N)))) hc
    have := abs_sub (torusTerm f x U) (torusTerm f x (1 : Field (Torus L) (SU N)))
    have h3 : |torusTerm f x U - torusTerm f x (1 : Field (Torus L) (SU N))| ≤
        2 * (cNorm f Y 6).toReal := by
      refine (abs_sub _ _).trans ?_
      unfold torusTerm
      linarith
    nlinarith
  · set V := translate (liftPt x) (periodic L U)
    have hCV : ContDiffAt ℝ j (chart f Y V) (Psi x Y 0) := by
      rw [map_zero]
      exact (hCk _).of_le (Lib.Taylor.le_smooth j)
    have hT : ContDiffAt ℝ j (chart f Y V ∘ Psi x Y) 0 :=
      ContDiffAt.comp (0 : torusImage x Y → Lie N) hCV (Psi x Y).contDiff.contDiffAt
    have h3 : chart (termFn β f x) (torusImage x Y) U =
        fun b => β • ((chart f Y V ∘ Psi x Y) b - torusTerm f x 1) := by
      rw [← chart_term f Y hdep]
      rfl
    unfold derivX
    rw [h3, iteratedFDeriv_const_smul_apply' (hT.sub contDiffAt_const),
      fun_iteratedFDeriv_sub_apply hT contDiffAt_const,
      iteratedFDeriv_const_of_ne hj0.ne', Pi.zero_apply, sub_zero]
    refine (norm_smul_le β (iteratedFDeriv ℝ j (chart f Y V ∘ Psi x Y) 0)).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hβ]
    have h4 := norm_iteratedFDeriv_comp_clm_le (Psi x Y : (torusImage x Y → Lie N) →L[ℝ] (Y → Lie N))
      (norm_Psi_le x Y) (chart f Y V) 0 j (by rwa [map_zero])
    have h5 := Lib.SUChart.norm_derivX_le_toReal f Y V hj hc
    unfold derivX at h5
    rw [map_zero] at h4
    nlinarith

theorem supDeriv_termFn_le {β : ℝ} (hβ : 0 < β) {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hdep : DependsOn f (Y : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Y)
    (x : Pt (Torus L)) {j : ℕ} (hj : j ≤ 6) :
    supDeriv (termFn β f x) (torusImage x Y) j ≤ ENNReal.ofReal (2 * β) * cNorm f Y 6 := by
  by_cases hc : cNorm f Y 6 = ⊤
  · rw [hc, ENNReal.mul_top (by simp; linarith)]
    exact le_top
  refine iSup_le fun U => ?_
  have h := norm_derivX_termFn_le hβ.le hdep hCk hc x U hj
  rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by linarith)]
  have h2 : (‖derivX (termFn β f x) (torusImage x Y) U j‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ‖derivX (termFn β f x) (torusImage x Y) U j‖ := by
    exact (ofReal_norm _).symm
  rw [h2]
  exact ENNReal.ofReal_le_ofReal h

end YMFlow.M1.Rows
