module

public import YMFlow.M1.Proofs.Ibp.Local
public import YMFlow.M1.Proofs.Ibp.Calc
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart07

public section

noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Ibp

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)]

theorem expMul_extendZero_zero (U : Field R (SU N)) :
    expMul (extendZero Finset.univ (0 : Lib.Misc.Eb R N)) U = U := by
  funext e
  simp [expMul, extendZero_univ, Lib.SUChart.expSU_zero']

/-- R2: the derivative of `t ↦ ∂_{A_2}⋯G(exp(tA)U)` is the next mixed derivative. -/
theorem hasDerivAt_mixedDeriv (HC : HaarChart N) {n : ℕ} {G : Field R (SU N) → ℝ}
    (hG : IsCk (n : WithTop ℕ∞) G Finset.univ) {j : ℕ} (hj : j + 1 ≤ n)
    (As : Fin j → Field R (Lie N)) (A : Field R (Lie N)) (U : Field R (SU N)) :
    HasDerivAt (fun t : ℝ => mixedDeriv G As (expMul (t • A) U))
      (mixedDeriv G (Fin.cons A As : Fin (j + 1) → Field R (Lie N)) U) 0 := by
  set Ψ : (Fin (j + 1) → ℝ) → ℝ :=
    fun s' => G (expSeq (Fin.cons A As : Fin (j + 1) → Field R (Lie N)) s' U) with hΨ
  have hΦ := contDiffAt_Phi HC hG (Fin.cons A As : Fin (j + 1) → Field R (Lie N)) U
  have hc : ContDiffAt ℝ (n : WithTop ℕ∞) (fun s' : Fin (j + 1) → ℝ => (s', (0 : Lib.Misc.Eb R N))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hΨc : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) Ψ 0 := by
    have := (hΦ.comp (0 : Fin (j + 1) → ℝ) hc).of_le (by exact_mod_cast hj : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => ?_)
    simp [hΨ, expMul_extendZero_zero]
  have := slice_hasDerivAt hΨc
  unfold mixedDeriv
  convert this using 2
  simp only [hΨ, expSeq_cons]

/-- The chart coordinates of `V` around `U0`. -/
def Lam (HC : HaarChart N) (U0 V : Field R (SU N)) : Lib.Misc.Eb R N :=
  fun ε => HC.inv ((V ε.1 * (U0 ε.1)⁻¹ : SU N) : Lib.SUChart.Mat N)

omit [DecidableEq R] in
theorem Lam_self (HC : HaarChart N) (U0 : Field R (SU N)) : Lam HC U0 U0 = 0 := by
  funext ε
  simp only [Lam, mul_inv_cancel]
  exact inv_one_eq HC

omit [DecidableEq R] in
theorem continuousAt_Lam (HC : HaarChart N) (U0 : Field R (SU N)) :
    ContinuousAt (Lam HC U0) U0 := by
  rw [continuousAt_pi]
  intro ε
  have h1 : ContinuousAt HC.inv ((U0 ε.1 * (U0 ε.1)⁻¹ : SU N) : Lib.SUChart.Mat N) := by
    have := (HC.inv_smooth 0 (Metric.mem_ball_self HC.r_pos)).continuousAt
    rw [Lib.SUChart.expSU_zero'] at this
    rw [mul_inv_cancel]
    exact this
  have h2 : Continuous (fun V : Field R (SU N) => ((V ε.1 * (U0 ε.1)⁻¹ : SU N) : Lib.SUChart.Mat N)) :=
    continuous_subtype_val.comp
      ((continuous_apply ε.1).mul continuous_const)
  exact h1.comp (f := fun V : Field R (SU N) => ((V ε.1 * (U0 ε.1)⁻¹ : SU N) : Lib.SUChart.Mat N))
    h2.continuousAt

theorem eventually_eq_expMul (HC : HaarChart N) (U0 : Field R (SU N)) :
    ∀ᶠ V in 𝓝 U0, V = expMul (extendZero Finset.univ (Lam HC U0 V)) U0 := by
  have : ∀ᶠ V in 𝓝 U0, ∀ e, V e * (U0 e)⁻¹ ∈ expSU '' Metric.ball (0 : Lie N) HC.r := by
    rw [Filter.eventually_all]
    intro e
    have hc : Continuous (fun V : Field R (SU N) => V e * (U0 e)⁻¹) :=
      (continuous_apply e).mul continuous_const
    have hmem : U0 e * (U0 e)⁻¹ ∈ expSU '' Metric.ball (0 : Lie N) HC.r :=
      ⟨0, Metric.mem_ball_self HC.r_pos, by rw [Lib.SUChart.expSU_zero', mul_inv_cancel]⟩
    exact hc.continuousAt.eventually (HC.image_open.mem_nhds hmem)
  filter_upwards [this] with V hV
  funext e
  obtain ⟨Y, hY, hYe⟩ := hV e
  have h2 : Lam HC U0 V ⟨e, Finset.mem_univ e⟩ = Y := by
    simp only [Lam]
    rw [← hYe]
    exact HC.inv_left Y hY
  simp only [expMul, extendZero_univ, h2, hYe]
  simp

/-- R1: the mixed derivatives of `G` are continuous. -/
theorem continuous_mixedDeriv (HC : HaarChart N) {n : ℕ} {G : Field R (SU N) → ℝ}
    (hG : IsCk (n : WithTop ℕ∞) G Finset.univ) {j : ℕ} (hj : j ≤ n)
    (As : Fin j → Field R (Lie N)) : Continuous (mixedDeriv G As) := by
  rw [continuous_iff_continuousAt]
  intro U0
  have hΦ := contDiffAt_Phi HC hG As U0
  have hs := slice_continuousAt (Φ := fun p : (Fin j → ℝ) × Lib.Misc.Eb R N =>
        G (expSeq As p.1 (expMul (extendZero Finset.univ p.2) U0))) hΦ hj
    (fun i => Pi.single i 1)
  have hs' : ContinuousAt (fun b : Lib.Misc.Eb R N => iteratedFDeriv ℝ j (fun s : Fin j → ℝ =>
      G (expSeq As s (expMul (extendZero Finset.univ b) U0))) 0 (fun i => Pi.single i 1))
      (Lam HC U0 U0) := by
    rw [Lam_self]
    exact hs
  refine (hs'.comp (continuousAt_Lam HC U0)).congr ?_
  filter_upwards [eventually_eq_expMul HC U0] with V hV
  unfold mixedDeriv
  conv_rhs => rw [hV]
  rfl

end YMFlow.M1.Ibp
