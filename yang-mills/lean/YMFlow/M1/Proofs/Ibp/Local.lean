module

public import YMFlow.M1.Proofs.Ibp.Exp
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor01

public section

noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Ibp

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)]

theorem contDiff_foldl {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {j : ℕ}
    (B : Fin j → Lib.SUChart.Mat N) (sel : P → (Fin j → ℝ))
    (hsel : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sel) (l : List (Fin j)) (init : P → Lib.SUChart.Mat N)
    (hinit : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) init) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => l.foldl (fun m i => NormedSpace.exp (sel p i • B i) * m) (init p)) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons i l ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    refine ContDiff.mul (Lib.Taylor.contDiff_expM.comp ?_) hinit
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ) i).contDiff.comp
      hsel).smul contDiff_const

theorem foldl_exp_zero {j : ℕ} (B : Fin j → Lib.SUChart.Mat N) (l : List (Fin j)) (m : Lib.SUChart.Mat N) :
    l.foldl (fun m i => NormedSpace.exp ((0 : ℝ) • B i) * m) m = m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih => simp [List.foldl_cons]

theorem coe_foldl {ι : Type} (g : ι → SU N) (l : List ι) (x : SU N) :
    ((l.foldl (fun m i => g i * m) x : SU N) : Lib.SUChart.Mat N) =
      l.foldl (fun m i => (g i : Lib.SUChart.Mat N) * m) (x : Lib.SUChart.Mat N) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, ih]; rfl

/-- `exp(s_jA_j)⋯exp(s_1A_1) exp(b) U0 · U0⁻¹`. -/
def Wsu {j : ℕ} (As : Fin j → Field R (Lie N)) (U0 : Field R (SU N))
    (p : (Fin j → ℝ) × Lib.Misc.Eb R N) : Field R (SU N) :=
  fun e => expSeq As p.1 (expMul (extendZero Finset.univ p.2) U0) e * (U0 e)⁻¹

theorem extendZero_univ (b : Lib.Misc.Eb R N) (e : Link R) :
    extendZero Finset.univ b e = b ⟨e, Finset.mem_univ e⟩ := by
  simp [extendZero]

theorem wsu_eq {j : ℕ} (As : Fin j → Field R (Lie N)) (U0 : Field R (SU N))
    (p : (Fin j → ℝ) × Lib.Misc.Eb R N) (e : Link R) :
    Wsu As U0 p e = (List.finRange j).foldl (fun m i => expSU (p.1 i • As i e) * m)
      (expSU (p.2 ⟨e, Finset.mem_univ e⟩)) := by
  unfold Wsu
  rw [expSeq_apply]
  have : (expMul (extendZero Finset.univ p.2) U0) e =
      expSU (p.2 ⟨e, Finset.mem_univ e⟩) * U0 e := by
    simp [expMul, extendZero_univ]
  rw [this, foldl_mul_right]
  simp

/-- The matrix of `Wsu`. -/
def Mfun {j : ℕ} (As : Fin j → Field R (Lie N)) (e : Link R) (p : (Fin j → ℝ) × Lib.Misc.Eb R N) :
    Lib.SUChart.Mat N :=
  (List.finRange j).foldl (fun m i => NormedSpace.exp (p.1 i • (As i e).mat) * m)
    (NormedSpace.exp (p.2 ⟨e, Finset.mem_univ e⟩).mat)

theorem wsu_coe {j : ℕ} (As : Fin j → Field R (Lie N)) (U0 : Field R (SU N))
    (p : (Fin j → ℝ) × Lib.Misc.Eb R N) (e : Link R) :
    ((Wsu As U0 p e : SU N) : Lib.SUChart.Mat N) = Mfun As e p := by
  rw [wsu_eq, coe_foldl]
  rfl

omit [DecidableEq R] in
theorem contDiff_Mfun {j : ℕ} (As : Fin j → Field R (Lie N)) (e : Link R) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Mfun As e) := by
  unfold Mfun
  refine contDiff_foldl (fun i => (As i e).mat) (fun p : (Fin j → ℝ) × Lib.Misc.Eb R N => p.1) contDiff_fst _ _ ?_
  refine Lib.Taylor.contDiff_expM.comp ?_
  have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (Fin j → ℝ) × Lib.Misc.Eb R N =>
      p.2 ⟨e, Finset.mem_univ e⟩) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(Finset.univ : Finset (Link R)) => Lie N)
      ⟨e, Finset.mem_univ e⟩).contDiff).comp contDiff_snd
  exact (Lib.SUChart.iota (N := N)).contDiff.comp this

omit [DecidableEq R] in
theorem Mfun_zero {j : ℕ} (As : Fin j → Field R (Lie N)) (e : Link R) :
    Mfun As e 0 = 1 := by
  unfold Mfun
  have h0 : ∀ i, ((0 : (Fin j → ℝ) × Lib.Misc.Eb R N).1 i • (As i e).mat) = (0 : ℝ) • (As i e).mat :=
    fun i => rfl
  simp only [h0, foldl_exp_zero]
  have : (((0 : (Fin j → ℝ) × Lib.Misc.Eb R N).2 ⟨e, Finset.mem_univ e⟩).mat) = 0 := rfl
  rw [this, NormedSpace.exp_zero]

theorem wsu_zero {j : ℕ} (As : Fin j → Field R (Lie N)) (U0 : Field R (SU N)) (e : Link R) :
    Wsu As U0 0 e = 1 := by
  apply Subtype.ext
  rw [wsu_coe, Mfun_zero]
  rfl

variable (HC : HaarChart N)

/-- The chart coordinates of `Wsu`. -/
def Theta {j : ℕ} (As : Fin j → Field R (Lie N)) (p : (Fin j → ℝ) × Lib.Misc.Eb R N) : Lib.Misc.Eb R N :=
  fun ε => HC.inv (Mfun As ε.1 p)

theorem inv_one_eq : HC.inv (1 : Lib.SUChart.Mat N) = 0 := by
  have := HC.inv_left 0 (Metric.mem_ball_self HC.r_pos)
  rw [Lib.SUChart.expSU_zero'] at this
  exact this

omit [DecidableEq R] in
theorem Theta_zero {j : ℕ} (As : Fin j → Field R (Lie N)) : Theta HC As 0 = 0 := by
  funext ε
  simp only [Theta, Mfun_zero, inv_one_eq]
  rfl

omit [DecidableEq R] in
theorem contDiffAt_Theta {j : ℕ} (As : Fin j → Field R (Lie N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Theta HC As) 0 := by
  rw [contDiffAt_pi]
  intro ε
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) HC.inv (Mfun As ε.1 0) := by
    rw [Mfun_zero]
    have := HC.inv_smooth 0 (Metric.mem_ball_self HC.r_pos)
    rw [Lib.SUChart.expSU_zero'] at this
    exact this
  exact h1.comp (0 : (Fin j → ℝ) × Lib.Misc.Eb R N) (contDiff_Mfun As ε.1).contDiffAt

theorem eventually_mem_image {j : ℕ} (As : Fin j → Field R (Lie N)) (U0 : Field R (SU N)) :
    ∀ᶠ p in 𝓝 (0 : (Fin j → ℝ) × Lib.Misc.Eb R N), ∀ e, Wsu As U0 p e ∈ expSU '' Metric.ball (0 : Lie N) HC.r := by
  rw [Filter.eventually_all]
  intro e
  have hc : Continuous (fun p : (Fin j → ℝ) × Lib.Misc.Eb R N => Wsu As U0 p e) := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun p : (Fin j → ℝ) × Lib.Misc.Eb R N => Wsu As U0 p e) = Mfun As e := by
      funext p
      exact wsu_coe As U0 p e
    rw [this]
    exact (contDiff_Mfun As e).continuous
  have hmem : Wsu As U0 0 e ∈ expSU '' Metric.ball (0 : Lie N) HC.r :=
    ⟨0, Metric.mem_ball_self HC.r_pos, by rw [wsu_zero, Lib.SUChart.expSU_zero']⟩
  exact hc.continuousAt.eventually (HC.image_open.mem_nhds hmem)

theorem expSeq_eq_expMul {j : ℕ} (As : Fin j → Field R (Lie N)) (U0 : Field R (SU N))
    (p : (Fin j → ℝ) × Lib.Misc.Eb R N)
    (h : ∀ e, Wsu As U0 p e ∈ expSU '' Metric.ball (0 : Lie N) HC.r) :
    expSeq As p.1 (expMul (extendZero Finset.univ p.2) U0) =
      expMul (extendZero Finset.univ (Theta HC As p)) U0 := by
  funext e
  obtain ⟨Y, hY, hYe⟩ := h e
  have h1 : expSeq As p.1 (expMul (extendZero Finset.univ p.2) U0) e = Wsu As U0 p e * U0 e := by
    simp [Wsu]
  have h2 : Theta HC As p ⟨e, Finset.mem_univ e⟩ = Y := by
    simp only [Theta]
    rw [← wsu_coe, ← hYe]
    exact HC.inv_left Y hY
  rw [h1]
  simp only [expMul, extendZero_univ, h2, hYe]

/-- T1: the function `(s, b) ↦ G(exp(s_jA_j)⋯exp(s_1A_1) exp(b) U0)` is `C^n` at `(0, 0)`. -/
theorem contDiffAt_Phi (HC : HaarChart N) {n : ℕ} {G : Field R (SU N) → ℝ}
    (hG : IsCk (n : WithTop ℕ∞) G Finset.univ) {j : ℕ} (As : Fin j → Field R (Lie N))
    (U0 : Field R (SU N)) :
    ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun p : (Fin j → ℝ) × Lib.Misc.Eb R N =>
        G (expSeq As p.1 (expMul (extendZero Finset.univ p.2) U0))) 0 := by
  have hΘ : ContDiffAt ℝ (n : WithTop ℕ∞) (Theta HC As) 0 :=
    (contDiffAt_Theta HC As).of_le (by exact_mod_cast le_top)
  have hg : ContDiffAt ℝ (n : WithTop ℕ∞) (chart G Finset.univ U0) (Theta HC As 0) := by
    rw [Theta_zero]
    exact hG U0
  refine (hg.comp (0 : (Fin j → ℝ) × Lib.Misc.Eb R N) hΘ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_image HC As U0] with p hp
  simp only [Function.comp, chart]
  rw [expSeq_eq_expMul HC As U0 p hp]

end YMFlow.M1.Ibp
