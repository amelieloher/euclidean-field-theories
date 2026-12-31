module

public import YMFlow.M1.Proofs.Pointwise.Trans
public import YMFlow.M1.Proofs.Pointwise.Param
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}
variable {R : Type} [DecidableEq R] [Fintype (Link R)]

/-- The restriction of a chart vector along all links to the links of `X`. -/
noncomputable def resL (N : ℕ) (X : Finset (Link R)) : Lib.Misc.Eb R N →L[ℝ] (X → Lie N) :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj ⟨e.1, Finset.mem_univ _⟩

omit [DecidableEq R] in
theorem resL_apply (X : Finset (Link R)) (a : Lib.Misc.Eb R N) (e : X) :
    resL N X a e = a ⟨e.1, Finset.mem_univ _⟩ := rfl

omit [DecidableEq R] in
theorem norm_resL_le (X : Finset (Link R)) (a : Lib.Misc.Eb R N) : ‖resL N X a‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  exact norm_le_pi_norm a _

omit [DecidableEq R] in
theorem norm_resL_le_one (X : Finset (Link R)) : ‖resL N X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    simpa using norm_resL_le X a

theorem chart_univ_eq {X : Finset (Link R)} {f : Field R (SU N) → ℝ}
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) (a : Lib.Misc.Eb R N) :
    chart f Finset.univ U a = chart f X U (resL N X a) := by
  classical
  unfold chart
  refine hf _ _ fun e he => ?_
  have key : ∀ (Y : Finset (Link R)) (b : Y → Lie N) (h : e ∈ Y), extendZero Y b e = b ⟨e, h⟩ :=
    fun Y b h => dif_pos h
  show expSU (extendZero Finset.univ a e) * U e = expSU (extendZero X (resL N X a) e) * U e
  rw [key _ _ (Finset.mem_univ e), key _ _ he]
  rfl

omit [Fintype (Link R)] in
theorem contDiff_chart (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) (U : Field R (SU N)) :
    ContDiff ℝ n (chart f X U) :=
  contDiff_iff_contDiffAt.2 fun a => contDiffAt_chart_ball hL hN hf hCk U a

theorem contDiff_chart_univ (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) (U : Field R (SU N)) :
    ContDiff ℝ n (chart f Finset.univ U) := by
  have : chart f Finset.univ U = chart f X U ∘ resL N X := funext fun a => chart_univ_eq hf U a
  rw [this]
  exact (contDiff_chart hL hN hf hCk U).comp (resL N X).contDiff

/-- Derivatives of `chart f univ U` at a point of the unit ball. -/
theorem norm_chart_univ_le (hL : LogOK N c₁ L) (hN : N ≠ 0) {X : Finset (Link R)}
    {f : Field R (SU N) → ℝ} (hf : DependsOn f (X : Set (Link R))) {n : ℕ}
    (hCk : ∀ U, ContDiffAt ℝ n (chart f X U) 0) {M D : ℝ} (hD : 1 ≤ D)
    (hDc : ∀ c : Lie N, ‖c‖ ≤ 1 → ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun y => Psi N L (c, y)) 0‖ ≤ D ^ i)
    (hM : ∀ U l, l ≤ n → ‖iteratedFDeriv ℝ l (chart f X U) 0‖ ≤ M)
    (U : Field R (SU N) ) (a : Lib.Misc.Eb R N) (ha : ‖a‖ ≤ 1) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (chart f Finset.univ U) a‖ ≤ j.factorial * M * D ^ j := by
  have : chart f Finset.univ U = chart f X U ∘ resL N X := funext fun a => chart_univ_eq hf U a
  rw [this, Lib.Taylor.iteratedFDeriv_comp_clm_at (n := j) (resL N X) ((contDiffAt_chart_ball hL hN hf hCk U _).of_le
    (by exact_mod_cast hj)) le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _l : Fin j, ‖resL N X‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => norm_resL_le_one X)
  have h1 := norm_chart_le hL hN hf hCk hD hDc hM U (resL N X a) ((norm_resL_le X a).trans ha) j hj
  calc _ ≤ ‖iteratedFDeriv ℝ j (chart f X U) (resL N X a)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h1

/-- The sum of the charts of a summable family of functions is `C^n` on the unit ball, and the
derivatives are the sums of the derivatives of the terms. -/
theorem ser_chart {I : Type} (hL : LogOK N c₁ L) (hN : N ≠ 0) (X : I → Finset (Link R))
    (F : I → Field R (SU N) → ℝ) (hDep : ∀ i, DependsOn (F i) (X i : Set (Link R))) {n : ℕ}
    (hCk : ∀ i U, ContDiffAt ℝ n (chart (F i) (X i) U) 0) (m : I → ℝ) (hm : Summable m)
    (hM : ∀ i U l, l ≤ n → ‖iteratedFDeriv ℝ l (chart (F i) (X i) U) 0‖ ≤ m i)
    (U : Field R (SU N)) :
    ContDiffOn ℝ n (fun a : Lib.Misc.Eb R N => ∑' i, chart (F i) Finset.univ U a) (Metric.ball 0 1) ∧
      ∀ a ∈ Metric.ball (0 : Lib.Misc.Eb R N) 1, ∀ k ≤ n,
        iteratedFDeriv ℝ k (fun b : Lib.Misc.Eb R N => ∑' i, chart (F i) Finset.univ U b) a =
          ∑' i, iteratedFDeriv ℝ k (chart (F i) Finset.univ U) a := by
  obtain ⟨D, hD, hDc⟩ := exists_const_Psi hL hN n
  refine ser_contDiff (Lib.Misc.Eb R N) (Metric.ball 0 1) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected n ℝ (fun i => chart (F i) Finset.univ U)
    (fun k i => k.factorial * m i * D ^ k)
    (fun i => contDiff_chart_univ hL hN (hDep i) (hCk i) U) (fun k _ => ?_) (fun k hk i a ha => ?_)
  · have := hm.mul_left (k.factorial * D ^ k : ℝ)
    refine this.congr fun i => by ring
  · exact norm_chart_univ_le hL hN (hDep i) (hCk i) hD hDc (hM i) U a
      (mem_ball_zero_iff.1 ha).le k hk

end YMFlow.M1.Pointwise
