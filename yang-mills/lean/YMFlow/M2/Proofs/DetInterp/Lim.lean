module

public import YMFlow.Lib.Misc.Misc31

/-!
# x.detinterp, helper: covariance passes to entrywise limits

A family of real covariant `t`-kernels which converges entry by entry to a `t`-kernel with a kernel bound has a
covariant limit, with the coefficients read on the row `y = 0` (`kz0`).
-/

public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric

namespace YMFlow.M2.Proofs.DetInterp

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

omit [Fintype ι'] in
theorem continuous_texp (x : ℂ) (A : Matrix ι ι ℂ) :
    Continuous fun P : Fin 3 → Matrix ι ι' ℂ => texp x A P := by
  refine continuous_pi fun n => ?_
  fin_cases n
  · exact continuous_apply 0
  · show Continuous fun P : Fin 3 → Matrix ι ι' ℂ => P 1 + x • (A * P 0)
    fun_prop
  · show Continuous fun P : Fin 3 → Matrix ι ι' ℂ => P 2 + x • (A * P 1) + (x ^ 2 / 2) • (A * (A * P 0))
    fun_prop

omit [Fintype ι] [Fintype ι'] in
theorem tendsto_row {α : Type} {l : Filter α} {K : α → TKernelC ι ι'} {K' : TKernelC ι ι'}
    (ht : ∀ n y y' i j, Tendsto (fun s => K s n y y' i j) l (𝓝 (K' n y y' i j))) (y y' : Pt ℤ) :
    Tendsto (fun s => fun n => K s n y y') l (𝓝 fun n => K' n y y') :=
  tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ht n y y' i j

/-- **Covariance of a limit.** -/
theorem cov_limit {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {α : Type} {l : Filter α} [l.NeBot]
    {K : α → TKernel ι ι'} {Kz : α → Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hK : ∀ᶠ s in l, (K s).IsCovariantWith adE adE' (Kz s)) {K' : TKernel ι ι'}
    (ht : ∀ n y y' i j, Tendsto (fun s => K s n y y' i j) l (𝓝 (K' n y y' i j)))
    {c C : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 ≤ C) (hb : KBqt c C p K'.toC) :
    K'.IsCovariantWith adE adE' (fun z n => cre (kz0 (cC adE) K'.toC z n)) := by
  have htC : ∀ n y y' i j, Tendsto (fun s => (K s).toC n y y' i j) l (𝓝 (K'.toC n y y' i j)) :=
    fun n y y' i j => (continuous_ofReal.tendsto _).comp (ht n y y' i j)
  have hkz : ∀ z, Tendsto (fun s => kz0 (cC adE) (K s).toC z) l (𝓝 (kz0 (cC adE) K'.toC z)) := fun z =>
    ((continuous_texp _ _).tendsto _).comp (tendsto_row htC 0 z)
  have hC' : IsCovC (cC adE) (cC adE') K'.toC (kz0 (cC adE) K'.toC) := by
    refine ⟨fun z n => ?_, ⟨c / 2, (1 + mb (cC adE)) ^ 2 * C * YMFlow.Lib.Series.powA 4 c, by positivity,
      by have := YMFlow.Lib.Series.powA_nonneg 4 hc; have := mb_nonneg (cC adE); positivity, fun z n i j => kz0_bound hc hC hb z n i j⟩,
      fun y z => ?_⟩
    · have h1 : Tendsto (fun s => cC adE * kz0 (cC adE) (K s).toC z n) l (𝓝 (cC adE * kz0 (cC adE) K'.toC z n)) :=
        (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp
          ((continuous_apply n).continuousAt.tendsto.comp (hkz z))
      have h2 : Tendsto (fun s => kz0 (cC adE) (K s).toC z n * cC adE') l (𝓝 (kz0 (cC adE) K'.toC z n * cC adE')) :=
        (continuous_id.matrix_mul continuous_const).continuousAt.tendsto.comp
          ((continuous_apply n).continuousAt.tendsto.comp (hkz z))
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [hK] with s hs
      have hc := cov_toC hs
      rw [← congrFun (hc.kz_eq z) n]
      exact (hc.1 z n).symm
    · have h1 := tendsto_row htC y (y + z)
      have h2 : Tendsto (fun s => texp (YMFlow.Lib.OneStep.wr y z : ℂ) (cC adE) (kz0 (cC adE) (K s).toC z)) l
          (𝓝 (texp (YMFlow.Lib.OneStep.wr y z : ℂ) (cC adE) (kz0 (cC adE) K'.toC z))) :=
        ((continuous_texp _ _).tendsto _).comp (hkz z)
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [hK] with s hs
      have hc := cov_toC hs
      rw [← hc.kz_eq z]
      exact (hc.2.2 y z).symm
  have h := cov_re hC'
  rwa [re_toC] at h

end YMFlow.M2.Proofs.DetInterp
