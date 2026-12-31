module

public import SigmaModel.Proofs.Lift.Twisted.Quadratic
public import SigmaModel.Proofs.Lift.Twisted.FutureIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The second-moment identity with realised future coefficients, L4115 and L4129. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.LiftTwisted

open Bg Tools
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

private theorem smooth_comp_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    {F : Config G n → Config H n → ℝ} (hF : Smooth F)
    {q : Ω → Config G n} {v : Ω → Config H n} (hq : Measurable q) (hv : Measurable v)
    {a : Ω → ℝ} (ha : Measurable a) (T : ℝ) (hT : ∀ ω, |a ω| ≤ T) :
    MemLp (fun ω => a ω * F (q ω) (v ω)) p μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuous.continuousOn
  apply MemLp.of_bound (ha.mul (hF.continuous.measurable.comp (hq.prodMk hv))).aestronglyMeasurable
    (T * max C 0)
  exact ae_of_all _ fun ω => by
    change ‖a ω * F (q ω) (v ω)‖ ≤ T * max C 0
    rw [norm_mul, Real.norm_eq_abs (a ω)]
    exact mul_le_mul (hT ω) ((hC (q ω, v ω) trivial).trans (le_max_left _ _))
      (norm_nonneg _) ((abs_nonneg _).trans (hT ω))

/-- A bounded measurable array substituted into the defect belongs to every finite-law moment. -/
theorem jointDiv_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (p : ℝ≥0∞)
    {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : Smooth D)
    {q : Ω → Config G n} {v : Ω → Config H n} (hq : Measurable q) (hv : Measurable v)
    {a : Ω → LiftLabel H n → ℝ} (ha : Measurable a)
    (T : ℝ) (hT : ∀ ω γ, |a ω γ| ≤ T) :
    MemLp (fun ω => liftJointDiv D U (a ω) (q ω) (v ω)) p μ := by
  have he : (fun ω => liftJointDiv D U (a ω) (q ω) (v ω)) =
      fun ω => ∑ γ, a ω γ * liftJointDiv D U (Pi.single γ 1) (q ω) (v ω) :=
    funext fun ω => jointDiv_eq_sum hU D (a ω) (q ω) (v ω)
  rw [he]
  exact memLp_finsetSum _ fun γ _ =>
    smooth_comp_memLp μ p (jointDiv_smooth hU (Pi.single γ 1) hD) hq hv
      ((measurable_pi_apply γ).comp ha) T (fun ω => hT ω γ)

private theorem jointDiv_measurable {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : Smooth D) :
    Measurable (fun z : (LiftLabel H n → ℝ) × (Config G n × Config H n) =>
      liftJointDiv D U z.1 z.2.1 z.2.2) := by
  have he : (fun z : (LiftLabel H n → ℝ) × (Config G n × Config H n) =>
      liftJointDiv D U z.1 z.2.1 z.2.2) =
        fun z => ∑ γ, z.1 γ * liftJointDiv D U (Pi.single γ 1) z.2.1 z.2.2 :=
    funext fun z => jointDiv_eq_sum hU D z.1 z.2.1 z.2.2
  rw [he]
  exact Finset.measurable_fun_sum _ fun γ _ =>
    ((measurable_pi_apply γ).comp measurable_fst).mul
      ((jointDiv_smooth hU (Pi.single γ 1) hD).continuous.measurable.comp measurable_snd)

private theorem along_jointDiv_measurable {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : Smooth D) :
    Measurable (fun z : (LiftLabel H n → ℝ) × (Config G n × Config H n) =>
      liftAlong U z.1 (liftJointDiv D U z.1) z.2.1 z.2.2) := by
  simp_rw [along_jointDiv_eq_sum hU D hD]
  apply Finset.measurable_fun_sum
  intro j _
  apply Finset.measurable_fun_sum
  intro k _
  have hs : Smooth (liftAlong U (Pi.single k 1) (liftJointDiv D U (Pi.single j 1))) :=
    liftAlong_smooth hU _ (jointDiv_smooth hU _ hD)
  exact ((measurable_pi_apply j).comp measurable_fst).mul
    (((measurable_pi_apply k).comp measurable_fst).mul
      (hs.continuous.measurable.comp measurable_snd))

theorem history_second (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (hc : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J)
    (U : LiftKernel (X.Grp i) (X.Grp (i.val+1)) n) (hU : LiftSmoothKernel U)
    (a : X.LocHistory J n → LiftLabel (X.Grp (i.val+1)) n → ℝ)
    (ha : X.IsLocFuture (i.val+1) a) :
    let μ := X.locHistoryLaw (n := n) g b β J
    let Z := fun q => X.liftError g b β i U (a q)
    let z := fun q => Z q (q i.castSucc) (q i.succ)
    let F := fun q => liftAlong U (a q) (Z q) (q i.castSucc) (q i.succ)
    MemLp z 2 μ → Integrable F μ →
      lpNorm z 2 μ ^ 2 ≤ lpNorm F 1 μ := by
  intro μ Z z F hz hF
  have hD := reverse_smooth (n := n) (by omega) X g A b β i
    (fun k hk => hr k (by have := i.isLt; omega))
  have h1 := future_integral hn X g A b β hc hr i a ha
    (fun a q v => X.liftError g b β i U a q v ^ 2)
    ((jointDiv_measurable hU hD).pow_const 2) hz.integrable_sq
  have h2 := future_integral hn X g A b β hc hr i a ha
    (fun a q v => liftAlong U a (X.liftError g b β i U a) q v)
    (along_jointDiv_measurable hU hD) hF
  have he : (∫ q, z q ^ 2 ∂μ) = ∫ q, F q ∂μ := by
    rw [h1, h2]
    exact integral_congr_ae (ae_of_all _ fun q =>
      conditional_second hn X g A b β J hc hr i U hU (a q) (q i.succ))
  have hnorm : lpNorm z 2 μ = Real.sqrt (∫ q, z q ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hz.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, one_div]
    rw [← Real.sqrt_eq_rpow]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with q
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hnorm, Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _), he,
    lpNorm_one_eq_integral_norm hF.aestronglyMeasurable]
  exact (le_abs_self _).trans (norm_integral_le_integral_norm F)

end
end SigmaModel.LiftTwisted


