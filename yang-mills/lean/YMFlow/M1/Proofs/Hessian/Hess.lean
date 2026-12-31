module

public import YMFlow.M1.Proofs.Hessian.Dens
public import YMFlow.M1.Proofs.Hessian.Engine

/-!
# Hessian, helper: the hypotheses of the differentiation under the integral sign
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem aesm_clm_of_single {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : X → (Fin 2 → ℝ) →L[ℝ] ℝ} (h : ∀ j, Measurable fun x => L x (Pi.single j 1)) :
    AEStronglyMeasurable L μ := by
  have e : L = fun x => ∑ j, (L x (Pi.single j 1)) • (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ) := by
    funext x
    ext v
    have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin 2 → ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp [mul_comm]
  rw [e]
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact ((h j).aestronglyMeasurable).smul_const _

section Abstract

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type*} [MeasurableSpace Y]

theorem rho_nonneg' (U : SU N) : 0 ≤ rho U := (rho_mem_Icc U).1

theorem Gs_tauq_nonneg (s : ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (q : ι → SU N)
    (t : Fin 2 → ℝ) : 0 ≤ Gs (tauq N s q) b e X t := by
  rw [Gs_tauq]
  exact Finset.sum_nonneg fun f _ => rho_nonneg' _

/-- The constant bounding the derivatives of the exponent. -/
def Mb (N : ℕ) (s : ℝ) : ℝ := 2 * (N * (Real.sqrt N * s) + N * (Real.sqrt N * s) ^ 2)

theorem Mb_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Mb N s := by unfold Mb; positivity

omit [MeasurableSpace Y] in
theorem DR_Gs {s : ℝ} (hs : TBounds N s) (q : Y → ι → SU N) (b : ι → Lie N) (e : Fin 2 → ι)
    (X : Fin 2 → Lie N) (t : Fin 2 → ℝ) (x : Y) :
    DR (fun t x => Gs (tauq N s (q x)) b e X t) t x = dGL (tauq N s (q x)) b e X t :=
  (hasFDerivAt_Gs (fun f => tauq_contDiff hs (q x) f) b e X t).fderiv

omit [MeasurableSpace Y] in
theorem D2c_Gs {s : ℝ} (hs : TBounds N s) (q : Y → ι → SU N) (b : ι → Lie N) (e : Fin 2 → ι)
    (X : Fin 2 → Lie N) (j : Fin 2) (t : Fin 2 → ℝ) (x : Y) :
    D2c (fun t x => Gs (tauq N s (q x)) b e X t) j t x = d2GL (tauq N s (q x)) b e X j t := by
  have : (fun t => DR (fun t x => Gs (tauq N s (q x)) b e X t) t x (Pi.single j 1)) =
      fun t => dGL (tauq N s (q x)) b e X t (Pi.single j 1) :=
    funext fun t => by rw [DR_Gs hs q b e X]
  unfold D2c
  rw [this]
  exact (hasFDerivAt_dGs (fun f => tauq_contDiff hs (q x) f) b e X j t).fderiv

theorem eng_of {μ : Measure Y} {w : Y → ℝ} {α s : ℝ} (hs : TBounds N s) (hs0 : 0 ≤ s)
    (q : Y → ι → SU N) (hq : Measurable q) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hw0 : ∀ x, 0 ≤ w x) (hw : Measurable w) (hwi : Integrable w μ)
    (hα : 0 ≤ α) :
    Eng μ w α (fun t x => Gs (tauq N s (q x)) b e X t) (Mb N s) := by
  have hm1 : 0 ≤ (N : ℝ) * (Real.sqrt N * s) := by positivity
  have hm2 : 0 ≤ (N : ℝ) * (Real.sqrt N * s) ^ 2 := by positivity
  have hDR := fun t x => DR_Gs hs q b e X t x
  have hD2 := fun j t x => D2c_Gs hs q b e X j t x
  refine ⟨hw0, hw, hwi, hα, Mb_nonneg hs0, fun t x => Gs_tauq_nonneg _ _ _ _ _ _,
    fun x => contDiff_Gs (fun f => tauq_contDiff hs (q x) f) b e X, fun t => ?_, fun t => ?_,
    fun j t => ?_, fun t x => ?_, fun j t x => ?_⟩
  · exact (continuous_Gs_tauq b e X t).measurable.comp hq
  · refine aesm_clm_of_single fun j => ?_
    simp_rw [hDR, dGL_single]
    refine Measurable.neg (Finset.measurable_sum _ fun f _ => ?_)
    exact (continuous_fderiv_tauq hs _ _ f).measurable.comp hq
  · refine aesm_clm_of_single fun a => ?_
    simp_rw [hD2, d2GL_single]
    refine Measurable.neg (Finset.measurable_sum _ fun f _ => ?_)
    exact (continuous_fderiv2_tauq hs _ _ _ f).measurable.comp hq
  · rw [hDR]
    refine (norm_le_of_single (by positivity) fun j =>
      abs_dGL_single_le b e X (fun f Y Z hZ => (bounds_tauq hs (q x) f Y).1 Z hZ) hX t j).trans ?_
    unfold Mb; nlinarith
  · rw [hD2]
    refine (norm_le_of_single (by positivity) fun a =>
      abs_d2GL_single_le b e X (fun f Y Z Z' hZ hZ' => (bounds_tauq hs (q x) f Y).2 Z Z' hZ hZ')
        hX t j a).trans ?_
    unfold Mb; nlinarith

end Abstract

theorem measurable_Qp (F : Flow K) (hm1 : F.Def (m + 1)) : Measurable (Qp F hm1) :=
  K.Q_meas (F.side_succ hm1)

theorem continuous_cc (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Continuous (cc S V) := by
  unfold cc
  refine continuous_finsetSum _ fun f _ => Continuous.sub ?_ ?_
  · exact (continuous_rho N).comp (continuous_const.mul ((continuous_apply f).inv))
  · exact (continuous_rho N).comp (continuous_const.mul ((continuous_apply f).inv))

theorem abs_cc_le (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
    (q : Field (Torus (F.side (m + 1))) (SU N)) :
    |cc S V q| ≤ 2 * Fintype.card (Link (Torus (F.side (m + 1)))) := by
  unfold cc
  calc |∑ f, (rho (S.Vof (S.Bfld V) V f * (q f)⁻¹) - rho (expSU (S.s • S.Bfld V f) * (q f)⁻¹))|
      ≤ ∑ f, |rho (S.Vof (S.Bfld V) V f * (q f)⁻¹) - rho (expSU (S.s • S.Bfld V f) * (q f)⁻¹)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f : Link (Torus (F.side (m + 1))), (2 : ℝ) := Finset.sum_le_sum fun f _ => by
        have h1 := rho_mem_Icc (S.Vof (S.Bfld V) V f * (q f)⁻¹)
        have h2 := rho_mem_Icc (expSU (S.s • S.Bfld V f) * (q f)⁻¹)
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    _ = 2 * Fintype.card (Link (Torus (F.side (m + 1)))) := by simp [mul_comm]

end YMFlow.M1.Hessian
