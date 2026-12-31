module

public import YMFlow.M1.Proofs.Pointwise.HCurve2
public import YMFlow.M1.Proofs.Pointwise.HInt
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] {α : Type} [MeasurableSpace α]

/-- The family `M` moved along the curve by `s`. -/
noncomputable def shiftM (A : ι → Lie N) (s : ℝ) (M : ι → Lib.SUChart.Mat N) : ι → Lib.SUChart.Mat N :=
  fun e => NormedSpace.exp (Lib.SUChart.iota N (s • A e)) * M e

theorem iteratedDeriv_shift (γ : ℝ) (A : ι → Lie N) (M : ι → Lib.SUChart.Mat N) (s : ℝ) (k : ℕ) :
    iteratedDeriv k (fun σ : ℝ => gC γ A (σ, M)) s =
      iteratedDeriv k (fun τ : ℝ => gH N ι γ (τ • A, shiftM A s M)) 0 := by
  have e : (fun τ : ℝ => gH N ι γ (τ • A, shiftM A s M)) =
      fun τ => (fun σ : ℝ => gC γ A (σ, M)) (s + τ) := by
    funext τ
    simp only [gC, gH, shiftM, Pi.smul_apply]
    simp_rw [rrM_shift]
  have e2 := congrFun (iteratedDeriv_comp_const_add k (fun σ : ℝ => gC γ A (σ, M)) s) 0
  rw [e, e2]
  simp

omit [Fintype ι] in
theorem isSU_shiftM {M : ι → Lib.SUChart.Mat N}
    (hM : ∀ e, M e ∈ Set.range (fun W : SU N => (W : Lib.SUChart.Mat N))) (A : ι → Lie N) (s : ℝ) :
    ∀ e, shiftM A s M e ∈ Set.range (fun W : SU N => (W : Lib.SUChart.Mat N)) := by
  intro e
  obtain ⟨W, hW⟩ := hM e
  exact ⟨expSU (s • A e) * W, by simp only [shiftM]; rw [← hW]; rfl⟩

theorem aesm_iteratedDeriv_gC (P : Measure α) (γ : ℝ) {M : α → ι → Lib.SUChart.Mat N}
    (hM : AEStronglyMeasurable M P) (A : ι → Lie N) (s : ℝ) (k : ℕ) :
    AEStronglyMeasurable (fun x => iteratedDeriv k (fun σ : ℝ => gC γ A (σ, M x)) s) P := by
  have h := aestronglyMeasurable_iteratedFDeriv_slice (contDiff_gC (N := N) (ι := ι) γ A) M hM k s
  have hc : Continuous fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ => T (fun _ => 1) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)).continuous
  have := hc.comp_aestronglyMeasurable h
  simpa only [iteratedDeriv_eq_iteratedFDeriv] using this

theorem bound_iteratedDeriv_gC (γ : ℝ) (A : ι → Lie N) (s : ℝ) (k : ℕ) :
    ∃ B : ℝ, ∀ M : ι → Lib.SUChart.Mat N, (∀ e, M e ∈ Set.range (fun W : SU N => (W : Lib.SUChart.Mat N))) →
      |iteratedDeriv k (fun σ : ℝ => gC γ A (σ, M)) s| ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_slice (contDiff_gC (N := N) (ι := ι) γ A)
    (isCompact_closedBall (0 : ℝ) |s|) k
  refine ⟨B, fun M hM => ?_⟩
  have := hB M hM s (by simp)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at this
  exact this

/-- `G'(s)² - γ B S G(s)² ≤ G''(s) G(s)` for `G(s) = ∫ exp(-γ ∑ ρ(exp(s A_e) M_e(x))) dP`. -/
theorem curve_second (P : Measure α) [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 ≤ γ)
    {M : α → ι → Lib.SUChart.Mat N} (hM : AEStronglyMeasurable M P) (hS : IsSU M) (A : ι → Lie N) {Bm : ℝ}
    (hB : ∀ W : SU N, ‖iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N (W : Lib.SUChart.Mat N)) 0‖ ≤ Bm) (s : ℝ) :
    (iteratedDeriv 1 (fun σ : ℝ => ∫ x, gC γ A (σ, M x) ∂P) s) ^ 2 -
        γ * (Bm * ∑ e, ‖A e‖ ^ 2) * (∫ x, gC γ A (s, M x) ∂P) ^ 2 ≤
      iteratedDeriv 2 (fun σ : ℝ => ∫ x, gC γ A (σ, M x) ∂P) s * ∫ x, gC γ A (s, M x) ∂P := by
  obtain ⟨_, hform⟩ := curve_integral P γ hM hS A
  rw [hform s 1 (by norm_num), hform s 2 le_rfl]
  have hφ : AEStronglyMeasurable (fun x => gC γ A (s, M x)) P :=
    (contDiff_gC (N := N) (ι := ι) γ A).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hM)
  obtain ⟨Bp, hBp⟩ := bound_iteratedDeriv_gC (N := N) (ι := ι) γ A s 1
  obtain ⟨Bq, hBq⟩ := bound_iteratedDeriv_gC (N := N) (ι := ι) γ A s 2
  refine integral_cs P hφ (aesm_iteratedDeriv_gC P γ hM A s 1) (aesm_iteratedDeriv_gC P γ hM A s 2)
    (δ := Real.exp (-(|γ| * (2 * Fintype.card ι)))) (Bφ := Real.exp (|γ| * (2 * Fintype.card ι)))
    (Bp := Bp) (Bq := Bq) (Real.exp_pos _)
    (fun x => (gH_bounds (hS x) γ (s • A)).1) (fun x => (gH_bounds (hS x) γ (s • A)).2)
    (fun x => hBp _ (hS x)) (fun x => hBq _ (hS x)) fun x => ?_
  have h0 := iteratedDeriv_shift γ A (M x) s 0
  have h1 := iteratedDeriv_shift γ A (M x) s 1
  have h2 := iteratedDeriv_shift γ A (M x) s 2
  simp only [iteratedDeriv_zero] at h0
  rw [h0, h1, h2]
  have key := psi_second_le hγ A (shiftM A s (M x)) (Bm := Bm) fun e => by
    obtain ⟨W, hW⟩ := isSU_shiftM (hS x) A s e
    rw [← hW]
    exact hB W
  simp only [zero_smul] at key ⊢
  exact key

end YMFlow.M1.Pointwise
