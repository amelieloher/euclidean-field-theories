module

public import YMFlow.M1.Proofs.Pointwise.Hfun
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor03

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] {α : Type} [MeasurableSpace α]

/-- `Φ(a) = ∫ exp(-γ ∑_e ρ(exp(a_e) M_e(x))) dP(x)`. -/
noncomputable def Phi (P : Measure α) (γ : ℝ) (M : α → ι → Lib.SUChart.Mat N) (a : ι → Lie N) : ℝ :=
  ∫ x, gH N ι γ (a, M x) ∂P

/-- `M x e` is a matrix of `SU(N)`. -/
def IsSU (M : α → ι → Lib.SUChart.Mat N) : Prop := ∀ x e, M x e ∈ Set.range (fun W : SU N => (W : Lib.SUChart.Mat N))

theorem rrM_mem_Icc (W : SU N) (Y : Lie N) : 0 ≤ Lib.SUChart.rrM N (W : Lib.SUChart.Mat N) Y ∧ Lib.SUChart.rrM N (W : Lib.SUChart.Mat N) Y ≤ 2 := by
  rw [← Lib.SUChart.rho_expSU_mul]
  exact rho_mem_Icc _

theorem gH_bounds {M : ι → Lib.SUChart.Mat N} (hM : ∀ e, M e ∈ Set.range (fun W : SU N => (W : Lib.SUChart.Mat N)))
    (γ : ℝ) (a : ι → Lie N) :
    Real.exp (-(|γ| * (2 * Fintype.card ι))) ≤ gH N ι γ (a, M) ∧
      gH N ι γ (a, M) ≤ Real.exp (|γ| * (2 * Fintype.card ι)) := by
  have h : ∀ e, 0 ≤ Lib.SUChart.rrM N (M e) (a e) ∧ Lib.SUChart.rrM N (M e) (a e) ≤ 2 := fun e => by
    obtain ⟨W, hW⟩ := hM e
    rw [← hW]; exact rrM_mem_Icc W (a e)
  have hs0 : 0 ≤ ∑ e, Lib.SUChart.rrM N (M e) (a e) := Finset.sum_nonneg fun e _ => (h e).1
  have hs2 : ∑ e, Lib.SUChart.rrM N (M e) (a e) ≤ 2 * Fintype.card ι := by
    calc _ ≤ ∑ _e : ι, (2 : ℝ) := Finset.sum_le_sum fun e _ => (h e).2
      _ = _ := by simp [mul_comm]
  unfold gH
  constructor <;> refine Real.exp_le_exp.2 ?_ <;>
    nlinarith [neg_abs_le γ, le_abs_self γ, abs_nonneg γ]

theorem Phi_pos (P : Measure α) [IsProbabilityMeasure P] (γ : ℝ) {M : α → ι → Lib.SUChart.Mat N}
    (hM : AEStronglyMeasurable M P) (hS : IsSU M) (a : ι → Lie N) : 0 < Phi P γ M a := by
  have hm : AEStronglyMeasurable (fun x => gH N ι γ (a, M x)) P :=
    (contDiff_gH (N := N) (ι := ι) γ).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hM)
  have h0 : ∀ x, 0 < gH N ι γ (a, M x) := fun x => Real.exp_pos _
  have hb : ∀ x, gH N ι γ (a, M x) ≤ Real.exp (|γ| * (2 * Fintype.card ι)) :=
    fun x => (gH_bounds (hS x) γ a).2
  have hi : Integrable (fun x => gH N ι γ (a, M x)) P :=
    Integrable.of_bound hm (Real.exp (|γ| * (2 * Fintype.card ι)))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (h0 x)]; exact hb x)
  exact (integral_pos_iff_support_of_nonneg (fun x => (h0 x).le) hi).2 (by
    have : Function.support (fun x => gH N ι γ (a, M x)) = Set.univ :=
      Set.eq_univ_of_forall fun x => (h0 x).ne'
    rw [this]; simp)

theorem Phi_smooth (P : Measure α) [IsProbabilityMeasure P] (γ : ℝ) {M : α → ι → Lib.SUChart.Mat N}
    (hM : AEStronglyMeasurable M P) (hS : IsSU M) (n : ℕ) :
    ContDiffOn ℝ n (Phi P γ M) (Metric.ball 0 1) ∧
      ∀ a ∈ Metric.ball (0 : ι → Lie N) 1, ∀ k ≤ n, iteratedFDeriv ℝ k (Phi P γ M) a =
        ∫ x, iteratedFDeriv ℝ k (fun b => gH N ι γ (b, M x)) a ∂P := by
  refine Lib.Taylor.param_contDiff (ι → Lie N) P (Metric.ball 0 1) Metric.isOpen_ball n ℝ
    (fun a x => gH N ι γ (a, M x)) (fun x => ?_) (fun k _ a _ => ?_) (fun k _ => ?_)
  · exact (contDiff_gH (N := N) (ι := ι) γ).comp (contDiff_id.prodMk contDiff_const)
  · exact aestronglyMeasurable_iteratedFDeriv_slice (contDiff_gH (N := N) (ι := ι) γ) M hM k a
  · obtain ⟨B, hB⟩ := exists_bound_gH (N := N) (ι := ι) γ k
    exact ⟨B, fun x a ha => hB (M x) (hS x) a (mem_ball_zero_iff.1 ha).le⟩

end YMFlow.M1.Pointwise
