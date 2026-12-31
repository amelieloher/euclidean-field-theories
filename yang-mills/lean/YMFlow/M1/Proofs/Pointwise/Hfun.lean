module

public import YMFlow.M1.Proofs.Pointwise.Mat
public import YMFlow.M1.Proofs.Pointwise.Param
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- `exp(-γ ∑_e r_e(a_e))` with `r_e(a) = ρ(exp(a) M_e)`, as a function of `(a, M)`. -/
noncomputable def gH (N : ℕ) (ι : Type) [Fintype ι] (γ : ℝ)
    (p : (ι → Lie N) × (ι → Lib.SUChart.Mat N)) : ℝ :=
  Real.exp (-(γ * ∑ e, Lib.SUChart.rrM N (p.2 e) (p.1 e)))

theorem contDiff_rrM_apply (e : ι) : ContDiff ℝ ∞ (fun p : (ι → Lie N) × (ι → Lib.SUChart.Mat N) =>
    Lib.SUChart.rrM N (p.2 e) (p.1 e)) := by
  have h1 : ContDiff ℝ ∞ (fun p : (ι → Lie N) × (ι → Lib.SUChart.Mat N) => (p.1 e, p.2 e)) :=
    (((contDiff_apply ℝ (Lie N) e).comp contDiff_fst)).prodMk
      ((contDiff_apply ℝ (Lib.SUChart.Mat N) e).comp contDiff_snd)
  exact ContDiff.comp (g := fun q : Lie N × Lib.SUChart.Mat N => Lib.SUChart.rrM N q.2 q.1)
    (f := fun p : (ι → Lie N) × (ι → Lib.SUChart.Mat N) => (p.1 e, p.2 e)) (Lib.SUChart.contDiff_rrM (N := N)) h1

theorem contDiff_gH (γ : ℝ) : ContDiff ℝ ∞ (gH N ι γ) := by
  have h1 : ContDiff ℝ ∞ (fun p : (ι → Lie N) × (ι → Lib.SUChart.Mat N) =>
      ∑ e, Lib.SUChart.rrM N (p.2 e) (p.1 e)) := ContDiff.sum fun e _ => contDiff_rrM_apply e
  exact Real.contDiff_exp.comp (contDiff_const.mul h1).neg

/-- Uniform bounds on the derivatives in `a` of a smooth `g(a, M)` for `a` in a compact set and `M`
a family of elements of `SU(N)`. -/
theorem exists_bound_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × (ι → Lib.SUChart.Mat N) → ℝ} (hg : ContDiff ℝ ∞ g) {K : Set E} (hK : IsCompact K) (n : ℕ) :
    ∃ B : ℝ, ∀ (M : ι → Lib.SUChart.Mat N), (∀ e, M e ∈ Set.range (fun W : SU N => (W : Lib.SUChart.Mat N))) →
      ∀ a ∈ K, ‖iteratedFDeriv ℝ n (fun x => g (x, M)) a‖ ≤ B := by
  have h1 : Continuous fun p : E × (ι → Lib.SUChart.Mat N) => iteratedFDeriv ℝ n g p :=
    hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hc : Continuous fun p : E × (ι → Lib.SUChart.Mat N) => ‖iteratedFDeriv ℝ n (fun x => g (x, p.2)) p.1‖ := by
    have h2 : ∀ p : E × (ι → Lib.SUChart.Mat N), iteratedFDeriv ℝ n (fun x => g (x, p.2)) p.1 =
        (iteratedFDeriv ℝ n g p).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ E (ι → Lib.SUChart.Mat N)) := fun p =>
      Lib.Taylor.iteratedFDeriv_fst_slice hg n p.1 p.2
    simp_rw [h2]
    exact continuous_norm.comp ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E (ι → Lib.SUChart.Mat N))).continuous.comp h1)
  have hK' : IsCompact (K ×ˢ
      Set.pi Set.univ (fun _ : ι => Set.range (fun W : SU N => (W : Lib.SUChart.Mat N)))) :=
    hK.prod (isCompact_univ_pi fun _ => isCompact_range continuous_subtype_val)
  obtain ⟨B, hB⟩ := hK'.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun M hM a ha => by simpa using hB (a, M) ⟨ha, fun e _ => hM e⟩⟩

/-- Uniform bounds on the derivatives of `a ↦ gH (a, M)` on the closed unit ball, for `M` a family of
elements of `SU(N)`. -/
theorem exists_bound_gH (γ : ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ (M : ι → Lib.SUChart.Mat N), (∀ e, M e ∈ Set.range (fun W : SU N => (W : Lib.SUChart.Mat N))) →
      ∀ a : ι → Lie N, ‖a‖ ≤ 1 →
        ‖iteratedFDeriv ℝ n (fun x => gH N ι γ (x, M)) a‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_slice (contDiff_gH (N := N) (ι := ι) γ)
    (isCompact_closedBall (0 : ι → Lie N) 1) n
  exact ⟨B, fun M hM a ha => hB M hM a (by simpa using ha)⟩

end YMFlow.M1.Pointwise
