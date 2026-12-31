module

public import YMFlow.M2.Proofs.FormalZ.Lim3
public import YMFlow.Lib.Majorant.Majorant01

/-!
# x.formalz, helper: `FormalZ.PartLim`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Function Filter

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- Dominated convergence for the anchored norm of a family. -/
theorem FN_tendsto_zero {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (Fs : ℕ → (d : ℕ) → (Fin d → X × LieIdx N) → ℝ)
    (E : (d : ℕ) → Lib.Majorant.EK X N d) (hE : Lib.Majorant.FN pos ν E ≠ ⊤) (hb : ∀ m d s, ‖Fs m d s‖ₑ ≤ E d s)
    (hlim : ∀ d s, Tendsto (fun m => Fs m d s) atTop (𝓝 0)) :
    Tendsto (fun m => Lib.Majorant.FN pos ν (fun d s => ‖Fs m d s‖ₑ)) atTop (𝓝 0) := by
  set a : ℕ → (Σ d, Fin d → X × LieIdx N) → ℝ≥0∞ := fun m p => Lib.Majorant.wt pos ν 0 p.2 * ‖Fs m p.1 p.2‖ₑ
  set U : (Σ d, Fin d → X × LieIdx N) → ℝ≥0∞ := fun p => Lib.Majorant.wt pos ν 0 p.2 * E p.1 p.2
  have hU : ∑' p, U p ≠ ⊤ := by
    rw [ENNReal.tsum_sigma']
    exact hE
  have haU : ∀ m p, a m p ≤ U p := fun m p => mul_le_mul' le_rfl (hb m _ _)
  have hfin : ∀ m p, a m p ≠ ⊤ := fun m p =>
    ne_top_of_le_ne_top (ENNReal.ne_top_of_tsum_ne_top hU p) (haU m p)
  have hsum : ∀ m, Summable fun p => (a m p).toReal := fun m =>
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun p => ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hU p) (haU m p)) (ENNReal.summable_toReal hU)
  have heq : ∀ m, Lib.Majorant.FN pos ν (fun d s => ‖Fs m d s‖ₑ) = ENNReal.ofReal (∑' p, (a m p).toReal) := by
    intro m
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) (hsum m)]
    simp only [ENNReal.ofReal_toReal (hfin m _)]
    unfold Lib.Majorant.FN Lib.Majorant.AN
    rw [ENNReal.tsum_sigma']
  simp only [heq]
  have hR : Tendsto (fun m => ∑' p, (a m p).toReal) atTop (𝓝 (∑' _p : (Σ d, Fin d → X × LieIdx N), (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun p => (U p).toReal) (ENNReal.summable_toReal hU)
      (fun p => ?_) (Eventually.of_forall fun m p => ?_)
    · have e : (fun m => (a m p).toReal) = fun m => (Lib.Majorant.wt pos ν 0 p.2).toReal * ‖Fs m p.1 p.2‖ := by
        funext m
        simp [a, ENNReal.toReal_mul]
      rw [e]
      simpa using ((hlim p.1 p.2).norm).const_mul (Lib.Majorant.wt pos ν 0 p.2).toReal
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hU p) (haU m p)
  rw [tsum_zero] at hR
  simpa using ENNReal.tendsto_ofReal hR

theorem YBound_le_of {Fi Co : Type} {pos : Fi ⊕ Co → Pt ℤ} {r : ℝ} {Ψ : Lib.Majorant.EF Fi Co N} {YB YB' : ℝ≥0∞}
    (h : Lib.Majorant.YBound pos r Ψ YB) (hle : YB ≤ YB') : Lib.Majorant.YBound pos r Ψ YB' := fun e y α => (h e y α).trans hle

end YMFlow.M2.Proofs.FormalZ
