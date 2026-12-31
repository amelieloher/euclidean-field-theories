module

public import YMFlow.M1.Proofs.Pointwise.HFlow
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)]

namespace EnergyRep

variable {H : Field R (SU N) → ℝ} {γ : ℝ}

theorem isCk (hr : EnergyRep H γ) : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) H Finset.univ := by
  obtain ⟨α, _, P, W, K0, hK, hP, hW, hH⟩ := hr
  exact H_isCk hK P hW hH

omit [DecidableEq R] in
theorem dependsOn_univ (H : Field R (SU N) → ℝ) :
    DependsOn H ((Finset.univ : Finset (Link R)) : Set (Link R)) :=
  fun _ _ h => congrArg H (funext fun e => h e (Finset.mem_coe.2 (Finset.mem_univ e)))

theorem curve (hr : EnergyRep H γ) (hγ : 0 ≤ γ) {Bm : ℝ}
    (hB : ∀ V : SU N, ‖iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (U : Field R (SU N)) (A : Field R (Lie N)) :
    ContDiff ℝ 2 (fun s : ℝ => H (expMul (s • A) U)) ∧
      ∀ s, iteratedDeriv 2 (fun s : ℝ => H (expMul (s • A) U)) s ≤
        γ * (Bm * ∑ e, ‖A e‖ ^ 2) := by
  obtain ⟨α, _, P, W, K0, hK, hP, hW, hH⟩ := hr
  exact H_curve hK P hγ hW hH hB U A

theorem derivX_bound (hr : EnergyRep H γ) (hγ : 1 ≤ γ) {j : ℕ} (hj : 1 ≤ j) {Bm : ℝ} (hBm : 1 ≤ Bm)
    (hB : ∀ (V : SU N) (n : ℕ), n ≤ j → ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (U : Field R (SU N)) (es : Fin j → Link R) {i : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (At : Fin i → ↥(Finset.univ : Finset (Link R)) → Lie N) (hA : ∀ l e, ‖At l e‖ ≤ 1)
    (hA0 : ∀ l (e : ↥(Finset.univ : Finset (Link R))), e.1 ∉ Set.range es → At l e = 0) :
    |derivX H Finset.univ U i At| ≤ Dlog j Bm * γ ^ j := by
  obtain ⟨α, _, P, W, K0, hK, hP, hW, hH⟩ := hr
  exact H_derivX_bound hK P hγ hW hH hj hBm hB U es hi1 hij At hA hA0

end EnergyRep

end YMFlow.M1.Pointwise
