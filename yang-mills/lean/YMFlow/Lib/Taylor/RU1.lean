module

public import YMFlow.Lib.Taylor.RQ2

/-!
# YMFlow.Lib.Taylor.RU1

Library subject `Taylor`: a declaration used by other proofs and the proof declaration
it needs, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Reproduction.Homog` (`dirDeriv_eq_dirLin`)
- `YMFlow.M3.Proofs.Reproduction.Limits` (`dirDeriv_congr_const`)
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace YMFlow.Lib.Taylor

variable {N : ℕ} {L : ℕ+}

theorem dirDeriv_eq_dirLin (F : Field (Torus L) (Lie N) → ℝ) {l : ℕ} (es : Fin l → Link (Torus L))
    (Ys : Fin l → Lie N) :
    dirDeriv F 0 es Ys = iteratedFDeriv ℝ l (F ∘ YMFlow.Lib.Taylor.dirLin es Ys) 0 fun i => Pi.single i 1 := by
  unfold dirDeriv
  congr 2
  funext t
  simp [YMFlow.Lib.Taylor.dirLin_apply]


/-- Functions which differ by a constant near `0` have the same derivatives of positive order there. -/
theorem dirDeriv_congr_const {f g : Field (Torus L) (Lie N) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {r k : ℝ} (hr : 0 < r)
    (hfg : ∀ B, ‖B‖ ≤ r → f B = g B + k) {l : ℕ} (hl : 1 ≤ l) (es : Fin l → Link (Torus L))
    (Ys : Fin l → Lie N) : dirDeriv f 0 es Ys = dirDeriv g 0 es Ys := by
  rw [dirDeriv_eq_dirLin, dirDeriv_eq_dirLin]
  set Lm := YMFlow.Lib.Taylor.dirLin es Ys
  have hev : f ∘ Lm =ᶠ[𝓝 0] fun t => g (Lm t) + k := by
    have hc : Tendsto Lm (𝓝 0) (𝓝 0) := by
      simpa using Lm.continuous.tendsto (0 : Fin l → ℝ)
    filter_upwards [hc (Metric.closedBall_mem_nhds (0 : Field (Torus L) (Lie N)) hr)] with t ht
    exact hfg _ (mem_closedBall_zero_iff.1 ht)
  rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
  have hgL : ContDiffAt ℝ l (fun t => g (Lm t)) 0 :=
    ((hg.comp Lm.contDiff).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [fun_iteratedFDeriv_add_apply hgL (contDiffAt_const (c := k)),
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  rfl


end YMFlow.Lib.Taylor
