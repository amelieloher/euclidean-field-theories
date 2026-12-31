module

public import YMFlow.M1.Proofs.Fluctuation.Part2c
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# The entry norm of `4 × 4` matrices; `|h(k)|²` against `|k|²` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-- The entries of `0 ≤ M ≤ λ` are at most `λ`. -/
theorem mnorm_psd {M : Matrix Dir Dir ℂ} (hM : M.PosSemidef) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl : ∀ x, Lib.Torus.qf M x ≤ lam * Lib.Torus.nsq x) : mnorm M ≤ lam := by
  refine Lib.Misc.mnorm_le hl0 fun i j => ?_
  have h := Lib.Misc.psd_cs hM (Pi.single i 1) (Pi.single j 1)
  rw [Lib.Misc.single_form] at h
  have hi := hl (Pi.single i 1)
  have hj := hl (Pi.single j 1)
  rw [Lib.Torus.nsq_single, mul_one] at hi hj
  have hi0 : 0 ≤ Lib.Torus.qf M (Pi.single i 1) := (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg _)).1
  have hj0 : 0 ≤ Lib.Torus.qf M (Pi.single j 1) := (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg _)).1
  have h2 : ‖M i j‖ ^ 2 ≤ lam ^ 2 := h.trans (by unfold Lib.Torus.qf at hi hj hi0 hj0; nlinarith)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hl0 two_ne_zero).1 h2

theorem mnorm_piOf (h : Dir → ℂ) : mnorm (piOf h) ≤ 1 :=
  mnorm_psd (Lib.Misc.piOf_psd h) zero_le_one fun x => by rw [Lib.Torus.qf_piOf, one_mul]; exact Lib.Torus.nsq_piOf_le h x

/-! ## `|h(k)|²` and `|k|²` -/

theorem kEuc_gt {k : Dir → ℝ} (hk : k ∉ kbox) : Real.pi < kEuc k := by
  have : ∃ i, Real.pi < |k i| := by
    by_contra hne
    push Not at hne
    exact hk ⟨fun i => (abs_le.1 (hne i)).1, fun i => (abs_le.1 (hne i)).2⟩
  obtain ⟨i, hi⟩ := this
  rw [kEuc, Real.lt_sqrt Real.pi_pos.le]
  calc Real.pi ^ 2 < |k i| ^ 2 := pow_lt_pow_left₀ hi Real.pi_pos.le two_ne_zero
    _ = k i ^ 2 := sq_abs _
    _ ≤ ∑ j, k j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)

end YMFlow.M1.Fluctuation
