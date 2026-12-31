module

public import YMFlow.Defs.Admissible
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# x.pertlimits, helper: the bounds of part (ii) of d.admissible for `K_m`, uniformly in `m` (08:392)

From l.km (ii): the quadratic bounds are those of (e.class); `|K̂_m(k) - K̂_0(k)| ≤ C|k|⁴` gives the bound `C'‖k‖³` for
`‖k‖ ≤ 1`, and for `‖k‖ ≥ 1` the symbols are bounded (`|K̂_m| ≤ C` from the extension to the strip, `|K̂_0| ≤ 20`; copied
from the M2 proof of l.km).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertLimits

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The symbol bound of d.admissible (ii) from the bound of order four and the boundedness. -/
theorem symbol_bound {C : ℝ} (hC : 0 < C) {M : Matrix Dir Dir ℂ} (k : Dir → ℝ)
    (h4 : mnorm (M - symbolK0 k) ≤ C * kEuc k ^ 4) (hb : mnorm M ≤ C) :
    mnorm (M - symbolK0 k) ≤ (16 * C + 20) * ‖k‖ ^ 3 := by
  have h0 : 0 ≤ ‖k‖ := norm_nonneg k
  rcases le_total ‖k‖ 1 with hk | hk
  · have h2 : kEuc k ^ 4 ≤ (2 * ‖k‖) ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Lib.Misc.kEuc_le_two_norm k) 4
    have h3 : 0 ≤ ‖k‖ ^ 3 := by positivity
    have h5 : ‖k‖ ^ 4 ≤ ‖k‖ ^ 3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right h3 hk
    calc mnorm (M - symbolK0 k) ≤ C * kEuc k ^ 4 := h4
      _ ≤ C * (2 * ‖k‖) ^ 4 := mul_le_mul_of_nonneg_left h2 hC.le
      _ = 16 * C * ‖k‖ ^ 4 := by ring
      _ ≤ 16 * C * ‖k‖ ^ 3 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ (16 * C + 20) * ‖k‖ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
  · have h1 : 1 ≤ ‖k‖ ^ 3 := one_le_pow₀ hk
    have h2 := (Lib.Misc.mnorm_sub M (symbolK0 k)).trans (add_le_add hb (Lib.Misc.mnorm_K0_le k))
    nlinarith

/-- The bounds of part (ii) of d.admissible hold for all local terms with the kernels `K_m`, with one constant. -/
theorem sdb_uniform {K : Construction N ε} (hKm : KmAll.Stmt N ε K) : ∃ cK C : ℝ, 0 < cK ∧
    ∀ (m : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (W : LocalTerms N c Cj), W.kernel = Kseq K.params m → c ≤ cK →
      SecondDerivBounds W C := by
  obtain ⟨-, -, cK, ν, C, hcK, -, hν, hC, hB, -⟩ := hKm
  refine ⟨cK, max cK⁻¹ (16 * C + 20), hcK, fun m c Cj W hk hc => ⟨fun A => ?_, fun k => ?_⟩⟩
  · obtain ⟨a, b⟩ := (hB m 0).1.2.1.quad_bounds A
    have hcs := Lib.Resolvent.curlSq_nonneg A
    rw [hk]
    exact ⟨(mul_le_mul_of_nonneg_right hc hcs).trans a,
      b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hcs)⟩
  · obtain ⟨-, -, -, hS, ⟨Kc, Kh, -, -, hb, -, hr⟩, -⟩ := (hB m 0).1
    have hstrip : realK k ∈ stripS (4 * ν) := fun α => by
      simp only [realK, Complex.ofReal_im, abs_zero]
      positivity
    have h1 : mnorm ((Kseq K.params m).symbolK k) ≤ C := by
      rw [← (hr k).1]
      exact (hb _ hstrip).2
    rw [LocalTerms.symbol_eq_symbolK, hk]
    exact (symbol_bound hC k (hS k).2.2 h1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ## The kernel of a family with a scalar second derivative (copied from the M2 proof of x.pertstep) -/

end YMFlow.M2.Proofs.PertLimits
