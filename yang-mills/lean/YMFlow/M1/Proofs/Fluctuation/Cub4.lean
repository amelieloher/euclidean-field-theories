module

public import YMFlow.M1.Proofs.Fluctuation.Cub3
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus01

/-!
# `|K̂' - K̂₀| ≤ C|k|³` for every real `k` (helper of Fluctuation)

Outside `[-π,π]⁴` both symbols are bounded and `|k| > π`; at `k = 0` by continuity.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix

theorem mnorm_symb_le {X : Kern} {S : ℝ} (hr : Lib.Misc.RowB X S) (hS : 0 ≤ S) (k : Dir → ℝ) :
    mnorm (X.symbolK k) ≤ S :=
  Lib.Misc.mnorm_le hS fun i j => by
    rw [Lib.Torus.symbolK_apply]
    have hinj : Function.Injective fun z : Pt ℤ => ((z, j) : Link ℤ) :=
      fun _ _ h => (Prod.mk.inj h).1
    have hn : ∀ z : Pt ℤ, ‖(X (0, i) (z, j) : ℂ) * ewave k z‖ = |X (0, i) (z, j)| := fun z => by
      rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsl : Summable fun z : Pt ℤ => |X (0, i) (z, j)| := (hr (0, i)).1.comp_injective hinj
    calc ‖∑' z, (X (0, i) (z, j) : ℂ) * ewave k z‖ ≤ ∑' z : Pt ℤ, |X (0, i) (z, j)| := by
          refine (norm_tsum_le_tsum_norm (hsl.congr fun z => (hn z).symm)).trans
            (le_of_eq (tsum_congr hn))
      _ ≤ ∑' e', |X (0, i) e'| :=
          tsum_comp_le_tsum_of_inj (f := fun e' => |X (0, i) e'|) (hr (0, i)).1
            (fun _ => abs_nonneg _) hinj
      _ ≤ S := (hr (0, i)).2

theorem cont_K0 : Continuous symbolK0 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [symbolK0, hsq, hvec, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  fun_prop

theorem cont_kEuc : Continuous kEuc := by
  unfold kEuc
  fun_prop

theorem cont_mnorm {F : (Dir → ℝ) → Matrix Dir Dir ℂ} (hF : Continuous F) :
    Continuous fun k => mnorm (F k) := by
  unfold mnorm
  exact continuous_norm.comp hF

/-- The bound extends from `k ≠ 0` to `k = 0` by continuity. -/
theorem extend_zero {f g : (Dir → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k, k ≠ 0 → f k ≤ g k) (k : Dir → ℝ) : f k ≤ g k := by
  have hT : IsClosed {k | f k ≤ g k} := isClosed_le hf hg
  have hsub : ({0}ᶜ : Set (Dir → ℝ)) ⊆ {k | f k ≤ g k} := fun k hk => h k hk
  have := hT.closure_subset_iff.2 hsub
  rw [(dense_compl_singleton (0 : Dir → ℝ)).closure_eq] at this
  exact this (Set.mem_univ k)

end YMFlow.M1.Fluctuation
