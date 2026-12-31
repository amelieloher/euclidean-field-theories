module

public import YMFlow.M1.Proofs.LocalFn.PolyK
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.PJ1

/-!
# LocalFn, helper: Taylor's formula for `G(exp A)` (Step 1 of the note)

For a smooth `G` of the links of `X` with `G(1) = 0` and `D^jG(1) = 0` for `1 ≤ j < k`:
`|G(exp A) - P_k(A)| ≤ C r^{k+1}` for `A` supported on `X` with `|A_e| ≤ r ≤ δ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow

variable {N : ℕ} {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}

theorem chart_zero (hG1 : G 1 = 0) : chart G X 1 0 = 0 := by
  unfold chart
  have : expMul (extendZero X (0 : X → Lie N)) (1 : Field ℤ (SU N)) = 1 := by
    funext e
    simp [expMul, extendZero, Lib.SUChart.expSU_zero']
  rw [this, hG1]

theorem chart_expField (A : Field ℤ (Lie N)) (hA : ∀ e, e ∉ X → A e = 0) :
    chart G X 1 (fun f : X => A f.1) = G (expField A) := by
  unfold chart
  congr 1
  funext e
  by_cases he : e ∈ X
  · simp [expMul, extendZero, expField, he]
  · simp [expMul, extendZero, expField, he, hA e he, Lib.SUChart.expSU_zero']

theorem polyK_eval {k : ℕ} {hk : k ≤ 4} {hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X}
    (A : Field ℤ (Lie N)) (hA : ∀ e, e ∉ X → A e = 0) :
    (polyK G X k hk hG).eval A = ((k.factorial : ℝ)⁻¹) *
      iteratedFDeriv ℝ k (chart G X 1) 0 (fun _ => fun f : X => A f.1) := by
  rw [Lib.Taylor.iteratedFDeriv_chart_eq, Lib.Poly.eval_eq_finite _ X hA, Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (by omega))]
  · refine Finset.sum_congr rfl fun es _ => ?_
    simp [polyK]
  · intro l _ hl
    refine Finset.sum_eq_zero fun es _ => ?_
    simp [polyK, hl]

theorem taylor_G {k : ℕ} {hk : k ≤ 4} {hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X} 
    (hG1 : G 1 = 0) (hder : ∀ j : ℕ, 1 ≤ j → j < k → derivForm G X j = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Field ℤ (Lie N)), (∀ e, e ∉ X → A e = 0) →
      ∀ r : ℝ, 0 ≤ r → r ≤ δ → (∀ e, ‖A e‖ ≤ r) →
        |G (expField A) - (polyK G X k hk hG).eval A| ≤ C * r ^ (k + 1) := by
  have hcd : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (chart G X 1) 0 :=
    (hG 1).of_le (by exact_mod_cast le_top)
  obtain ⟨ρ, hρ, C, hC⟩ := Lib.Taylor.taylor_line (chart G X 1) k hcd
  refine ⟨ρ, hρ, |C|, abs_nonneg _, fun A hA r hr hrρ hAr => ?_⟩
  set a : X → Lie N := fun f => A f.1 with ha
  have hna : ‖a‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).2 fun f => hAr f.1
  have h1 := hC a (hna.trans hrρ)
  have hsum : ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) *
      iteratedFDeriv ℝ j (chart G X 1) 0 (fun _ => a) =
      ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k (chart G X 1) 0 (fun _ => a) := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (by omega))]
    intro j hj hjk
    have hjk' : j < k := by have := Finset.mem_range.1 hj; omega
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      simp [iteratedFDeriv_zero_apply, chart_zero hG1]
    · have := Lib.Taylor.iteratedFDeriv_chart_eq (G := G) (X := X) j A
      rw [this]
      simp [hder j h0 hjk']
  rw [hsum] at h1
  rw [chart_expField A hA] at h1
  rw [polyK_eval A hA]
  refine h1.trans ?_
  calc C * ‖a‖ ^ (k + 1) ≤ |C| * ‖a‖ ^ (k + 1) := by gcongr; exact le_abs_self _
    _ ≤ |C| * r ^ (k + 1) := by gcongr

end YMFlow.M1.LocalFn
