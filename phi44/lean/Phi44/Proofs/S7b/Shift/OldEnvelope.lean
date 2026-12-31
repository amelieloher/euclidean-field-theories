module

public import Phi44.Proofs.S7b.Shift.Kernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The entry norms of the old difference, before contraction with the
transfer columns (paper lines 1622–1626). -/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

omit [NeZero N] in
private theorem shift_env_kernel_nonneg (r : ℝ) (x y : TorusSite N) : 0 ≤ shiftKernel r x y :=
  Real.exp_nonneg _

/-- An entrywise variation envelope gives the corresponding (L^p)
envelope with the norm of the growing factor at each site. -/
theorem shift_old_envelope_lp {p : ℝ≥0∞} (hp : 1 ≤ p) {r B : ℝ} (hB : 0 ≤ B)
    (w g : TorusField N) (hw : ∀ a, 0 ≤ w a)
    (he : ∀ u : TorusSite N, MemLp (fun z => Real.exp |z u|) p μ)
    (hg : ∀ u : TorusSite N, lpNorm (fun z => Real.exp |z u|) p μ ≤ g u)
    (x y : TorusSite N) {F : TorusField N → ℝ} (hF : AEStronglyMeasurable F μ)
    (hdom : ∀ z, |F z| ≤ B * envGrowth r w ![x, y] z) :
    MemLp F p μ ∧ lpNorm F p μ ≤ B * ∑ a, w a * shiftKernel r a x * shiftKernel r a y *
      ∑ u, shiftKernel r a u * g u := by
  let c (a u : TorusSite N) := B * (w a * shiftKernel r a x * shiftKernel r a y) * shiftKernel r a u
  let G (a u : TorusSite N) := fun z : TorusField N => c a u * Real.exp |z u|
  have hc (a u) : 0 ≤ c a u := by
    exact mul_nonneg (mul_nonneg hB (mul_nonneg (mul_nonneg (hw a) (shift_env_kernel_nonneg _ _ _))
      (shift_env_kernel_nonneg _ _ _))) (shift_env_kernel_nonneg _ _ _)
  have heq (z : TorusField N) : B * envGrowth r w ![x, y] z = (∑ a, ∑ u, G a u) z := by
    unfold envGrowth G c shiftKernel
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, Real.exp_add,
      Finset.sum_apply, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun u _ => by ring
  have hm (a u) : MemLp (G a u) p μ := (he u).const_mul _
  have hm₁ (a) : MemLp (∑ u, G a u) p μ := memLp_finsetSum' _ fun u _ => hm a u
  have hm₂ : MemLp (∑ a, ∑ u, G a u) p μ := memLp_finsetSum' _ fun a _ => hm₁ a
  have hpw (z) : ‖F z‖ ≤ (∑ a, ∑ u, G a u) z := Real.norm_eq_abs _ ▸ (heq z ▸ hdom z)
  refine ⟨hm₂.mono' hF (Filter.Eventually.of_forall hpw), ?_⟩
  apply (lpNorm_mono_real hm₂ hpw).trans
  apply (lpNorm_sum_le (fun a _ => hm₁ a) hp).trans
  refine (sum_le_sum (fun a _ => lpNorm_sum_le (fun u _ => hm a u) hp)).trans ?_
  simp only [mul_sum]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro u _
  calc
    _ = c a u * lpNorm (fun z => Real.exp |z u|) p μ := by
      change lpNorm (c a u • fun z : TorusField N => Real.exp |z u|) p μ = _
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hc a u)]
    _ ≤ c a u * g u := mul_le_mul_of_nonneg_left (hg u) (hc a u)
    _ = _ := by unfold c; ring

end Phi44.Proofs
