module

public import Phi44.Proofs.S7b.Shift.Kernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The data norm for the transfer fluctuation (paper lines 1592–1594). -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

omit [NeZero N] in
private theorem shift_nonneg_kernel (r : ℝ) (x y : TorusSite N) : 0 ≤ shiftKernel r x y :=
  Real.exp_nonneg _

/-- The pointwise Hessian difference and column envelopes control the datum
in any `Lᵖ` in which the site fields have finite moments. -/
theorem shift_fluctuation_datum {p : ℝ≥0∞} (hp : 1 ≤ p)
    {r s ε V : ℝ} (hε : 0 ≤ ε) (hV : 0 ≤ V)
    (y : TorusSite N) (v g : TorusField N)
    (hv : ∀ j, |v j| ≤ V * shiftKernel (r + r) y j)
    (hz : ∀ k : TorusSite N, MemLp (fun z => z k) p μ)
    (hg : ∀ k : TorusSite N, lpNorm (fun z => z k) p μ ≤ g k)
    (D : TorusField N → TorusSite N → TorusSite N → ℝ)
    (hD : ∀ i j, AEStronglyMeasurable (fun z => D z i j) μ)
    (hdom : ∀ z i j, |D z i j| ≤ ε *
      ∑ k, |z k| * ∑ a, shiftKernel s a k * shiftKernel s a i * shiftKernel s a j)
    (i : TorusSite N) :
    MemLp (fun z => ∑ j, D z i j * v j) p μ ∧
      lpNorm (fun z => ∑ j, D z i j * v j) p μ ≤ ε * V *
        ∑ k, g k * ∑ a, shiftKernel s a k * shiftKernel s a i *
          ∑ j, shiftKernel (r + r) y j * shiftKernel s a j := by
  let A (k : TorusSite N) := ∑ a, shiftKernel s a k * shiftKernel s a i *
    ∑ j, shiftKernel (r + r) y j * shiftKernel s a j
  let f := fun z : TorusField N => ∑ j, D z i j * v j
  let m := fun k (z : TorusField N) => (ε * V * A k) * |z k|
  have hA (k) : 0 ≤ A k := by
    unfold A
    exact sum_nonneg fun a _ => mul_nonneg
      (mul_nonneg (shift_nonneg_kernel _ _ _) (shift_nonneg_kernel _ _ _))
      (sum_nonneg fun j _ => mul_nonneg (shift_nonneg_kernel _ _ _) (shift_nonneg_kernel _ _ _))
  have hm (k) : MemLp (m k) p μ := (hz k).abs.const_mul _
  have hm' : MemLp (∑ k, m k) p μ := memLp_finsetSum' _ (fun k _ => hm k)
  have hf : AEStronglyMeasurable f μ :=
    Finset.aestronglyMeasurable_fun_sum _ (fun j _ => (hD i j).mul_const _)
  have hbound (z) : ‖f z‖ ≤ (∑ k, m k) z := by
    simp only [f, Real.norm_eq_abs, Finset.sum_apply]
    calc
      _ ≤ ∑ j, |D z i j * v j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (ε * ∑ k, |z k| * ∑ a, shiftKernel s a k * shiftKernel s a i *
          shiftKernel s a j) * (V * shiftKernel (r + r) y j) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hdom z i j) (hv j) (abs_nonneg _)
          (mul_nonneg hε (sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
            (sum_nonneg fun a _ => mul_nonneg
              (mul_nonneg (shift_nonneg_kernel _ _ _) (shift_nonneg_kernel _ _ _))
                (shift_nonneg_kernel _ _ _))))
      _ = ∑ k, m k z := by
        unfold m A
        simp only [mul_sum, sum_mul]
        calc
          _ = ∑ k, ∑ j, ∑ a, ε * (|z k| * (shiftKernel s a k * shiftKernel s a i *
              shiftKernel s a j)) * (V * shiftKernel (r + r) y j) := sum_comm
          _ = _ := sum_congr rfl fun k _ => by
            rw [sum_comm]
            exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
  refine ⟨hm'.mono' hf (Filter.Eventually.of_forall hbound), ?_⟩
  apply (lpNorm_mono_real hm' hbound).trans
  apply (lpNorm_sum_le (fun k _ => hm k) hp).trans
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  have hcoef : 0 ≤ ε * V * A k := mul_nonneg (mul_nonneg hε hV) (hA k)
  calc
    _ = (ε * V * A k) * lpNorm (fun z => z k) p μ := by
      change lpNorm ((ε * V * A k) • fun z : TorusField N => |z k|) p μ = _
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hcoef,
        lpNorm_fun_abs (hz k).aestronglyMeasurable]
    _ ≤ (ε * V * A k) * g k := mul_le_mul_of_nonneg_left (hg k) hcoef
    _ = _ := by unfold A; ring

/-- The spatial conclusion of line 1594 once the inverse inequality has
been applied to the fluctuation equation and the site moments are bounded. -/
theorem shift_fluctuation_bound {p : ℝ≥0∞} (hp : 1 ≤ p)
    {r s ε V C : ℝ} (hr : 0 < r) (hs : r + r < s) (hε : 0 ≤ ε) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (x y : TorusSite N) (v g : TorusField N)
    (hv : ∀ j, |v j| ≤ V * shiftKernel (r + r) y j)
    (hz : ∀ k : TorusSite N, MemLp (fun z => z k) p μ)
    (hg : ∀ k : TorusSite N, lpNorm (fun z => z k) p μ ≤ g k)
    (D : TorusField N → TorusSite N → TorusSite N → ℝ)
    (hD : ∀ i j, AEStronglyMeasurable (fun z => D z i j) μ)
    (hdom : ∀ z i j, |D z i j| ≤ ε *
      ∑ k, |z k| * ∑ a, shiftKernel s a k * shiftKernel s a i * shiftKernel s a j)
    {U : TorusField N → ℝ}
    (hInv : lpNorm U p μ ≤ C * ∑ i, shiftKernel (r + r) x i *
      lpNorm (fun z => ∑ j, D z i j * v j) p μ) :
    lpNorm U p μ ≤ C * ε * V * coerciveExpMass r ^ 2 * coerciveExpMass (s - (r + r)) *
      ∑ k, g k * (shiftKernel r x k * shiftKernel r y k) := by
  let B (a : TorusSite N) := ∑ j, shiftKernel (r + r) y j * shiftKernel s a j
  have hg' (k) : 0 ≤ g k := lpNorm_nonneg.trans (hg k)
  have heq : (∑ i, shiftKernel (r + r) x i *
      (ε * V * ∑ k, g k * ∑ a, shiftKernel s a k * shiftKernel s a i * B a)) =
      ε * V * ∑ k, g k * ∑ a, shiftKernel s a k *
        (∑ i, shiftKernel (r + r) x i * shiftKernel s a i) * B a := by
    calc
      _ = ∑ i, ∑ k, ∑ a, shiftKernel (r + r) x i *
          (ε * V * (g k * (shiftKernel s a k * shiftKernel s a i * B a))) := by
        simp only [mul_sum]
      _ = _ := by
        rw [sum_comm]
        simp only [mul_sum, sum_mul]
        apply sum_congr rfl
        intro k _
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  calc
    _ ≤ C * ∑ i, shiftKernel (r + r) x i *
        lpNorm (fun z => ∑ j, D z i j * v j) p μ := hInv
    _ ≤ C * ∑ i, shiftKernel (r + r) x i *
        (ε * V * ∑ k, g k * ∑ a, shiftKernel s a k * shiftKernel s a i * B a) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (shift_fluctuation_datum hp hε hV y v g hv hz hg D hD hdom i).2
        (shift_nonneg_kernel _ _ _)
    _ = _ := by rw [heq, ← mul_assoc, ← mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc (C * ε * V), mul_assoc (C * ε * V)]
      exact mul_le_mul_of_nonneg_left (shift_fluctuation_convolution hr hs x y g hg')
        (mul_nonneg (mul_nonneg hC hε) hV)

/-- The order-one instance of the inverse estimate in real (L^p) norms.
Finiteness of the datum norms is used before taking real parts. -/
theorem shift_inverse_norm_real {p : ℝ≥0∞} {C r : ℝ} (hC : 0 ≤ C)
    (F U : TorusField N → TorusSite N → ℝ)
    (hF : ∀ i, MemLp (fun z => F z i) p μ)
    (hInv : ∀ I : Fin 1 → TorusSite N,
      eLpNorm (fun z => U z (I 0)) p μ ≤ ENNReal.ofReal C *
        ∑ I' : Fin 1 → TorusSite N, ENNReal.ofReal
          (Real.exp (-r * ∑ j, torusDist (I j) (I' j))) * eLpNorm (fun z => F z (I' 0)) p μ)
    (x : TorusSite N) :
    lpNorm (fun z => U z x) p μ ≤ C * ∑ i, shiftKernel r x i * lpNorm (fun z => F z i) p μ := by
  let e : (Fin 1 → TorusSite N) ≃ TorusSite N :=
    { toFun := fun I => I 0
      invFun := fun i _ => i
      left_inv := fun I => funext (fun j => congrArg I (Subsingleton.elim 0 j))
      right_inv := fun _ => rfl }
  have h := hInv (fun _ => x)
  simp only [Fin.sum_univ_one] at h
  have he :
      (∑ I : Fin 1 → TorusSite N, ENNReal.ofReal (shiftKernel r x (I 0)) *
        eLpNorm (fun z => F z (I 0)) p μ) =
      ∑ i, ENNReal.ofReal (shiftKernel r x i) * eLpNorm (fun z => F z i) p μ :=
    Equiv.sum_comp e (fun i => ENNReal.ofReal (shiftKernel r x i) *
      eLpNorm (fun z => F z i) p μ)
  change eLpNorm (fun z => U z x) p μ ≤ ENNReal.ofReal C *
    ∑ I : Fin 1 → TorusSite N, ENNReal.ofReal (shiftKernel r x (I 0)) *
      eLpNorm (fun z => F z (I 0)) p μ at h
  rw [he] at h
  have hfin (i : TorusSite N) : ENNReal.ofReal (shiftKernel r x i) *
      eLpNorm (fun z => F z i) p μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF i).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr (fun i _ => hfin i))) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_sum (fun i _ => hfin i)] at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (shift_nonneg_kernel _ _ _),
    toReal_eLpNorm] using hreal

end Phi44.Proofs
