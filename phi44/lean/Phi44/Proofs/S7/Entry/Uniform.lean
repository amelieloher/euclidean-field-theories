module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith

/-! Uniform derivative estimates for families of scalar functions.
The product estimate adapts the finite Leibniz sum used in the archived
`Frontier/W1A/UniformDeriv.lean`. -/

open scoped ContDiff

namespace Phi44.Proofs.Entry

@[expose] public def BoundedDerivatives {ι : Type*} (n : ℕ) (f : ι → ℝ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ n (f i)) ∧
  ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, |iteratedDeriv k (f i) x| ≤ C

namespace BoundedDerivatives

variable {ι : Type*} {n : ℕ} {f g : ι → ℝ → ℝ}

public theorem zero (h : ∀ i, Continuous (f i)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ i x, |f i x| ≤ C) : BoundedDerivatives 0 f := by
  refine ⟨fun i => contDiff_zero.mpr (h i), fun k hk => ?_⟩
  have he : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  exact ⟨C, hC, hbound⟩

public theorem succ (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ i x, |f i x| ≤ C)
    (hderiv : ∀ i x, HasDerivAt (f i) (g i x) x) (hg : BoundedDerivatives n g) :
    BoundedDerivatives (n + 1) f := by
  have he (i : ι) : deriv (f i) = g i := funext fun x => (hderiv i x).deriv
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · rw [Nat.cast_succ, contDiff_succ_iff_deriv, he]
    exact ⟨fun x => (hderiv i x).differentiableAt, by simp, hg.1 i⟩
  · cases k with
    | zero => exact ⟨C, hC, hbound⟩
    | succ k =>
        obtain ⟨D, hD, h⟩ := hg.2 k (Nat.le_of_succ_le_succ hk)
        exact ⟨D, hD, fun i x => by rw [iteratedDeriv_succ', he]; exact h i x⟩

public theorem const {c : ι → ℝ} (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    BoundedDerivatives n (fun i _ => c i) := by
  refine ⟨fun _ => contDiff_const, fun k _ => ⟨C, hC, fun i x => ?_⟩⟩
  rw [iteratedDeriv_const]
  split <;> simp only [abs_zero, hC, hc]

public theorem sub (hf : BoundedDerivatives n f) (hg : BoundedDerivatives n g) :
    BoundedDerivatives n (fun i x => f i x - g i x) := by
  refine ⟨fun i => (hf.1 i).sub (hg.1 i), fun k hk => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 k hk
  obtain ⟨D, hD, hd⟩ := hg.2 k hk
  refine ⟨C + D, add_nonneg hC hD, fun i x => ?_⟩
  rw [iteratedDeriv_fun_sub ((hf.1 i).of_le (by exact_mod_cast hk)).contDiffAt
    ((hg.1 i).of_le (by exact_mod_cast hk)).contDiffAt]
  exact (abs_sub ..).trans (add_le_add (hb i x) (hd i x))

public theorem mul (hf : BoundedDerivatives n f) (hg : BoundedDerivatives n g) :
    BoundedDerivatives n (fun i x => f i x * g i x) := by
  classical
  refine ⟨fun i => (hf.1 i).mul (hg.1 i), fun k hk => ?_⟩
  let s := Finset.range (k + 1)
  have hidx (j : s) : (j : ℕ) ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp j.2)
  choose C hC h₁ using fun j : s => hf.2 j ((hidx j).trans hk)
  choose D hD h₂ using fun j : s => hg.2 (k - j) ((Nat.sub_le ..).trans hk)
  let H (j : s) : ℝ := (k.choose (j : ℕ) : ℝ) * C j * D j
  have Hnonneg (j : s) : 0 ≤ H j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC j)) (hD j)
  refine ⟨∑ j : s, H j, Finset.sum_nonneg fun j _ => Hnonneg j, fun i x => ?_⟩
  rw [iteratedDeriv_fun_mul ((hf.1 i).of_le (by exact_mod_cast hk)).contDiffAt
    ((hg.1 i).of_le (by exact_mod_cast hk)).contDiffAt, ← Finset.sum_coe_sort s]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  unfold H
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h₁ j i x) (h₂ j i x) (abs_nonneg _) (hC j)) (Nat.cast_nonneg _)

public theorem pow (hf : BoundedDerivatives n f) (k : ℕ) :
    BoundedDerivatives n (fun i x => f i x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (n := n) (c := fun _ : ι => 1) 1 zero_le_one
      (fun _ => by rw [abs_one]))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

public theorem const_mul (hf : BoundedDerivatives n f) (c : ℝ) :
    BoundedDerivatives n (fun i x => c * f i x) :=
  (const |c| (abs_nonneg _) fun _ => le_rfl).mul hf

public theorem mono {m : ℕ} (hf : BoundedDerivatives n f) (hm : m ≤ n) :
    BoundedDerivatives m f :=
  ⟨fun i => (hf.1 i).of_le (by exact_mod_cast hm), fun k hk => hf.2 k (hk.trans hm)⟩

public theorem derivative (hf : BoundedDerivatives (n + 1) f) :
    BoundedDerivatives n (fun i => deriv (f i)) := by
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · have hs := hf.1 i
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hs
    exact hs.2.2
  · simpa only [iteratedDeriv_succ'] using hf.2 (k + 1) (Nat.succ_le_succ hk)

public theorem inv {δ : ℝ} (hf : BoundedDerivatives n f) (hδ : 0 < δ)
    (hpos : ∀ i x, δ ≤ f i x) : BoundedDerivatives n (fun i x => (f i x)⁻¹) := by
  have hp (i : ι) (x : ℝ) : 0 < f i x := hδ.trans_le (hpos i x)
  have hbound (i : ι) (x : ℝ) : |(f i x)⁻¹| ≤ δ⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hp i x))]
    exact inv_anti₀ hδ (hpos i x)
  induction n with
  | zero =>
      exact zero (fun i => ((contDiff_zero.mp (hf.1 i)).inv₀ (fun x => (hp i x).ne')))
        _ (inv_nonneg.mpr hδ.le) hbound
  | succ n ih =>
      have hi := ih (hf.mono (Nat.le_succ n))
      refine succ _ (inv_nonneg.mpr hδ.le) hbound (g :=
        fun i x => -1 * (deriv (f i) x * ((f i x)⁻¹) ^ 2)) ?_
        ((hf.derivative.mul (hi.pow 2)).const_mul (-1))
      intro i x
      have hd : Differentiable ℝ (f i) := (hf.1 i).differentiable (by simp)
      convert ((hd x).hasDerivAt.inv (hp i x).ne') using 1
      rw [inv_pow, ← div_eq_mul_inv, neg_one_mul, neg_div]

end BoundedDerivatives

end Phi44.Proofs.Entry
