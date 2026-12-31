module

public import YMFlow.M1.Proofs.Fluctuation.Op
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Series.Series01

/-!
# Products of Schur kernels (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {ι κ μ ρ : Type}

/-- The product `(XY)(i,k) = Σ_j X(i,j) Y(j,k)`. -/
def kmul (X : ι → κ → ℝ) (Y : κ → μ → ℝ) : ι → μ → ℝ := fun i k => ∑' j, X i j * Y j k

/-- Fubini for `X(YA)` under absolute convergence. -/
theorem kact_comp_gen {X : ι → κ → ℝ} {Y : κ → μ → ℝ} {A : μ → ℝ} (i : ι)
    (h1 : ∀ j, Summable fun k => |Y j k * A k|)
    (h2 : Summable fun j => |X i j| * ∑' k, |Y j k * A k|) :
    Lib.Misc.kact X (Lib.Misc.kact Y A) i = Lib.Misc.kact (kmul X Y) A i := by
  have hf1 : ∀ j, Summable fun k => |X i j * Y j k * A k| := fun j =>
    ((h1 j).mul_left |X i j|).congr fun k => by rw [mul_assoc, abs_mul (X i j)]
  have hf2 : Summable fun j => ∑' k, |X i j * Y j k * A k| :=
    h2.congr fun j => by
      rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [mul_assoc, abs_mul (X i j)]
  obtain ⟨-, -, -, heq⟩ := Lib.Misc.tsum_comm_abs (f := fun j k => X i j * Y j k * A k) hf1 hf2
  unfold Lib.Misc.kact kmul
  calc ∑' j, X i j * ∑' k, Y j k * A k = ∑' j, ∑' k, X i j * Y j k * A k :=
        tsum_congr fun j => by rw [← tsum_mul_left]; exact tsum_congr fun k => by ring
    _ = ∑' k, ∑' j, X i j * Y j k * A k := heq
    _ = ∑' k, (∑' j, X i j * Y j k) * A k := tsum_congr fun k => by rw [tsum_mul_right]

/-- Fubini for `X(YA)` with `A` bounded. -/
theorem kact_comp {X : ι → κ → ℝ} {Y : κ → μ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S')
    {A : μ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : ∀ k, |A k| ≤ a) (i : ι) :
    Lib.Misc.kact X (Lib.Misc.kact Y A) i = Lib.Misc.kact (kmul X Y) A i := by
  refine kact_comp_gen i (fun j => (Lib.Misc.kact_bound hY ha hA j).1) ?_
  have hb : ∀ j, ∑' k, |Y j k * A k| ≤ S' * a := by
    intro j
    have hpt : ∀ k, |Y j k * A k| ≤ |Y j k| * a := fun k => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA k) (abs_nonneg _)
    have h1 := Summable.tsum_le_tsum hpt (Lib.Misc.kact_bound hY ha hA j).1 ((hY j).1.mul_right a)
    rw [tsum_mul_right] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hY j).2 ha)
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
    (fun j => mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)) ((hX i).1.mul_right _)

theorem RowB.mul {X : ι → κ → ℝ} {Y : κ → μ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S')
    (hS' : 0 ≤ S') : Lib.Misc.RowB (kmul X Y) (S * S') := fun i => by
  -- the double sum of `|X i j| |Y j k|`
  have hf1 : ∀ j, Summable fun k => |X i j| * |Y j k| := fun j => (hY j).1.mul_left _
  have hf2 : Summable fun j => ∑' k, |X i j| * |Y j k| :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg fun _ => by positivity)
      (fun j => by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hY j).2 (abs_nonneg _))
      ((hX i).1.mul_right S')
  obtain ⟨hcol, -, hsk, heq⟩ := Lib.Misc.tsum_comm_abs (f := fun j k => |X i j| * |Y j k|)
    (fun j => (hf1 j).congr fun k => by simp only [abs_mul, abs_abs])
    (hf2.congr fun j => tsum_congr fun k => by simp only [abs_mul, abs_abs])
  have hpt : ∀ k, |kmul X Y i k| ≤ ∑' j, |X i j| * |Y j k| := fun k => by
    unfold kmul
    refine (Lib.Series.abs_tsum_le ?_).trans (le_of_eq (tsum_congr fun j => abs_mul _ _))
    exact ((hcol k).congr fun j => by rw [abs_mul])
  have hs : Summable fun k => ∑' j, |X i j| * |Y j k| :=
    hsk
  have hs1 : Summable fun k => |kmul X Y i k| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs
  refine ⟨hs1, (Summable.tsum_le_tsum hpt hs1 hs).trans ?_⟩
  have heq' : ∑' k, ∑' j, |X i j| * |Y j k| = ∑' j, ∑' k, |X i j| * |Y j k| := by
    rw [← heq]
  rw [heq']
  calc ∑' j, ∑' k, |X i j| * |Y j k| ≤ ∑' j, |X i j| * S' :=
        Summable.tsum_le_tsum (fun j => by
          rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hY j).2 (abs_nonneg _)) hf2
          ((hX i).1.mul_right S')
    _ = (∑' j, |X i j|) * S' := tsum_mul_right
    _ ≤ S * S' := mul_le_mul_of_nonneg_right (hX i).2 hS'

/-- Associativity `(XY)Z = X(YZ)` when `Z` has bounded entries. -/
theorem kmul_assoc {X : ι → κ → ℝ} {Y : κ → μ → ℝ} {Z : μ → ρ → ℝ} {S S' z : ℝ} (hX : Lib.Misc.RowB X S)
    (hY : Lib.Misc.RowB Y S') (hz : 0 ≤ z) (hZ : ∀ k l, |Z k l| ≤ z) (i : ι) (l : ρ) :
    kmul (kmul X Y) Z i l = kmul X (kmul Y Z) i l :=
  (kact_comp hX hY hz (fun k => hZ k l) i).symm

/-- The action of a sum of kernels. -/
theorem kact_add_kernel {X Y : ι → κ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S') {A : κ → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (hA : ∀ k, |A k| ≤ a) (i : ι) :
    Lib.Misc.kact (X + Y) A i = Lib.Misc.kact X A i + Lib.Misc.kact Y A i := by
  unfold Lib.Misc.kact
  rw [← Summable.tsum_add (Lib.Misc.kact_bound hX ha hA i).1.of_abs (Lib.Misc.kact_bound hY ha hA i).1.of_abs]
  exact tsum_congr fun j => by simp only [Pi.add_apply]; ring

/-- The action of the difference of kernels. -/
theorem kact_sub_kernel {X Y : ι → κ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S') {A : κ → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (hA : ∀ k, |A k| ≤ a) (i : ι) :
    Lib.Misc.kact (X - Y) A i = Lib.Misc.kact X A i - Lib.Misc.kact Y A i := by
  unfold Lib.Misc.kact
  rw [← Summable.tsum_sub (Lib.Misc.kact_bound hX ha hA i).1.of_abs (Lib.Misc.kact_bound hY ha hA i).1.of_abs]
  exact tsum_congr fun j => by simp only [Pi.sub_apply]; ring

/-- The identity kernel acts trivially. -/
theorem kact_delta [DecidableEq ι] (A : ι → ℝ) (i : ι) :
    Lib.Misc.kact (fun i j : ι => if i = j then (1 : ℝ) else 0) A i = A i := by
  unfold Lib.Misc.kact
  rw [tsum_eq_single i]
  · simp
  · intro j hj; show (if i = j then (1 : ℝ) else 0) * A j = 0; rw [if_neg (Ne.symm hj), zero_mul]

end YMFlow.M1.Fluctuation
