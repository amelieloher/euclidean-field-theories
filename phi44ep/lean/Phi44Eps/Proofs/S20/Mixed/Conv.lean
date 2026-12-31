module

public import Phi44Eps.Defs.S20.Operators
import Phi44Eps.Proofs.S20.Kernels.Weight

/-!
# Convolutions and differences on the torus

Elementary bounds for Step 3 of the proof of Lemma 20.11 (paper lines 9088–9115): the convolution in `ℓ¹` and in `ℓ^∞`, the telescoping of `∑_w A(w) B(w)²`, and the bound of the differences of a function
by its lattice gradient along a path.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LongWave

variable {N : ℕ} [NeZero N]

theorem abs_conv_le_sup {a b : TorusField N} {c : ℝ} (ha : ∀ x, |a x| ≤ c) (w : TorusSite N) : |∑ y, a (w - y) * b y| ≤ c * ∑ y, |b y| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)

theorem sum_abs_conv_le (a b : TorusField N) : ∑ w, |∑ y, a (w - y) * b y| ≤ (∑ y, |a y|) * ∑ y, |b y| := by
  calc ∑ w, |∑ y, a (w - y) * b y| ≤ ∑ w, ∑ y, |a (w - y)| * |b y| := sum_le_sum fun w _ => (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => abs_mul _ _)
    _ = ∑ y, (∑ w, |a w|) * |b y| := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul]
        congr 1
        exact Equiv.sum_comp (Equiv.subRight y) fun w => |a w|
    _ = _ := (mul_sum _ _ _).symm

/-- `∑ A B²` with two functions each. -/
theorem cubic_sub_le {A A₀ B B₀ : TorusField N} {a₁ a₀ b b₀ b₁ : ℝ} (h1 : ∑ w, |A w - A₀ w| ≤ a₁) (h2 : ∑ w, |A₀ w| ≤ a₀) (h3 : ∀ w, |B w| ≤ b) (h4 : ∀ w, |B₀ w| ≤ b₀) (h5 : ∀ w, |B w - B₀ w| ≤ b₁) :
    |∑ w, A w * B w ^ 2 - ∑ w, A₀ w * B₀ w ^ 2| ≤ a₁ * b ^ 2 + a₀ * (b₁ * (b + b₀)) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h3 0)
  have hb0 : 0 ≤ b₀ := (abs_nonneg _).trans (h4 0)
  have hb1 : 0 ≤ b₁ := (abs_nonneg _).trans (h5 0)
  calc |∑ w, A w * B w ^ 2 - ∑ w, A₀ w * B₀ w ^ 2| = |∑ w, ((A w - A₀ w) * B w ^ 2 + A₀ w * ((B w - B₀ w) * (B w + B₀ w)))| := by
        rw [← sum_sub_distrib]
        congr 1
        exact sum_congr rfl fun w _ => by ring
    _ ≤ ∑ w, (|A w - A₀ w| * b ^ 2 + |A₀ w| * (b₁ * (b + b₀))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => (abs_add_le _ _).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_pow]
        have h6 : |B w + B₀ w| ≤ b + b₀ := (abs_add_le _ _).trans (add_le_add (h3 w) (h4 w))
        gcongr
        · exact h3 w
        · exact h5 w
    _ = (∑ w, |A w - A₀ w|) * b ^ 2 + (∑ w, |A₀ w|) * (b₁ * (b + b₀)) := by rw [sum_add_distrib, sum_mul, sum_mul]
    _ ≤ _ := by gcongr

theorem abs_cubic_le {A B : TorusField N} {a b : ℝ} (h1 : ∑ w, |A w| ≤ a) (h2 : ∀ w, |B w| ≤ b) : |∑ w, A w * B w ^ 2| ≤ a * b ^ 2 := by
  have h := cubic_sub_le (A := A) (A₀ := 0) (B := B) (B₀ := 0) (a₁ := a) (a₀ := 0) (b := b) (b₀ := 0) (b₁ := b) (by simpa using h1) (by simp) h2 (by simp) (by simpa using h2)
  simpa using h

/-! ### Differences along a path -/

private def Step (f : TorusField N) (a : TorusSite N) (c : ℝ) : Prop := ∀ x, |f (x + a) - f x| ≤ c

omit [NeZero N] in
private theorem step_add {f : TorusField N} {a b : TorusSite N} {c d : ℝ} (ha : Step f a c) (hb : Step f b d) : Step f (a + b) (c + d) := fun x => by
  have h : f (x + (a + b)) - f x = (f (x + a + b) - f (x + a)) + (f (x + a) - f x) := by rw [add_assoc]; ring
  rw [h, add_comm c]
  exact (abs_add_le _ _).trans (add_le_add (hb _) (ha _))

omit [NeZero N] in
private theorem step_neg {f : TorusField N} {a : TorusSite N} {c : ℝ} (ha : Step f a c) : Step f (-a) c := fun x => by
  have h := ha (x + -a)
  rwa [neg_add_cancel_right, abs_sub_comm] at h

omit [NeZero N] in
private theorem step_zero (f : TorusField N) : Step f 0 0 := fun x => by simp

omit [NeZero N] in
private theorem step_nsmul {f : TorusField N} {a : TorusSite N} {c : ℝ} (ha : Step f a c) (n : ℕ) : Step f (n • a) (n * c) := by
  induction n with
  | zero => simpa using step_zero f
  | succ n ih =>
    have h := step_add ih ha
    rw [succ_nsmul]
    push_cast
    rwa [add_mul, one_mul]

omit [NeZero N] in
private theorem step_zsmul {f : TorusField N} {a : TorusSite N} {c : ℝ} (ha : Step f a c) (n : ℤ) : Step f (n • a) (|(n : ℝ)| * c) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using step_nsmul ha m
  · have h := step_neg (step_nsmul ha m)
    simpa using h

omit [NeZero N] in
private theorem coord_sum (a : TorusSite N) : (∑ i : Fin 3, (torusRep a i) • (Pi.single i 1 : TorusSite N)) = a := by
  have h : torusProj N (torusRep a) = a := torusProj_torusRep a
  funext j
  conv_rhs => rw [← h]
  simp [torusProj, Finset.sum_apply, Pi.single_apply]

omit [NeZero N] in
/-- If the lattice differences of `f` are at most `c`, then `|f(x) - f(y)| ≤ 3c |x - y|`. -/
theorem abs_sub_le_of_diff {f : TorusField N} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i x, |torusDiff i f x| ≤ c) (x y : TorusSite N) : |f x - f y| ≤ 3 * c * torusNorm (x - y) := by
  set a := x - y with ha
  have h1 (i : Fin 3) : Step f ((torusRep a i) • (Pi.single i 1 : TorusSite N)) (|((torusRep a i : ℤ) : ℝ)| * c) := step_zsmul (fun x => h i x) _
  have h2 := step_add (step_add (h1 0) (h1 1)) (h1 2)
  rw [← Fin.sum_univ_three fun i : Fin 3 => (torusRep a i) • (Pi.single i 1 : TorusSite N), coord_sum] at h2
  have h3 := h2 y
  rw [ha, add_sub_cancel, ← ha] at h3
  refine h3.trans ?_
  have h4 (i : Fin 3) := mul_le_mul_of_nonneg_right (LowerKernel.abs_torusRep_le a i) hc
  linarith [h4 0, h4 1, h4 2]

end Phi44Eps.Proofs.LongWave
