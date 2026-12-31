module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Products of nearby numbers (helper of GaussCompare, note:1053)

`Near B η p a q x y` says that `x` and `y` are at most `a B^p` in absolute value and
`B |x - y| ≤ q B^p η`: changing the factors of a product one at a time, as in the note.
-/

@[expose] public section

namespace YMFlow.M1.GaussCompare

/-- `x`, `y` are at most `a B^p` and differ by at most `q B^{p-1} η` (written without division). -/
def Near (B η : ℝ) (p : ℕ) (a q : ℝ) (x y : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ q ∧ |x| ≤ a * B ^ p ∧ |y| ≤ a * B ^ p ∧ B * |x - y| ≤ q * B ^ p * η

variable {B η : ℝ} {p p' p₁ : ℕ} {a a' a₁ q q' q₁ x y u v : ℝ}

theorem Near.mul (hB : 0 ≤ B) (h : Near B η p a q x y) (h' : Near B η p' a' q' u v) :
    Near B η (p + p') (a * a') (q * a' + a * q') (x * u) (y * v) := by
  obtain ⟨ha, hq, hx, hy, hxy⟩ := h
  obtain ⟨ha', hq', hu, hv, huv⟩ := h'
  refine ⟨mul_nonneg ha ha', by positivity, ?_, ?_, ?_⟩
  · rw [abs_mul, pow_add]
    calc |x| * |u| ≤ (a * B ^ p) * (a' * B ^ p') :=
          mul_le_mul hx hu (abs_nonneg _) (le_trans (abs_nonneg _) hx)
      _ = _ := by ring
  · rw [abs_mul, pow_add]
    calc |y| * |v| ≤ (a * B ^ p) * (a' * B ^ p') :=
          mul_le_mul hy hv (abs_nonneg _) (le_trans (abs_nonneg _) hy)
      _ = _ := by ring
  · have e : x * u - y * v = (x - y) * u + y * (u - v) := by ring
    rw [e, pow_add]
    calc B * |(x - y) * u + y * (u - v)| ≤ B * (|x - y| * |u| + |y| * |u - v|) := by
          gcongr
          calc |(x - y) * u + y * (u - v)| ≤ |(x - y) * u| + |y * (u - v)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
      _ = (B * |x - y|) * |u| + |y| * (B * |u - v|) := by ring
      _ ≤ (q * B ^ p * η) * (a' * B ^ p') + (a * B ^ p) * (q' * B ^ p' * η) := by
          gcongr
          exact le_trans (mul_nonneg hB (abs_nonneg _)) hxy
      _ = _ := by ring

theorem Near.add (hB : 0 ≤ B) (h : Near B η p a q x y) (h' : Near B η p a' q' u v) :
    Near B η p (a + a') (q + q') (x + u) (y + v) := by
  obtain ⟨ha, hq, hx, hy, hxy⟩ := h
  obtain ⟨ha', hq', hu, hv, huv⟩ := h'
  refine ⟨by positivity, by positivity, (abs_add_le x u).trans (by linarith),
    (abs_add_le y v).trans (by linarith), ?_⟩
  have e : x + u - (y + v) = (x - y) + (u - v) := by ring
  rw [e]
  calc B * |(x - y) + (u - v)| ≤ B * (|x - y| + |u - v|) := by
        gcongr
        exact abs_add_le (x - y) (u - v)
    _ = B * |x - y| + B * |u - v| := by ring
    _ ≤ _ := by nlinarith

theorem Near.weaken (h : Near B η p a q x y) (ha : a ≤ a₁) (hq : q ≤ q₁) (hB : 0 ≤ B)
    (hη : 0 ≤ η) : Near B η p a₁ q₁ x y := by
  obtain ⟨ha0, hq0, hx, hy, hxy⟩ := h
  have hBp : 0 ≤ B ^ p := pow_nonneg hB p
  refine ⟨ha0.trans ha, hq0.trans hq, hx.trans (by gcongr), hy.trans (by gcongr), hxy.trans ?_⟩
  gcongr

theorem Near.mono (h : Near B η p a q x y) (hB : 1 ≤ B) (hη : 0 ≤ η) (hp : p ≤ p₁) :
    Near B η p₁ a q x y := by
  obtain ⟨ha, hq, hx, hy, hxy⟩ := h
  have hle : B ^ p ≤ B ^ p₁ := pow_le_pow_right₀ hB hp
  exact ⟨ha, hq, hx.trans (by gcongr), hy.trans (by gcongr), hxy.trans (by gcongr)⟩

theorem near_one : Near B η 0 1 0 1 1 := by
  refine ⟨zero_le_one, le_rfl, by simp, by simp, by simp⟩

theorem near_zero : Near B η p 0 0 0 0 := by
  refine ⟨le_rfl, le_rfl, by simp, by simp, by simp⟩

/-- An atom: both at most `B` in absolute value and at distance at most `η`. -/
theorem near_atom (hx : |x| ≤ B) (hy : |y| ≤ B) (hxy : |x - y| ≤ η) (hB : 0 ≤ B) :
    Near B η 1 1 1 x y := by
  refine ⟨zero_le_one, zero_le_one, by simpa using hx, by simpa using hy, ?_⟩
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hxy hB

theorem Near.sum {κ : Type} (T : Finset κ) (f g : κ → ℝ) (h : ∀ i ∈ T, Near B η p a q (f i) (g i))
    (hB : 0 ≤ B) :
    Near B η p (T.card * a) (T.card * q) (∑ i ∈ T, f i) (∑ i ∈ T, g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using near_zero (p := p)
  | insert j T hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self _ _)).add hB (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    convert this using 2 <;> push_cast <;> ring

theorem Near.prod_atoms {κ : Type} (T : Finset κ) (f g : κ → ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ T, Near B η 1 1 1 (f i) (g i)) :
    Near B η T.card 1 T.card (∏ i ∈ T, f i) (∏ i ∈ T, g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using near_one (η := η)
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self _ _)).mul hB (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [add_comm T.card 1]
    convert this using 2 <;> push_cast <;> ring

end YMFlow.M1.GaussCompare
