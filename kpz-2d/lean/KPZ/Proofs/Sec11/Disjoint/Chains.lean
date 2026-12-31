module

public import KPZ.Statements.Sec11.Existence
import KPZ.Defs.Sec09a.Setting
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval

/-! Time partitions and finite grid chains for the disjoint-path bound. -/

@[expose] public noncomputable section

open Set

namespace KPZ.DisjointPaths

def time (n : ℕ) (i : Fin (n + 2)) : ℝ := i.val / (n + 1 : ℝ)

theorem time_strictMono (n : ℕ) : StrictMono (time n) :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

@[simp] theorem time_zero (n : ℕ) : time n 0 = 0 := by simp [time]

@[simp] theorem time_last (n : ℕ) : time n (Fin.last (n + 1)) = 1 := by
  simp [time, Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 ≠ 0 by positivity]

theorem time_mem (n : ℕ) (i : Fin (n + 2)) : time n i ∈ Icc (0 : ℝ) 1 := by
  exact ⟨by simpa only [time_zero] using (time_strictMono n).monotone (Fin.zero_le i),
    by simpa only [time_last] using (time_strictMono n).monotone (Fin.le_last i)⟩

theorem time_step (n : ℕ) (i : Fin (n + 1)) :
    time n i.succ - time n i.castSucc = 1 / (n + 1 : ℝ) := by
  simp [time, Nat.cast_add, Nat.cast_one, ← sub_div]

def times (n : ℕ) (i : Fin (n + 1)) : OrderedTimes :=
  ⟨(time n i.castSucc, time n i.succ), time_strictMono n Fin.castSucc_lt_succ⟩

def gridBox (N m : ℕ) : Finset ℤ := Finset.Icc (-((N * m + 1 : ℕ) : ℤ)) (N * m + 1 : ℕ)

abbrev Grid (N m : ℕ) := Fin 2 → ↥(gridBox N m)

theorem grid_card (N m : ℕ) : Fintype.card (Grid N m) = (2 * N * m + 3) ^ 2 := by
  have hc : ((gridBox N m).card : ℤ) = 2 * (N : ℤ) * m + 3 := by
    unfold gridBox
    rw [Int.card_Icc_of_le _ _ (by omega)]
    push_cast
    ring
  have hn : (gridBox N m).card = 2 * N * m + 3 := by exact_mod_cast hc
  simp [Grid, hn]

def point {N m : ℕ} (p : Grid N m) : Plane :=
  (m : ℝ)⁻¹ • latticePoint (fun i => (p i).val)

theorem grid_approx {N m : ℕ} (hm : 0 < m) {x : Plane} (hx : ‖x‖ ≤ N) :
    ∃ p : Grid N m, dist x (point p) ≤ 1 / (m : ℝ) := by
  let z (i : Fin 2) := round ((m : ℝ) * x i)
  have hz (i : Fin 2) : z i ∈ gridBox N m := by
    have h := abs_sub_round ((m : ℝ) * x i)
    have hxi : |x i| ≤ (N : ℝ) := (PiLp.norm_apply_le x i).trans hx
    rw [abs_le] at hxi h
    have hlow : -(N : ℝ) * m ≤ (m : ℝ) * x i := by
      nlinarith only [mul_le_mul_of_nonneg_left hxi.1 (Nat.cast_nonneg m)]
    have hupp : (m : ℝ) * x i ≤ (N : ℝ) * m := by
      nlinarith only [mul_le_mul_of_nonneg_left hxi.2 (Nat.cast_nonneg m)]
    have hz' : -((N : ℝ) * m + 1) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ (N : ℝ) * m + 1 :=
      ⟨by linarith only [h.2, hlow], by linarith only [h.1, hupp]⟩
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast hz'.1, by exact_mod_cast hz'.2⟩
  let p : Grid N m := fun i => ⟨z i, hz i⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h (i : Fin 2) : |(x - point p) i| ≤ 1 / (2 * (m : ℝ)) := by
    have he : (x - point p) i = ((m : ℝ) * x i - (z i : ℝ)) / m := by
      change x i - (m : ℝ)⁻¹ * (z i : ℝ) = _
      field_simp
    rw [he, abs_div, abs_of_pos hm']
    refine (div_le_div_of_nonneg_right (abs_sub_round _) hm'.le).trans_eq ?_
    ring
  have hs (i : Fin 2) : ((x - point p) i) ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  refine ⟨p, ?_⟩
  rw [dist_eq_norm]
  have hn := EuclideanSpace.real_norm_sq_eq (x - point p)
  rw [Fin.sum_univ_two] at hn
  have hp : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hp).1
  have hh : (1 / (2 * (m : ℝ))) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 / 2 := by
    ring_nf
    nlinarith only [sq_nonneg ((m : ℝ)⁻¹)]
  nlinarith only [hn, hs 0, hs 1, hh]

def Chain (N m n : ℕ) (M ε : ℝ) :=
  {p : Fin (n + 2) → Grid N m //
    (∀ i, ‖point (p i)‖ ≤ N + (1 / 2 : ℝ)) ∧
    ‖point (p 0)‖ ≤ M + 1 / 2 ∧ ‖point (p (Fin.last (n + 1)))‖ ≤ M + 1 / 2 ∧
    ∀ i : Fin (n + 1), dist (point (p i.castSucc)) (point (p i.succ)) ≤ ε / 16}

instance (N m n : ℕ) (M ε : ℝ) : Finite (Chain N m n M ε) :=
  inferInstanceAs (Finite {_p : Fin (n + 2) → Grid N m // _})

def positions {N m n : ℕ} {M ε : ℝ} (p : Chain N m n M ε) (i : Fin (n + 2)) : Plane :=
  point (p.1 i)

def separated {N m n : ℕ} {M ε : ℝ} (p q : Chain N m n M ε) : Prop :=
  ∀ i, ε ≤ dist (positions p i) (positions q i)

def chainValue {n : ℕ} (v : Fin (n + 1) → KernelSlice) (x : Fin (n + 2) → Plane) : ℝ :=
  (∑ i, v i (x i.castSucc, x i.succ)) + dist (x 0) (x (Fin.last (n + 1))) ^ 2 / 2

def slices (L : Landscape) (n : ℕ) (i : Fin (n + 1)) : KernelSlice :=
  kernelSlice L (times n i)

theorem continuous_chainValue {n : ℕ} (x : Fin (n + 2) → Plane) :
    Continuous (fun v => chainValue v x) := by
  unfold chainValue
  exact (continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (continuous_apply i)).add continuous_const

theorem optimal_chainValue {L : Landscape} {X : Path} (hX : IsOptimalPath L 0 1 zero_lt_one X)
    (n : ℕ) :
    chainValue (slices L n) (fun i => X (time n i)) =
      landscapeGain L 0 1 zero_lt_one (X 0) (X 1) := by
  unfold chainValue landscapeGain
  simp only [time_zero, time_last, dist_eq_norm, sub_zero, mul_one]
  rw [hX n _ (time_strictMono n) (time_zero n) (time_last n)]
  rfl

private theorem partition_le {L : Landscape}
    (hL : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut)
    (n : ℕ) (u : Fin (n + 2) → ℝ) (hu : StrictMono u) (x : Fin (n + 2) → Plane) :
    (∑ i : Fin (n + 1), landscapeValue L (u i.castSucc) (u i.succ)
      (hu Fin.castSucc_lt_succ) (x i.castSucc) (x i.succ)) ≤
      landscapeValue L (u 0) (u (Fin.last (n + 1))) (hu Fin.last_pos') (x 0)
        (x (Fin.last (n + 1))) := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hs : (0 : Fin (n + 3)) < (0 : Fin (n + 2)).succ := by exact Nat.zero_lt_one
    have ht : (0 : Fin (n + 2)).succ < Fin.last (n + 2) := by
      rw [← Fin.succ_last]
      exact Fin.succ_lt_succ_iff.2 Fin.last_pos'
    have hi := ih (fun i => u i.succ) (hu.comp Fin.strictMono_succ) (fun i => x i.succ)
    simp only [Fin.succ_castSucc, ← Fin.succ_last] at hi
    calc
      _ ≤ landscapeValue L (u 0) (u (0 : Fin (n + 2)).succ) (hu hs)
            (x 0) (x (0 : Fin (n + 2)).succ) +
          landscapeValue L (u (0 : Fin (n + 2)).succ) (u (Fin.last (n + 2))) (hu ht)
            (x (0 : Fin (n + 2)).succ) (x (Fin.last (n + 2))) := add_le_add_right hi _
      _ ≤ _ := (hL _ _ _ (hu hs) (hu ht) _ _).1 _

theorem chainValue_le_gain {L : Landscape}
    (hL : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut)
    {n : ℕ} (x : Fin (n + 2) → Plane) :
    chainValue (slices L n) x ≤ landscapeGain L 0 1 zero_lt_one (x 0) (x (Fin.last (n + 1))) := by
  have h := partition_le hL n (time n) (time_strictMono n) x
  have ht (a b : ℝ) (ha : a = 0) (hb : b = 1) (hab : a < b) (p q : Plane) :
      landscapeValue L a b hab p q = landscapeValue L 0 1 zero_lt_one p q := by subst a b; rfl
  rw [ht _ _ (time_zero n) (time_last n)] at h
  unfold chainValue landscapeGain
  rw [dist_eq_norm, sub_zero, mul_one]
  exact add_le_add_left h _

end KPZ.DisjointPaths
