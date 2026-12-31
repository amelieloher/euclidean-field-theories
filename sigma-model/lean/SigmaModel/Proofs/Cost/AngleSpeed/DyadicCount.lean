module

public import SigmaModel.Statements.Cost.Budget

/-!
# Count of selected levels in a stiffness band

CostPathDyadicCount, paper L5072 and L5079.
-/

public section

namespace SigmaModel
namespace CostAngleSpeed

theorem next_lt {B : ℕ → ℝ} {k : ℕ} (hk : k ≠ 0) :
    costNextLevel B k < k := by
  unfold costNextLevel
  omega

theorem mem_levels_le {B : ℕ → ℝ} {k i : ℕ} (hi : i ∈ costLevels B k) : i ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [costLevels] at hi
    split at hi
    · rename_i hk
      simp_all
    · rename_i hk
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_rfl
      · exact (ih _ (next_lt hk) hi).trans (next_lt hk).le

private theorem full_gap {B : ℕ → ℝ} {c u : ℝ} {k : ℕ}
    (hc : 0 < c) (hu : 1 ≤ u) (hb : u ≤ B k)
    (hgap : c * ((k - costNextLevel B k : ℕ) : ℝ) ≤ B (costNextLevel B k) - B k)
    (hn : costNextLevel B k ≠ 0) :
    c * u ^ (2 / 3 : ℝ) ≤ B (costNextLevel B k) - B k := by
  have hs : k - costNextLevel B k = max 1 ⌈B k ^ (2 / 3 : ℝ)⌉₊ := by
    unfold costNextLevel at *
    omega
  apply le_trans _ hgap
  rw [hs]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact (Real.rpow_le_rpow (by linarith) hb (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈B k ^ (2 / 3 : ℝ)⌉₊))

private theorem band_bound (B : ℕ → ℝ) (c u : ℝ) (hc : 0 < c) (hu : 1 ≤ u)
    (k : ℕ) (hgap : ∀ i j, i ≤ j → j ≤ k →
      c * ((j - i : ℕ) : ℝ) ≤ B i - B j) :
    (((costLevels B k).filter (fun l => decide (u ≤ B l ∧ B l < 2 * u))).length : ℝ)
      ≤ 2 + max 0 (2 * u - max u (B k)) / (c * u ^ (2 / 3 : ℝ)) := by
  let d := c * u ^ (2 / 3 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hmono : ∀ i j, i ≤ j → j ≤ k → B j ≤ B i := by
    intro i j hij hj
    have h := hgap i j hij hj
    have hp : 0 ≤ c * ((j - i : ℕ) : ℝ) := by positivity
    linarith
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hout : 2 * u ≤ B k
    · have he : (costLevels B k).filter
          (fun l => decide (u ≤ B l ∧ B l < 2 * u)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have hm := hmono i k (mem_levels_le hi) le_rfl
        exact fun h => (not_lt_of_ge (hout.trans hm)) (of_decide_eq_true h).2
      rw [he]
      simp only [List.length_nil, Nat.cast_zero]
      positivity
    by_cases hk : k = 0
    · subst k
      rw [costLevels]
      simp only [↓reduceDIte]
      have hlen := List.length_filter_le
        (p := fun l => decide (u ≤ B l ∧ B l < 2 * u)) [0]
      have hlen' : ((([0] : List ℕ).filter
          (fun l => decide (u ≤ B l ∧ B l < 2 * u))).length : ℝ) ≤ 1 := by
        exact_mod_cast hlen
      have hnon : 0 ≤ max 0 (2 * u - max u (B 0)) / d := by positivity
      change _ ≤ 2 + _ / d
      linarith
    let j := costNextLevel B k
    have hj : j < k := next_lt hk
    have hm := hmono j k hj.le le_rfl
    rw [costLevels, dite_eq_right hk]
    have ht := ih j hj (fun i l hil hl => hgap i l hil (hl.trans hj.le))
      (fun i l hil hl => hmono i l hil (hl.trans hj.le))
    change _ ≤ 2 + max 0 (2 * u - max u (B k)) / d
    by_cases hbk : u ≤ B k
    · rw [List.filter_cons, ite_eq_left (by simp [hbk, lt_of_not_ge hout])]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      change (((costLevels B j).filter _).length : ℝ) + 1 ≤ _
      by_cases hj0 : j = 0
      · have hl : (((costLevels B j).filter
            (fun l => decide (u ≤ B l ∧ B l < 2 * u))).length : ℝ) ≤ 1 := by
          rw [hj0, costLevels]
          simp only [↓reduceDIte]
          exact_mod_cast List.length_filter_le
            (p := fun l => decide (u ≤ B l ∧ B l < 2 * u)) [0]
        have hn : 0 ≤ max 0 (2 * u - max u (B k)) / d := by positivity
        linarith
      by_cases hjout : 2 * u ≤ B j
      · have he : (costLevels B j).filter
            (fun l => decide (u ≤ B l ∧ B l < 2 * u)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i hi
          have hmi := hmono i j (mem_levels_le hi) hj.le
          exact fun h => (not_lt_of_ge (hjout.trans hmi)) (of_decide_eq_true h).2
        rw [he]
        simp only [List.length_nil, Nat.cast_zero]
        have hn : 0 ≤ max 0 (2 * u - max u (B k)) / d := by positivity
        linarith
      have hstep : d ≤ B j - B k :=
        full_gap hc hu hbk (hgap j k hj.le le_rfl) hj0
      rw [max_eq_right hbk, max_eq_right (by linarith : 0 ≤ 2 * u - B k)]
      rw [max_eq_right (hbk.trans hm),
        max_eq_right (by linarith : 0 ≤ 2 * u - B j)] at ht
      change _ ≤ 2 + (2 * u - B j) / d at ht
      have hdiv : 1 ≤ (B j - B k) / d := (le_div_iff₀ hd).2 (by simpa using hstep)
      rw [sub_div] at hdiv
      rw [sub_div] at ht ⊢
      linarith
    · rw [List.filter_cons, ite_eq_right (by simp [hbk])]
      apply ht.trans
      gcongr

end CostAngleSpeed

theorem CostPathDyadicCount.proof : CostPathDyadicCount.Stmt := by
  intro c hc
  refine ⟨2 + c⁻¹, by positivity, ?_⟩
  intro k B _ hgap u hu
  have h := CostAngleSpeed.band_bound B c u hc hu k hgap
  have hnum : max 0 (2 * u - max u (B k)) ≤ u := by
    have := le_max_left u (B k)
    exact max_le (by linarith) (by linarith)
  have hd : 0 < c * u ^ (2 / 3 : ℝ) := by positivity
  have he : u / (c * u ^ (2 / 3 : ℝ)) = c⁻¹ * u ^ (1 / 3 : ℝ) := by
    have hp : 0 < u := by linarith
    have hpow := Real.rpow_add hp (1 / 3 : ℝ) (2 / 3 : ℝ)
    have hone : (1 / 3 : ℝ) + 2 / 3 = 1 := by norm_num
    rw [hone, Real.rpow_one] at hpow
    field_simp
    linarith [hpow]
  have hroot : 1 ≤ u ^ (1 / 3 : ℝ) := Real.one_le_rpow hu (by norm_num)
  calc
    _ ≤ 2 + u / (c * u ^ (2 / 3 : ℝ)) :=
      h.trans (add_le_add_right (div_le_div_of_nonneg_right hnum hd.le) _)
    _ = 2 + c⁻¹ * u ^ (1 / 3 : ℝ) := by rw [he]
    _ ≤ _ := by nlinarith

end SigmaModel


