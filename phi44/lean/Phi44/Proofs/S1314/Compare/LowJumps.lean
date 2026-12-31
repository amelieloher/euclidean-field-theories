module

public import Phi44.Proofs.S1314.Compare.Solutions
import Phi44.Proofs.P1.Walk.Kernel
import Phi44.Proofs.P1.Walk.Comparison

/-! Comparison of the terms with fewer than the prescribed number of jumps. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace Phi44.Proofs.WalkComparison

open Walk (Direction step)

def comparisonBall (ρ : ℕ) : Finset Site :=
  (box ρ).filter (fun z => siteDistOne z 0 ≤ ρ)

private theorem mem_comparisonBall {ρ : ℕ} {x : Site} :
    x ∈ comparisonBall ρ ↔ siteDistOne x 0 ≤ ρ :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
    Finset.mem_filter.mpr ⟨Walk.mem_box_of_dist_le h le_rfl, h⟩⟩

private theorem freeTerm_lattice (n : ℕ) (x : Site) :
    freeTerm latticeNext delta n x = walkCount n x := by
  induction n generalizing x with
  | zero =>
    simp only [freeTerm, delta, walkCount]
    split <;> simp
  | succ n ih =>
    simp only [freeTerm, ih, latticeNext, ← Nat.cast_sum]
    congr 1
    rw [Walk.sum_step_nat]
    rfl

private theorem low_term_support {c : ℝ → Field}
    (hc : ∀ x, Continuous (fun s => c s x)) (hpos : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} {x : Site} (hx : n < siteDistOne x 0) :
    jumpTerm latticeNext c delta n s x = 0 := by
  have hn := Nat.eq_zero_of_not_pos fun h => (not_le_of_gt hx) (Walk.count_pos_dist h)
  obtain ⟨h₀, h₁⟩ := jumpTerm_bounds latticeNext hc hpos (fun y => (delta_mem y).1) n hs x
  rw [freeTerm_lattice, hn, Nat.cast_zero, zero_mul] at h₁
  exact le_antisymm h₁ h₀

private theorem sum_shift_le {S : Finset Site} (f : Site → ℝ)
    (h₀ : ∀ x, 0 ≤ f x) (hS : ∀ x, x ∉ S → f x = 0) (d : Direction) :
    (∑ x ∈ S, f (latticeNext x d)) ≤ ∑ x ∈ S, f x := by
  let e : Site ↪ Site := ⟨fun x => latticeNext x d, fun _ _ h => add_right_cancel h⟩
  change (∑ x ∈ S, f (e x)) ≤ _
  rw [← Finset.sum_map]
  calc
    _ ≤ ∑ x ∈ S.map e ∪ S, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => h₀ x)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun x _ hx => hS x hx)).symm

private theorem abs_deriv_le {f : ℝ → ℝ} {a s E c : ℝ}
    (hf : HasDerivWithinAt f a (Ici s) s) (ha : a = E - c * f s) (hc : 0 ≤ c) :
    ∃ b, HasDerivWithinAt (fun r => |f r|) b (Ici s) s ∧ b ≤ |E| := by
  refine ⟨_, Walk.abs_right_deriv hf, ?_⟩
  rcases lt_trichotomy (f s) 0 with hn | hz | hp
  · rw [ite_eq_right (not_lt_of_gt hn), ite_eq_left hn, ha]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hc hn.le, neg_le_abs E]
  · simp [hz, ha]
  · rw [ite_eq_left hp, ha]
    linarith only [mul_nonneg hc hp.le, le_abs_self E]

private theorem one_term_deriv {c c' : ℝ → Field}
    (hc : ∀ x, Continuous (fun s => c s x)) (hc' : ∀ x, Continuous (fun s => c' s x))
    (p p' : ℕ → ℝ → Field)
    (hp : p = jumpTerm latticeNext c delta) (hp' : p' = jumpTerm latticeNext c' delta)
    (s : ℝ) (x : Site) (n : ℕ)
    (hlo : 0 ≤ c s x) (hp₀ : 0 ≤ p' n s x) :
    ∃ b, HasDerivWithinAt (fun r => |p n r x - p' n r x|) b (Ici s) s ∧
      b ≤ (Nat.casesOn n 0 fun k => ∑ d, |p k s (latticeNext x d) - p' k s (latticeNext x d)|) +
        |c s x - c' s x| * p' n s x := by
  let prev (P : ℕ → ℝ → Field) := match n with
    | 0 => 0
    | k + 1 => adjacent latticeNext (P k) s x
  have hD (P : ℕ → ℝ → Field) (C : ℝ → Field) (hP : P = jumpTerm latticeNext C delta)
      (hC : ∀ y, Continuous (fun r => C r y)) :
      HasDerivAt (fun r => P n r x) (prev P - C s x * P n s x) s := by
    subst P
    exact jumpTerm_deriv latticeNext hC delta n s x
  let E := prev p - prev p' - (c s x - c' s x) * p' n s x
  obtain ⟨b, hb, hle⟩ := abs_deriv_le
    (((hD p c hp hc).sub (hD p' c' hp' hc')).hasDerivWithinAt) (E := E) (c := c s x)
    (by dsimp [E]; ring) hlo
  refine ⟨b, hb, hle.trans ((abs_sub _ _).trans ?_)⟩
  rw [abs_mul, abs_of_nonneg hp₀]
  apply add_le_add_left
  cases n with
  | zero => simp [prev]
  | succ k =>
    simp only [prev, adjacent, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _

private theorem previous_sum_le (ρ : ℕ) (f : ℕ → Site → ℝ)
    (hn : ∀ n x, 0 ≤ f n x)
    (hs : ∀ n < ρ, ∀ x ∉ comparisonBall ρ, f n x = 0) :
    (∑ x ∈ comparisonBall ρ, ∑ n ∈ Finset.range ρ, (Nat.casesOn n 0 fun k => ∑ d : Direction, f k (latticeNext x d))) ≤
        8 * ∑ x ∈ comparisonBall ρ, ∑ n ∈ Finset.range ρ, f n x := by
  cases ρ with
  | zero => simp
  | succ ρ =>
    have hprev (x : Site) :
        (∑ n ∈ Finset.range (ρ + 1), (Nat.casesOn n 0 fun k => ∑ d : Direction, f k (latticeNext x d))) ≤
          ∑ d : Direction, ∑ n ∈ Finset.range (ρ + 1), f n (latticeNext x d) := by
      rw [Finset.sum_range_succ']
      change (∑ n ∈ Finset.range ρ, ∑ d : Direction, f n (latticeNext x d)) + 0 ≤ _
      rw [add_zero, Finset.sum_comm]
      exact Finset.sum_le_sum fun d _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ ρ)) (fun k _ _ => hn k _)
    refine (Finset.sum_le_sum fun x _ => hprev x).trans ?_
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Direction, ∑ x ∈ comparisonBall (ρ + 1), ∑ n ∈ Finset.range (ρ + 1), f n x := by
        apply Finset.sum_le_sum
        intro d _
        exact sum_shift_le (fun x => ∑ n ∈ Finset.range (ρ + 1), f n x)
          (fun x => Finset.sum_nonneg fun n _ => hn n x)
          (fun x hx => Finset.sum_eq_zero fun n hN => hs n (Finset.mem_range.mp hN) x hx) d
      _ = _ := by simp [Direction, nsmul_eq_mul]

/-- Comparison of truncated lattice expansions, with the free walk as integrable majorant. -/
theorem low_jump_compare (ρ : ℕ) {c c' : ℝ → Field}
    (hc : ∀ x, Continuous (fun s => c s x)) (hc' : ∀ x, Continuous (fun s => c' s x))
    (hlo : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c s x) (hlo' : ∀ s, 0 ≤ s → ∀ x, 0 ≤ c' s x)
    {t : ℝ} (ht : 0 ≤ t) (x : Site) (hx : siteDistOne x 0 ≤ ρ) :
    |(∑ k ∈ Finset.range ρ, jumpTerm latticeNext c delta k t x) -
      ∑ k ∈ Finset.range ρ, jumpTerm latticeNext c' delta k t x| ≤
      Real.exp (8 * t) * (∫ s in (0 : ℝ)..t,
        ∑ y ∈ comparisonBall ρ, walkKernel s y * |c s y - c' s y|) := by
  let p := jumpTerm latticeNext c delta
  let p' := jumpTerm latticeNext c' delta
  let f (s : ℝ) (n : ℕ) (y : Site) := |p n s y - p' n s y|
  let F (s : ℝ) := ∑ y ∈ comparisonBall ρ, ∑ n ∈ Finset.range ρ, f s n y
  let D (s : ℝ) := ∑ y ∈ comparisonBall ρ, walkKernel s y * |c s y - c' s y|
  let Q (s : ℝ) := Real.exp (8 * s) * D s
  have hsmall s (hs : 0 ≤ s) y :
      (∑ n ∈ Finset.range ρ, p' n s y) ≤ Walk.rawKernel s y := by
    calc
      _ ≤ ∑ n ∈ Finset.range ρ, Walk.term (walkCount n y : ℝ) s n := by
        apply Finset.sum_le_sum
        intro n _
        have h := (jumpTerm_bounds latticeNext hc' hlo' (fun z => (delta_mem z).1) n hs y).2
        rw [freeTerm_lattice] at h
        simpa only [Walk.term, mul_comm] using h
      _ ≤ _ := (Walk.summable_count_term s y).sum_le_tsum _ (fun n _ => by
        unfold Walk.term
        positivity)
  have hF (s : ℝ) (hs : 0 ≤ s) :
      ∃ b, HasDerivWithinAt F b (Ici s) s ∧ b ≤ 8 * F s + Q s := by
    have H y n := one_term_deriv hc hc' p p' rfl rfl s y n (hlo s hs y)
      (jumpTerm_bounds latticeNext hc' hlo' (fun z => (delta_mem z).1) n hs y).1
    choose b hb hle using H
    refine ⟨∑ y ∈ comparisonBall ρ, ∑ n ∈ Finset.range ρ, b y n, ?_, ?_⟩
    · exact HasDerivWithinAt.fun_sum fun y _ => HasDerivWithinAt.fun_sum fun n _ => hb y n
    · refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun n _ => hle y n).trans ?_
      simp only [Finset.sum_add_distrib]
      apply add_le_add
      · exact previous_sum_le ρ (f s) (fun _ _ => abs_nonneg _) (fun n hn y hy => by
          have hd : n < siteDistOne y 0 := hn.trans_le
            (Nat.le_of_lt (lt_of_not_ge (fun h => hy (mem_comparisonBall.mpr h))))
          simp only [f, p, p', low_term_support hc hlo hs hd, low_term_support hc' hlo' hs hd,
            sub_self, abs_zero])
      · simp only [Q, D, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro y _
        rw [← Finset.mul_sum]
        calc
          _ ≤ |c s y - c' s y| * Walk.rawKernel s y :=
            mul_le_mul_of_nonneg_left (hsmall s hs y) (abs_nonneg _)
          _ = _ := by
            have he : Real.exp (8 * s) * Real.exp (-(8 * s)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rw [Walk.walkKernel_eq_raw]
            linear_combination -(Walk.rawKernel s y * |c s y - c' s y|) * he
  have hcont : Continuous F :=
    continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun n _ =>
      ((jumpTerm_continuous latticeNext hc delta n y).sub
        (jumpTerm_continuous latticeNext hc' delta n y)).abs
  have hQ : Continuous Q := by
    apply Continuous.mul (by fun_prop)
    exact continuous_finsetSum _ fun y _ =>
      (Walk.walkKernel_continuous y).mul ((hc y).sub (hc' y)).abs
  have hi : F 0 = 0 := by
    simp [F, f, p, p', jumpTerm_zero_time]
  let d (s : ℝ) := if hs : 0 ≤ s then (hF s hs).choose else 0
  have hd s (hs : 0 ≤ s) :
      HasDerivWithinAt F (d s) (Ici s) s ∧ d s ≤ 8 * F s + Q s := by
    rw [show d s = (hF s hs).choose from dite_eq_left hs]
    exact (hF s hs).choose_spec
  have h := Walk.le_exp_mul_of_right_deriv ht hcont.continuousOn hQ.continuousOn
    (fun s hs => (hd s hs).1) (fun s hs => (hd s hs).2)
  have hcancel (s : ℝ) : Real.exp (-8 * s) * Q s = D s := by
    dsimp only [Q]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  simp_rw [hcancel, hi, zero_add] at h
  refine le_trans ?_ h
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  change (∑ n ∈ Finset.range ρ, f t n x) ≤ F t
  exact Finset.single_le_sum (f := fun y => ∑ n ∈ Finset.range ρ, f t n y)
    (fun y _ => Finset.sum_nonneg fun n _ => abs_nonneg _) (mem_comparisonBall.mpr hx)

end Phi44.Proofs.WalkComparison
