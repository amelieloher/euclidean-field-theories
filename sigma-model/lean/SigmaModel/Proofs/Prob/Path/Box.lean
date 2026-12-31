module

public import SigmaModel.Statements.Prob.Path
public import SigmaModel.Proofs.Prob.Path.FiniteLine
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Rescaled box and boundary data for P2:L4596 and P2:L6209. -/

public section

open scoped NNReal

namespace SigmaModel.ProbPath

noncomputable section

abbrev Box := Fin 3 → ℝ

@[expose] def coord {a : ℕ} (i : Fin (a+1)) : ℝ := 2 * (i.val : ℝ) / a - 1

@[expose] def point {a b : ℕ} (x : ProbRect a b) (t : ℝ) : Box :=
  ![coord x.1, coord x.2, 2*t-1]

abbrev BoundarySample (a b : ℕ) :=
  {z : ProbRect a b × ℝ // z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    (z.2 = 0 ∨ z.2 = 1 ∨ probRectBoundary z.1)}

theorem coord_bounds {a : ℕ} (ha : 0 < a) (i : Fin (a+1)) : |coord i| ≤ 1 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hi : (i.val : ℝ) ≤ a := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [coord, abs_le]
  constructor
  · have : 0 ≤ 2 * (i.val : ℝ) / a := by positivity
    linarith
  · have : 2 * (i.val : ℝ) / a ≤ 2 := by
      apply (div_le_iff₀ ha').2
      linarith
    linarith

theorem coord_zero {a : ℕ} (i : Fin (a+1)) (h : i.val = 0) : coord i = -1 := by
  simp [coord, h]

theorem coord_last {a : ℕ} (ha : 0 < a) (i : Fin (a+1)) (h : i.val = a) :
    coord i = 1 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [coord, h]
  field_simp
  ring

theorem point_dist_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x y : ProbRect a b} {t s : ℝ} (h : probRectEdge x y) (ht : t = s) :
    dist (point x t) (point y s) ≤ max (2/(a : ℝ)) (2/(b : ℝ)) := by
  subst s
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply (dist_pi_le_iff (le_max_of_le_left (by positivity))).2
  intro k
  fin_cases k
  · change dist (coord x.1) (coord y.1) ≤ _
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · have hh : (x.1.val : ℝ) + 1 = y.1.val := by exact_mod_cast h
      rw [Real.dist_eq, coord, coord]
      have he : 2 * (x.1.val : ℝ) / a - 1 - (2 * (y.1.val : ℝ) / a - 1) =
          -(2 / (a : ℝ)) := by rw [← hh]; ring
      rw [he, abs_neg, abs_of_nonneg (by positivity)]
      exact le_max_left _ _
    · simp [h, dist_self, le_max_of_le_left (show 0 ≤ 2/(a : ℝ) by positivity)]
  · change dist (coord x.2) (coord y.2) ≤ _
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · simp [h, dist_self, le_max_of_le_left (show 0 ≤ 2/(a : ℝ) by positivity)]
    · have hh : (x.2.val : ℝ) + 1 = y.2.val := by exact_mod_cast h
      rw [Real.dist_eq, coord, coord]
      have he : 2 * (x.2.val : ℝ) / b - 1 - (2 * (y.2.val : ℝ) / b - 1) =
          -(2 / (b : ℝ)) := by rw [← hh]; ring
      rw [he, abs_neg, abs_of_nonneg (by positivity)]
      exact le_max_right _ _
  · change dist (2*t-1) (2*t-1) ≤ _
    rw [dist_self]
    positivity

theorem point_time_dist {a b : ℕ} (x : ProbRect a b) (t s : ℝ) :
    dist (point x t) (point x s) ≤ 2 * dist t s := by
  apply (dist_pi_le_iff (by positivity)).2
  intro k
  fin_cases k
  · change dist (coord x.1) (coord x.1) ≤ _
    simp
  · change dist (coord x.2) (coord x.2) ≤ _
    simp
  · change dist (2*t-1) (2*s-1) ≤ _
    rw [Real.dist_eq, Real.dist_eq]
    have he : 2*t-1-(2*s-1) = 2*(t-s) := by ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem point_injective {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (fun z : ProbRect a b × ℝ => point z.1 z.2) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  intro z w h
  have h0 : coord z.1.1 = coord w.1.1 := congrFun h 0
  have h1 : coord z.1.2 = coord w.1.2 := congrFun h 1
  have h2 : 2*z.2-1 = 2*w.2-1 := congrFun h 2
  apply Prod.ext
  · apply Prod.ext <;> apply Fin.ext
    · unfold coord at h0
      field_simp at h0
      exact_mod_cast (show (z.1.1.val : ℝ) = w.1.1.val by linarith)
    · unfold coord at h1
      field_simp at h1
      exact_mod_cast (show (z.1.2.val : ℝ) = w.1.2.val by linarith)
  · linarith

theorem point_norm_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : ProbRect a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖point x t‖ ≤ 1 := by
  rw [← dist_zero_right]
  apply (dist_pi_le_iff (by norm_num)).2
  intro k
  fin_cases k
  · change dist (coord x.1) 0 ≤ 1
    simpa [Real.dist_eq] using coord_bounds ha x.1
  · change dist (coord x.2) 0 ≤ 1
    simpa [Real.dist_eq] using coord_bounds hb x.2
  · change dist (2*t-1) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem point_mem_sphere {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (z : BoundarySample a b) :
    point z.val.1 z.val.2 ∈ Metric.sphere (0 : Box) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  refine le_antisymm (point_norm_le ha hb _ z.property.1) ?_
  have hcoord (k : Fin 3) : |point z.val.1 z.val.2 k| ≤ ‖point z.val.1 z.val.2‖ :=
    by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (point z.val.1 z.val.2) k
  rcases z.property.2 with h | h | h
  · simpa [point, h] using hcoord 2
  · have hh := hcoord 2
    change |2*z.val.2-1| ≤ _ at hh
    rw [h] at hh ⊢
    norm_num at hh
    exact hh
  · rcases h with h | h | h | h
    · simpa [point, coord_zero _ h] using hcoord 0
    · simpa [point, coord_last ha _ h] using hcoord 0
    · simpa [point, coord_zero _ h] using hcoord 1
    · simpa [point, coord_last hb _ h] using hcoord 1

private theorem coord_close {a : ℕ} (ha : 0 < a) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ i : Fin (a+1), dist x (coord i) ≤ 2/(a : ℝ) ∧
      (x = -1 → i.val = 0) ∧ (x = 1 → i.val = a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  by_cases h₀ : x = -1
  · refine ⟨⟨0, by omega⟩, ?_, fun _ => rfl, ?_⟩
    · rw [h₀, coord_zero _ rfl, dist_self]
      positivity
    · intro h
      linarith
  by_cases h₁ : x = 1
  · refine ⟨⟨a, by omega⟩, ?_, ?_, fun _ => rfl⟩
    · rw [h₁, coord_last ha _ rfl, dist_self]
      positivity
    · intro h
      linarith
  have hx' := abs_le.mp hx
  let y := (x+1)*(a : ℝ)/2
  have hy₀ : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (mul_nonneg (by linarith [hx'.1]) ha'.le) (by norm_num)
  have hya : y ≤ a := by
    dsimp [y]
    nlinarith [mul_le_mul_of_nonneg_right hx'.2 ha'.le]
  let i : Fin (a+1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hya)⟩
  have hlo := Nat.floor_le hy₀
  have hhi := Nat.lt_floor_add_one y
  have hle : coord i ≤ x := by
    rw [coord, sub_le_iff_le_add]
    apply (div_le_iff₀ ha').2
    dsimp [i, y] at *
    nlinarith
  have hmul : (coord i + 1) * a = 2*(i.val : ℝ) := by
    rw [coord, sub_add_cancel, div_mul_cancel₀ _ ha'.ne']
  refine ⟨i, ?_, fun h => (h₀ h).elim, fun h => (h₁ h).elim⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  apply (le_div_iff₀ ha').2
  dsimp [i, y] at hhi hmul
  nlinarith

/-- Boundary samples with continuous time on the sides cover the rescaled cube boundary. -/
theorem sample_cover {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (u : Metric.sphere (0 : Box) 1) :
    ∃ z : BoundarySample a b,
      dist u.val (point z.val.1 z.val.2) ≤ max (2/(a : ℝ)) (2/(b : ℝ)) := by
  have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
  have hcoord (i : Fin 3) : |u.val i| ≤ 1 := by
    exact (show |u.val i| ≤ ‖u.val‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm u.val i).trans hu.le
  have hex : ∃ i, |u.val i| = 1 := by
    by_contra! h
    have ht : dist u.val 0 < 1 := (dist_pi_lt_iff (by norm_num)).2 (fun i => by
      change dist (u.val i) 0 < 1
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_ne (hcoord i) (h i))
    rw [dist_zero_right, hu] at ht
    exact (lt_irrefl _ ht)
  obtain ⟨i, hi, hi₀, hi₁⟩ := coord_close ha (hcoord 0)
  obtain ⟨j, hj, hj₀, hj₁⟩ := coord_close hb (hcoord 1)
  let t := (u.val 2 + 1)/2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_le.mp (hcoord 2)
    constructor <;> dsimp [t] <;> linarith
  have hs : t = 0 ∨ t = 1 ∨ probRectBoundary (i,j) := by
    obtain ⟨k, hk⟩ := hex
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hk with h | h
    · fin_cases k
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hi₁ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hj₁ h)))))
      · right; left; dsimp [t]; change u.val 2 = 1 at h; rw [h]; norm_num
    · fin_cases k
      · exact Or.inr (Or.inr (Or.inl (hi₀ h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hj₀ h)))))
      · left; dsimp [t]; change u.val 2 = -1 at h; rw [h]; norm_num
  refine ⟨⟨((i,j),t), ht, hs⟩, (dist_pi_le_iff (by positivity)).2 ?_⟩
  intro k
  fin_cases k
  · exact hi.trans (le_max_left _ _)
  · exact hj.trans (le_max_right _ _)
  · change dist (u.val 2) (2*t-1) ≤ _
    have he : 2*t-1 = u.val 2 := by dsimp [t]; ring
    rw [he, dist_self]
    positivity

end

end SigmaModel.ProbPath
