module

public import Phi44.Proofs.Foundations.Fnd.SobHardy.Energy
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Hardy term on line 694 via a cutoff and discrete summation by parts. -/

open Finset Real

namespace Phi44.Proofs

variable {n : ℕ} [NeZero n]

/-- The shortest integer coordinates of `x - o`. -/
private def coord (o x : TorusSite n) (k : Fin 4) : ℤ := (x k - o k).valMinAbs

/-- The Hardy weight `25 + |y|²` at the shortest coordinates `y` of `x - o`. -/
private noncomputable def hardyWeight (o x : TorusSite n) : ℝ :=
  25 + ∑ k, ((coord o x k : ℤ) : ℝ) ^ 2

omit [NeZero n] in
private theorem hardyWeight_pos (o x : TorusSite n) : 0 < hardyWeight o x := by
  unfold hardyWeight; positivity

omit [NeZero n] in
private theorem unit_apply (k j : Fin 4) :
    (unitSite (N := n) k) j = if j = k then 1 else 0 := by
  simp only [unitSite, Pi.single_apply]

/-- Away from the antipodal face, the backward shift lowers one coordinate by one. -/
private theorem coord_sub_unit (o x : TorusSite n) (k : Fin 4)
    (h : -(n : ℤ) < (coord o x k - 1) * 2) (j : Fin 4) :
    coord o (x - unitSite k) j =
      coord o x j - if j = k then 1 else 0 := by
  unfold coord at h ⊢
  rw [Pi.sub_apply, unit_apply]
  by_cases hj : j = k
  · subst hj
    simp only [ite_true]
    rw [ZMod.valMinAbs_spec]
    refine ⟨?_, ⟨h, ?_⟩⟩
    · push_cast [ZMod.coe_valMinAbs]; ring
    · have := (ZMod.valMinAbs_mem_Ioc (x j - o j)).2; linarith
  · simp [hj]

private theorem sum_sq_shift (y : Fin 4 → ℝ) (k : Fin 4) :
    ∑ j, (y j - if j = k then 1 else 0) ^ 2 = ∑ j, y j ^ 2 - 2 * y k + 1 := by
  fin_cases k <;> simp [Fin.sum_univ_four] <;> ring

/-- The divergence bound for the field `y/(25 + |y|²)` at integer points. -/
private theorem sobHardy_div_lower (y : Fin 4 → ℤ) :
    1 / (25 + ∑ j, ((y j : ℤ) : ℝ) ^ 2) ≤
      ∑ k, (((y k : ℤ) : ℝ) / (25 + ∑ j, ((y j : ℤ) : ℝ) ^ 2) -
        (((y k : ℤ) : ℝ) - 1) / (25 + ∑ j, (((y j : ℤ) : ℝ) - if j = k then 1 else 0) ^ 2)) := by
  set Y := ∑ j, ((y j : ℤ) : ℝ) ^ 2 with hYdef
  set A := 25 + Y with hAdef
  have hY : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 < A := by positivity
  have hsq : ∀ k, ((y k : ℤ) : ℝ) ^ 2 ≤ Y := fun k =>
    single_le_sum (f := fun j => ((y j : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
  have hN : ∀ k, 0 ≤ 2 * ((y k : ℤ) : ℝ) ^ 2 - 3 * (y k : ℝ) + 1 := by
    intro k
    have : (0 : ℤ) ≤ (2 * y k - 1) * (y k - 1) := by
      rcases le_or_gt (y k) 0 with h | h
      · nlinarith
      · nlinarith
    have : (0 : ℝ) ≤ (2 * (y k : ℝ) - 1) * ((y k : ℝ) - 1) := by exact_mod_cast this
    nlinarith
  have hterm : ∀ k, (1 - 4 / 3 * ((2 * ((y k : ℤ) : ℝ) ^ 2 - 3 * (y k : ℝ) + 1) / A)) / A ≤
      ((y k : ℤ) : ℝ) / A - (((y k : ℤ) : ℝ) - 1) /
        (25 + ∑ j, (((y j : ℤ) : ℝ) - if j = k then 1 else 0) ^ 2) := by
    intro k
    rw [sum_sq_shift (fun j => ((y j : ℤ) : ℝ)) k]
    set a := ((y k : ℤ) : ℝ)
    set N := 2 * a ^ 2 - 3 * a + 1
    set B := 25 + (Y - 2 * a + 1) with hB
    have hAk : 3 / 4 * A ≤ B := by
      have := hsq k; rw [hB, hAdef]; nlinarith [sq_nonneg (a - 4)]
    have hAk0 : 0 < B := by linarith
    have hid : a / A - (a - 1) / B = (1 - N / B) / A := by
      rw [div_sub_div _ _ hA.ne' hAk0.ne', one_sub_div hAk0.ne', div_div, mul_comm B A]
      congr 1
      rw [hB, hAdef]; simp only [N]; ring
    rw [hid]
    have hNk : N / B ≤ 4 / 3 * (N / A) := by
      rw [div_le_iff₀ hAk0]
      have : 4 / 3 * (N / A) * B ≥ 4 / 3 * (N / A) * (3 / 4 * A) :=
        mul_le_mul_of_nonneg_left hAk (by have := hN k; positivity)
      have h2 : 4 / 3 * (N / A) * (3 / 4 * A) = N := by field_simp
      linarith
    exact div_le_div_of_nonneg_right (by linarith) hA.le
  refine le_trans ?_ (sum_le_sum fun k _ => hterm k)
  set N := fun k => 2 * ((y k : ℤ) : ℝ) ^ 2 - 3 * (y k : ℝ) + 1 with hNdef
  have hsum : ∑ k, (1 - 4 / 3 * (N k / A)) / A = (4 - 4 / 3 * ((∑ k, N k) / A)) / A := by
    simp only [Fin.sum_univ_four]; field_simp; ring
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ hA.le
  have : 4 / 3 * ((∑ k, N k) / A) ≤ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hA, hAdef, hYdef]
    simp only [hNdef, Fin.sum_univ_four]
    nlinarith [sq_nonneg ((y 0 : ℝ) + 6), sq_nonneg ((y 1 : ℝ) + 6), sq_nonneg ((y 2 : ℝ) + 6),
      sq_nonneg ((y 3 : ℝ) + 6)]
  linarith

private theorem weight_sub_unit (o x : TorusSite n) (k : Fin 4)
    (h : -(n : ℤ) < (coord o x k - 1) * 2) :
    hardyWeight o (x - unitSite k) =
      25 + ∑ j, (((coord o x j : ℤ) : ℝ) - if j = k then 1 else 0) ^ 2 := by
  unfold hardyWeight
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [coord_sub_unit o x k h j]
  push_cast
  rfl

private theorem weight_sub_unit_ge (o x : TorusSite n) (k : Fin 4)
    (h : -(n : ℤ) < (coord o x k - 1) * 2) :
    hardyWeight o x ≤ 2 * hardyWeight o (x - unitSite k) ∧
      (((coord o x k : ℤ) : ℝ) - 1) ^ 2 ≤
        hardyWeight o (x - unitSite k) := by
  rw [weight_sub_unit o x k h, sum_sq_shift (fun j => ((coord o x j : ℤ) : ℝ)) k]
  unfold hardyWeight
  have hsq := single_le_sum (f := fun j => ((coord o x j : ℤ) : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ k)
  constructor
  · nlinarith [sq_nonneg (((coord o x k : ℤ) : ℝ) - 2)]
  · nlinarith

/-- The Hardy inequality for functions supported away from the antipodal faces of `o`:
`∑ u²/(25 + |y|²) ≤ 18 ‖∇u‖₂²`. -/
private theorem sobHardy_hardy_core (o : TorusSite n) (u : TorusSite n → ℝ)
    (hI : ∀ x, u x ≠ 0 → ∀ k, -(n : ℤ) < (coord o x k - 1) * 2) :
    ∑ x, u x ^ 2 / hardyWeight o x ≤ 18 * gradEnergy u := by
  set e := fun k : Fin 4 => unitSite k
  set W := hardyWeight o
  set V := fun (k : Fin 4) (x : TorusSite n) => ((coord o x k : ℤ) : ℝ) / W x
  set J := ∑ x, u x ^ 2 / W x
  have hW : ∀ x, 0 < W x := hardyWeight_pos o
  have hJ : 0 ≤ J := sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hW x).le
  -- (a) the divergence bound
  have hpt : ∀ x, u x ^ 2 / W x ≤ u x ^ 2 * ∑ k, (V k x - V k (x - e k)) := by
    intro x
    by_cases hu : u x = 0
    · simp [hu]
    have hdiv := sobHardy_div_lower (coord o x)
    have hV : ∀ k, V k (x - e k) = (((coord o x k : ℤ) : ℝ) - 1) /
        (25 + ∑ j, (((coord o x j : ℤ) : ℝ) - if j = k then 1 else 0) ^ 2) := by
      intro k
      simp only [V, W]
      rw [weight_sub_unit o x k (hI x hu k), coord_sub_unit o x k (hI x hu k) k]
      simp
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [hV]
    exact hdiv
  -- (b) summation by parts
  have hsbp : ∑ x, u x ^ 2 * ∑ k, (V k x - V k (x - e k)) =
      ∑ k, ∑ x, V k x * (u x ^ 2 - u (x + e k) ^ 2) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hsh : ∑ x, u x ^ 2 * V k (x - e k) = ∑ x, u (x + e k) ^ 2 * V k x := by
      rw [← Equiv.sum_comp (Equiv.addRight (e k)) (fun x => u x ^ 2 * V k (x - e k))]
      simp
    simp only [mul_sub, sum_sub_distrib, hsh]
    congr 1
    · exact sum_congr rfl fun x _ => by ring
    · exact sum_congr rfl fun x _ => by ring
  -- (c) pointwise products
  set α := fun x (k : Fin 4) => |u (x + e k) - u x|
  set β := fun x (k : Fin 4) => |V k x| * (|u x| + |u (x + e k)|)
  have hc : ∑ k, ∑ x, V k x * (u x ^ 2 - u (x + e k) ^ 2) ≤ ∑ x, ∑ k, α x k * β x k := by
    rw [sum_comm]
    refine sum_le_sum fun x _ => sum_le_sum fun k _ => ?_
    simp only [α, β]
    have : u x ^ 2 - u (x + e k) ^ 2 = -((u (x + e k) - u x) * (u x + u (x + e k))) := by ring
    rw [this]
    calc V k x * -((u (x + e k) - u x) * (u x + u (x + e k)))
        ≤ |V k x * -((u (x + e k) - u x) * (u x + u (x + e k)))| := le_abs_self _
      _ = |u (x + e k) - u x| * (|V k x| * |u x + u (x + e k)|) := by
          rw [abs_mul, abs_neg, abs_mul]; ring
      _ ≤ |u (x + e k) - u x| * (|V k x| * (|u x| + |u (x + e k)|)) := by
          gcongr; exact abs_add_le _ _
  -- (d) Cauchy–Schwarz
  have hcs : (∑ x, ∑ k, α x k * β x k) ^ 2 ≤
      (∑ x, ∑ k, α x k ^ 2) * (∑ x, ∑ k, β x k ^ 2) := by
    simp only [← Fintype.sum_prod_type']
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hα : ∑ x, ∑ k, α x k ^ 2 = gradEnergy u := by
    simp only [α, sq_abs]; rfl
  -- (e) the weights
  have hV2 : ∀ x, ∑ k, V k x ^ 2 ≤ 1 / W x := by
    intro x
    simp only [V, div_pow, ← Finset.sum_div]
    have hs : ∑ k, ((coord o x k : ℤ) : ℝ) ^ 2 ≤ W x := by
      simp only [W, hardyWeight]; linarith
    have hWx := hW x
    rw [div_le_div_iff₀ (by positivity) hWx]
    nlinarith
  have hshift : ∀ k, ∑ x, V k x ^ 2 * u (x + e k) ^ 2 ≤ 2 * J := by
    intro k
    rw [← Equiv.sum_comp (Equiv.subRight (e k)) (fun x => V k x ^ 2 * u (x + e k) ^ 2)]
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hu : u y = 0
    · simp [hu]
    obtain ⟨h1, h2⟩ := weight_sub_unit_ge o y k (hI y hu k)
    have hVy : V k (y - e k) = (((coord o y k : ℤ) : ℝ) - 1) / W (y - e k) := by
      simp only [V]; rw [coord_sub_unit o y k (hI y hu k) k]; simp
    rw [hVy, div_pow]
    have hW' := hW (y - e k)
    have : (((coord o y k : ℤ) : ℝ) - 1) ^ 2 / W (y - e k) ^ 2 ≤ 2 / W y := by
      rw [div_le_div_iff₀ (by positivity) (hW y)]
      have : (((coord o y k : ℤ) : ℝ) - 1) ^ 2 * W y ≤ W (y - e k) * (2 * W (y - e k)) :=
        mul_le_mul h2 h1 (hW y).le hW'.le
      nlinarith
    calc (((coord o y k : ℤ) : ℝ) - 1) ^ 2 / W (y - e k) ^ 2 * u y ^ 2
        ≤ 2 / W y * u y ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = 2 * (u y ^ 2 / W y) := by ring
  have hβ : ∑ x, ∑ k, β x k ^ 2 ≤ 18 * J := by
    have hpt2 : ∀ x k, β x k ^ 2 ≤ 2 * (V k x ^ 2 * u x ^ 2) + 2 * (V k x ^ 2 * u (x + e k) ^ 2) := by
      intro x k
      simp only [β]
      have : (|V k x| * (|u x| + |u (x + e k)|)) ^ 2 =
          V k x ^ 2 * (|u x| + |u (x + e k)|) ^ 2 := by rw [mul_pow, sq_abs]
      rw [this]
      have h2 : (|u x| + |u (x + e k)|) ^ 2 ≤ 2 * u x ^ 2 + 2 * u (x + e k) ^ 2 := by
        nlinarith [sq_nonneg (|u x| - |u (x + e k)|), sq_abs (u x), sq_abs (u (x + e k))]
      nlinarith [sq_nonneg (V k x)]
    calc ∑ x, ∑ k, β x k ^ 2
        ≤ ∑ x, ∑ k, (2 * (V k x ^ 2 * u x ^ 2) + 2 * (V k x ^ 2 * u (x + e k) ^ 2)) :=
          sum_le_sum fun x _ => sum_le_sum fun k _ => hpt2 x k
      _ = 2 * ∑ x, (∑ k, V k x ^ 2) * u x ^ 2 +
            2 * ∑ k, ∑ x, V k x ^ 2 * u (x + e k) ^ 2 := by
          simp only [sum_add_distrib, ← mul_sum, sum_mul]
          rw [sum_comm (f := fun x k => V k x ^ 2 * u (x + e k) ^ 2)]
      _ ≤ 2 * ∑ x, 1 / W x * u x ^ 2 + 2 * ∑ _k : Fin 4, 2 * J := by
          gcongr with x _ k _
          · exact hV2 x
          · exact hshift k
      _ = 18 * J := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, J]
          rw [show ∑ x, 1 / W x * u x ^ 2 = ∑ x, u x ^ 2 / W x from
            sum_congr rfl fun x _ => by ring]
          ring
  -- (f) conclusion
  have hJle : J ≤ ∑ x, ∑ k, α x k * β x k :=
    (sum_le_sum fun x _ => hpt x).trans (le_of_eq hsbp) |>.trans hc
  have hE := gradEnergy_nonneg u
  have hsq : J ^ 2 ≤ gradEnergy u * (18 * J) := by
    calc J ^ 2 ≤ (∑ x, ∑ k, α x k * β x k) ^ 2 := pow_le_pow_left₀ hJ hJle 2
      _ ≤ _ := hcs.trans (by rw [hα]; exact mul_le_mul_of_nonneg_left hβ hE)
  rcases hJ.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; positivity


/-- The cutoff profile. -/
private noncomputable def prof (n : ℕ) [NeZero n] (t : ℤ) : ℝ :=
  min 1 (max 0 (3 - 8 * |(t : ℝ)| / n))

private theorem prof_nonneg (t : ℤ) : 0 ≤ prof n t := le_min zero_le_one (le_max_left _ _)

private theorem prof_le_one (t : ℤ) : prof n t ≤ 1 := min_le_left _ _

private theorem prof_lip (t t' : ℤ) :
    |prof n t' - prof n t| ≤ 8 / n * |(|(t' : ℝ)| - |(t : ℝ)|)| := by
  unfold prof
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) (le_of_eq ?_)
  rw [show 3 - 8 * |(t' : ℝ)| / n - (3 - 8 * |(t : ℝ)| / n) = -(8 / n * (|(t' : ℝ)| - |(t : ℝ)|)) by
    ring, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 / n)]

private theorem prof_eq_one {t : ℤ} (h : 4 * |(t : ℝ)| ≤ n) : prof n t = 1 := by
  unfold prof
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have : 1 ≤ 3 - 8 * |(t : ℝ)| / n := by
    rw [le_sub_comm, div_le_iff₀ hn]; linarith
  exact min_eq_left (le_max_of_le_right this)

private theorem prof_ne_zero {t : ℤ} (h : prof n t ≠ 0) : 8 * |(t : ℝ)| < 3 * n := by
  by_contra hc
  rw [not_lt] at hc
  apply h
  unfold prof
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have : 3 - 8 * |(t : ℝ)| / n ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hn]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one]

/-- The product cutoff about `o`. -/
private noncomputable def cutoff {n : ℕ} [NeZero n] (o x : TorusSite n) : ℝ :=
  ∏ k, prof n (coord o x k)

private theorem cutoff_nonneg (o x : TorusSite n) : 0 ≤ cutoff o x :=
  prod_nonneg fun _ _ => prof_nonneg _

private theorem cutoff_le_one (o x : TorusSite n) : cutoff o x ≤ 1 :=
  prod_le_one₀ (fun _ _ => prof_nonneg _) fun _ _ => prof_le_one _

omit [NeZero n] in
private theorem natAbs_one_le (hn : 2 ≤ n) : ((1 : ZMod n).valMinAbs).natAbs ≤ 1 := by
  rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by simp,
    ZMod.valMinAbs_natCast_of_le_half (by omega)]
  simp

omit [NeZero n] in
private theorem coord_step (hn : 2 ≤ n) (c : ZMod n) :
    |(|(((c + 1).valMinAbs : ℤ) : ℝ)| - |((c.valMinAbs : ℤ) : ℝ)|)| ≤ 1 := by
  have h1 := (ZMod.natAbs_valMinAbs_add_le c 1).trans (Int.natAbs_add_le _ _)
  have h2 := (ZMod.natAbs_valMinAbs_add_le (c + 1) (-1)).trans (Int.natAbs_add_le _ _)
  rw [add_neg_cancel_right, ZMod.natAbs_valMinAbs_neg] at h2
  have h3 := natAbs_one_le hn
  rw [← Int.cast_abs, ← Int.cast_abs, ← Int.cast_sub, ← Int.cast_abs]
  have : |(|(c + 1).valMinAbs| - |c.valMinAbs|)| ≤ 1 := by
    rw [Int.abs_eq_natAbs (c + 1).valMinAbs, Int.abs_eq_natAbs c.valMinAbs]
    generalize (c + 1).valMinAbs.natAbs = p at h1 h2 ⊢
    generalize c.valMinAbs.natAbs = q at h1 h2 ⊢
    generalize (1 : ZMod n).valMinAbs.natAbs = r at h1 h2 h3 ⊢
    rw [abs_le]; constructor <;> omega
  exact_mod_cast this

private theorem cutoff_step (hn : 2 ≤ n) (o x : TorusSite n) (k : Fin 4) :
    |cutoff o (x + unitSite k) - cutoff o x| ≤ 8 / n := by
  unfold cutoff
  rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k)]
  have hrest : ∏ j ∈ univ.erase k, prof n (coord o (x + unitSite k) j) =
      ∏ j ∈ univ.erase k, prof n (coord o x j) := by
    refine prod_congr rfl fun j hj => ?_
    have : j ≠ k := ne_of_mem_erase hj
    simp [coord, unit_apply, this]
  rw [hrest, ← sub_mul, abs_mul]
  have hP0 : 0 ≤ ∏ j ∈ univ.erase k, prof n (coord o x j) :=
    prod_nonneg fun _ _ => prof_nonneg _
  have hP1 : ∏ j ∈ univ.erase k, prof n (coord o x j) ≤ 1 :=
    prod_le_one₀ (fun _ _ => prof_nonneg _) fun _ _ => prof_le_one _
  rw [abs_of_nonneg hP0]
  have hstep : |prof n (coord o (x + unitSite k) k) -
      prof n (coord o x k)| ≤ 8 / n := by
    refine (prof_lip _ _).trans ?_
    have hc : coord o (x + unitSite k) k = (x k - o k + 1).valMinAbs := by
      simp only [coord, Pi.add_apply, unit_apply, ite_true]; congr 1; ring
    rw [hc]
    have := coord_step hn (x k - o k)
    calc 8 / n * |(|(((x k - o k + 1).valMinAbs : ℤ) : ℝ)| - |((coord o x k : ℤ) : ℝ)|)|
        ≤ 8 / n * 1 := by gcongr; exact this
      _ = 8 / n := mul_one _
  calc |prof n (coord o (x + unitSite k) k) - prof n (coord o x k)| *
        ∏ j ∈ univ.erase k, prof n (coord o x j) ≤ 8 / n * 1 :=
        mul_le_mul hstep hP1 hP0 (by positivity)
    _ = 8 / n := mul_one _

public theorem cdist_eq_natAbs (a b : ZMod n) :
    cdist a b = (ZMod.valMinAbs (a - b)).natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist]
  by_cases h : a - b = 0
  · have hh : b - a = 0 := by rw [← neg_sub, h, neg_zero]
    simp [h, hh]
  · let : NeZero (a - b) := ⟨h⟩
    have he : b - a = -(a - b) := (neg_sub a b).symm
    rw [he, ZMod.val_neg_of_ne_zero]

private theorem dist_sq (o x : TorusSite n) :
    torusDist x o ^ 2 = ∑ k, (coord o x k : ℝ)^2 := by
  rw [torusDist, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_congr rfl fun k _ => by
    change (cdist (x k) (o k) : ℝ)^2 = ((ZMod.valMinAbs (x k - o k) : ℤ) : ℝ)^2
    rw [cdist_eq_natAbs, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The Hardy half of (hardy), the Hardy and Sobolev inequalities. -/
public theorem sobHardy_hardy {b : ℕ} (hb : 0 < b) (hbn : b ≤ n) (o : TorusSite n)
    (f : TorusSite n → ℝ) :
    ∑ i, f i ^ 2 / (1 + torusDist i o) ^ 2 ≤ 240000 * sbForm b f := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
  have hM : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hE := gradEnergy_nonneg f
  have hsb : sbForm b f = gradEnergy f + ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 := rfl
  have hden : ∀ i, 1 ≤ (1 + torusDist i o) ^ 2 := fun i => by
    have : (0 : ℝ) ≤ torusDist i o := Real.sqrt_nonneg _
    nlinarith
  by_cases hsmall : n < 32
  · have hb32 : (b : ℝ) ^ 2 ≤ 1024 := by
      have : (b : ℝ) ≤ 32 := by exact_mod_cast (hbn.trans hsmall.le)
      nlinarith
    calc ∑ i, f i ^ 2 / (1 + torusDist i o) ^ 2 ≤ ∑ i, f i ^ 2 :=
          sum_le_sum fun i _ => div_le_self (sq_nonneg _) (hden i)
      _ = (b : ℝ) ^ 2 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) := by field_simp
      _ ≤ 1024 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) := by gcongr
      _ ≤ 240000 * sbForm b f := by rw [hsb]; nlinarith [mul_nonneg (inv_nonneg.2 (sq_nonneg (b : ℝ))) hM]
  rw [not_lt] at hsmall
  have hn2 : 2 ≤ n := by omega
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hsmall
  set u := fun x => cutoff o x * f x
  set W := hardyWeight o
  have hW : ∀ x, 0 < W x := hardyWeight_pos o
  -- the cut function is supported away from the antipodal faces
  have hI : ∀ x, u x ≠ 0 → ∀ k, -(n : ℤ) < (coord o x k - 1) * 2 := by
    intro x hx k
    have hχ : cutoff o x ≠ 0 := fun h => hx (by simp [u, h])
    have hk : prof n (coord o x k) ≠ 0 := fun h =>
      hχ (prod_eq_zero (mem_univ k) h)
    have := prof_ne_zero hk
    have h2 : -(3 * (n : ℝ)) < 8 * ((coord o x k : ℤ) : ℝ) := by
      have := neg_abs_le ((coord o x k : ℤ) : ℝ); linarith
    have h3 : (-(n : ℤ) : ℝ) < (((coord o x k - 1) * 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hcore := sobHardy_hardy_core o u hI
  -- pointwise comparison
  have hpt : ∀ i, f i ^ 2 / (1 + torusDist i o) ^ 2 ≤
      25 * (u i ^ 2 / W i) + 16 * (((b : ℝ) ^ 2)⁻¹ * f i ^ 2) := by
    intro i
    have hd := dist_sq o i
    have hdist : 0 ≤ torusDist i o := Real.sqrt_nonneg _
    by_cases hall : ∀ k, 4 * |((coord o i k : ℤ) : ℝ)| ≤ n
    · have hχ : cutoff o i = 1 := by
        unfold cutoff; exact prod_eq_one fun k _ => prof_eq_one (hall k)
      have hu : u i = f i := by simp [u, hχ]
      rw [hu]
      have hWd : W i ≤ 25 * (1 + torusDist i o) ^ 2 := by
        change 25 + (∑ k, (coord o i k : ℝ)^2) ≤ _
        rw [← hd]
        nlinarith [sq_nonneg (torusDist i o)]
      have h1 : f i ^ 2 / (1 + torusDist i o) ^ 2 ≤ 25 * (f i ^ 2 / W i) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hden i]) (hW i)]
        nlinarith [sq_nonneg (f i)]
      have h2 : 0 ≤ 16 * (((b : ℝ) ^ 2)⁻¹ * f i ^ 2) := by positivity
      linarith
    · rw [not_forall] at hall
      obtain ⟨k, hk⟩ := hall
      rw [not_le] at hk
      have hdk : (n : ℝ) / 4 ≤ torusDist i o := by
        have hc : (coord o i k : ℝ)^2 ≤ torusDist i o ^ 2 := by
          rw [hd]
          exact single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (coord o i j : ℝ))
            (mem_univ k)
        have hh : |(coord o i k : ℝ)| ≤ torusDist i o :=
          (abs_le_of_sq_le_sq hc hdist)
        linarith
      have hden2 : (b : ℝ) ^ 2 / 16 ≤ (1 + torusDist i o) ^ 2 := by
        have : (b : ℝ) / 4 ≤ 1 + torusDist i o := by linarith
        have h0 : (0 : ℝ) ≤ b / 4 := by positivity
        nlinarith
      have h1 : f i ^ 2 / (1 + torusDist i o) ^ 2 ≤ 16 * (((b : ℝ) ^ 2)⁻¹ * f i ^ 2) := by
        rw [div_le_iff₀ (by linarith [hden i])]
        have : 16 * (((b : ℝ) ^ 2)⁻¹ * f i ^ 2) * ((b : ℝ) ^ 2 / 16) = f i ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hden2
          (by positivity : (0 : ℝ) ≤ 16 * (((b : ℝ) ^ 2)⁻¹ * f i ^ 2))]
      have h2 : 0 ≤ 25 * (u i ^ 2 / W i) := by have := hW i; positivity
      linarith
  -- the gradient of the cut function
  have hgrad : gradEnergy u ≤ 2 * gradEnergy f + 512 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) := by
    have hstep : ∀ x k, (u (x + unitSite k) - u x) ^ 2 ≤
        2 * (f (x + unitSite k) - f x) ^ 2 +
          128 * (((b : ℝ) ^ 2)⁻¹ * f x ^ 2) := by
      intro x k
      set e := unitSite k
      have hsplit : u (x + e) - u x =
          cutoff o (x + e) * (f (x + e) - f x) + (cutoff o (x + e) - cutoff o x) * f x := by
        simp only [u]; ring
      rw [hsplit]
      have hc0 := cutoff_nonneg o (x + e)
      have hc1 := cutoff_le_one o (x + e)
      have hcs := cutoff_step hn2 o x k
      have hcs' : (cutoff o (x + e) - cutoff o x) ^ 2 ≤ 64 / (b : ℝ) ^ 2 := by
        have h8 : 8 / (n : ℝ) ≤ 8 / b := by gcongr
        have := abs_le.1 (hcs.trans h8)
        have : (cutoff o (x + e) - cutoff o x) ^ 2 ≤ (8 / (b : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcs.trans h8) 2
        rw [div_pow] at this; norm_num at this; exact this
      have hA : (cutoff o (x + e) * (f (x + e) - f x)) ^ 2 ≤ (f (x + e) - f x) ^ 2 := by
        rw [mul_pow]
        have : cutoff o (x + e) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (f (x + e) - f x)]
      have hB : ((cutoff o (x + e) - cutoff o x) * f x) ^ 2 ≤ 64 * (((b : ℝ) ^ 2)⁻¹ * f x ^ 2) := by
        rw [mul_pow]
        calc (cutoff o (x + e) - cutoff o x) ^ 2 * f x ^ 2 ≤ 64 / (b : ℝ) ^ 2 * f x ^ 2 :=
              mul_le_mul_of_nonneg_right hcs' (sq_nonneg _)
          _ = _ := by ring
      nlinarith [sq_nonneg (cutoff o (x + e) * (f (x + e) - f x) -
        (cutoff o (x + e) - cutoff o x) * f x)]
    unfold gradEnergy
    calc ∑ x, ∑ k : Fin 4, (u (x + unitSite k) - u x) ^ 2
        ≤ ∑ x, ∑ k : Fin 4, (2 * (f (x + unitSite k) - f x) ^ 2 +
            128 * (((b : ℝ) ^ 2)⁻¹ * f x ^ 2)) :=
          sum_le_sum fun x _ => sum_le_sum fun k _ => hstep x k
      _ = 2 * ∑ x, ∑ k : Fin 4, (f (x + unitSite k) - f x) ^ 2 +
            512 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) := by
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_sum]
          ring_nf
  calc ∑ i, f i ^ 2 / (1 + torusDist i o) ^ 2
      ≤ ∑ i, (25 * (u i ^ 2 / W i) + 16 * (((b : ℝ) ^ 2)⁻¹ * f i ^ 2)) :=
        sum_le_sum fun i _ => hpt i
    _ = 25 * ∑ i, u i ^ 2 / W i + 16 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    _ ≤ 25 * (18 * (2 * gradEnergy f + 512 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2))) +
          16 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) := by
        gcongr
        exact hcore.trans (by gcongr)
    _ ≤ 240000 * sbForm b f := by
        rw [hsb]
        nlinarith [mul_nonneg (inv_nonneg.2 (sq_nonneg (b : ℝ))) hM]

end Phi44.Proofs
