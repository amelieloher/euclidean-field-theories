module

public import Phi44Eps.Statements.Foundations.FndA.DingSongSun
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The algebraic step of the Ding–Song–Sun inequality

The finite witness for the inequality cited
in the proof of Lemma 5.5(ii) (`paper/phi44eps.tex`, lines 918 and 925).
-/

namespace Phi44Eps.Proofs

private theorem one_add_mul_pos {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    0 < 1 + u * v := by
  have huv : |u * v| < 1 := by
    rw [abs_mul]
    calc
      |u| * |v| ≤ |u| * 1 := mul_le_mul_of_nonneg_left hv.le (abs_nonneg u)
      _ < 1 := by simpa only [mul_one] using hu
  linarith only [(abs_lt.mp huv).1]

private theorem one_sub_tanh_add (x y : ℝ) :
    1 - Real.tanh (x + y) =
      (1 - Real.tanh x) * ((1 - Real.tanh y) / (1 + Real.tanh x * Real.tanh y)) := by
  have hxy := one_add_mul_pos (Real.abs_tanh_lt_one x) (Real.abs_tanh_lt_one y)
  have hadd : Real.tanh (x + y) =
      (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
    have hx := (Real.cosh_pos x).ne'
    have hy := (Real.cosh_pos y).ne'
    rw [Real.tanh_eq_sinh_div_cosh (x + y), Real.sinh_add, Real.cosh_add]
    simp only [Real.tanh_eq_sinh_div_cosh]
    rw [div_add_div _ _ hx hy, div_mul_div_comm, one_add_div (mul_ne_zero hx hy),
      div_div_div_cancel_right₀ (mul_ne_zero hx hy)]
  rw [hadd]
  field_simp [hxy.ne']
  ring

/-- At the smallest permitted value of `tanh z`, choose `d` to make the first bound
an equality when `a + b ≥ 0`. The two thresholds have sum two. -/
private theorem exists_cross_of_sum_nonneg {a b c : ℝ}
    (ha : -1 < a) (hab : 0 ≤ a + b) (hgap : 0 < 2 + a - b) (hc : 0 ≤ c)
    (hD : 0 < 1 + (a - b) / 2 * c) :
    ∃ d : ℝ, |d| < 1 ∧
      (1 - d) * (1 + a * c) ≤ (1 + (a - b) / 2 * c) * (1 + a * d) ∧
      (1 + d) * (1 - b * c) ≤ (1 + (a - b) / 2 * c) * (1 + b * d) := by
  let D := 1 + (a - b) / 2 * c
  let L₁ := (1 + a * c) / D
  have hL₁ : 1 ≤ L₁ := by
    apply (le_div_iff₀ hD).2
    have h := mul_nonneg hab hc
    linarith only [h]
  have hden : 0 < L₁ + a := by linarith only [hL₁, ha]
  let d := (L₁ - 1) / (L₁ + a)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hL₁) hden.le
  have hd₁ : d < 1 := (div_lt_one₀ hden).2 (by linarith only [ha])
  have hfirst : L₁ * (1 - d) = 1 + a * d := by
    have hmul : d * (L₁ + a) = L₁ - 1 := div_mul_cancel₀ _ hden.ne'
    linarith only [hmul]
  have hproduct : 0 ≤ (1 - d) * ((1 + b * d) - (2 - L₁) * (1 + d)) := by
    calc
      0 ≤ (a + b) * d + (2 + a - b) * d ^ 2 :=
        add_nonneg (mul_nonneg hab hd) (mul_nonneg hgap.le (sq_nonneg d))
      _ = (1 + a * d) * (1 + d) + (1 + b * d) * (1 - d) -
          2 * (1 - d) * (1 + d) := by ring
      _ = _ := by rw [← hfirst]; ring
  have hsecond : (2 - L₁) * (1 + d) ≤ 1 + b * d :=
    sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hd₁)).mp hproduct)
  have hscale₁ : L₁ * D = 1 + a * c := div_mul_cancel₀ _ hD.ne'
  have hscale₂ : (2 - L₁) * D = 1 - b * c := by
    calc
      _ = 2 * D - L₁ * D := by ring
      _ = _ := by rw [hscale₁]; dsimp [D]; ring
  refine ⟨d, by rwa [abs_of_nonneg hd], ?_, ?_⟩
  · calc
      (1 - d) * (1 + a * c) = D * (L₁ * (1 - d)) := by rw [← hscale₁]; ring
      _ ≤ D * (1 + a * d) := le_of_eq (congrArg (fun r => D * r) hfirst)
  · calc
      (1 + d) * (1 - b * c) = D * ((2 - L₁) * (1 + d)) := by rw [← hscale₂]; ring
      _ ≤ D * (1 + b * d) := mul_le_mul_of_nonneg_left hsecond hD.le

private theorem exists_cross {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hc : 0 ≤ c) (hD : 0 < 1 + (a - b) / 2 * c) :
    ∃ d : ℝ, |d| < 1 ∧
      (1 - d) * (1 + a * c) ≤ (1 + (a - b) / 2 * c) * (1 + a * d) ∧
      (1 + d) * (1 - b * c) ≤ (1 + (a - b) / 2 * c) * (1 + b * d) := by
  obtain ⟨ha₀, _⟩ := abs_lt.mp ha
  obtain ⟨_, hb₁⟩ := abs_lt.mp hb
  -- The open interval bounds suffice for either ordering of a and b.
  have hgap : 0 < 2 + a - b := by linarith only [ha₀, hb₁]
  by_cases hab : 0 ≤ a + b
  · exact exists_cross_of_sum_nonneg ha₀ hab hgap hc hD
  · have hdiff : -b - -a = a - b := by ring
    obtain ⟨d, hd, hfirst, hsecond⟩ :=
      exists_cross_of_sum_nonneg (a := -b) (b := -a)
        (by linarith only [hb₁]) (by linarith only [lt_of_not_ge hab])
        (by linarith only [hgap]) hc (by simpa only [hdiff] using hD)
    rw [hdiff] at hfirst hsecond
    refine ⟨-d, by simpa only [abs_neg] using hd, ?_, ?_⟩
    · simpa only [sub_neg_eq_add, ← sub_eq_add_neg, neg_mul, mul_neg] using hsecond
    · simpa only [sub_neg_eq_add, ← sub_eq_add_neg, neg_mul, mul_neg] using hfirst

/-- A cross-multiplied bound for the deficit from one gives the upper bound on tanh. -/
private theorem tanh_le_blend {x t H D : ℝ} (hD : 0 < D)
    (h : (1 - Real.tanh H) * (1 + Real.tanh x * Real.tanh t) ≤
      D * (1 + Real.tanh x * Real.tanh H)) :
    Real.tanh (x + t) ≤ (1 - Real.tanh t) / D * Real.tanh (x + H) +
      1 - (1 - Real.tanh t) / D := by
  let α := (1 - Real.tanh t) / D
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (Real.tanh_lt_one t).le) hD.le
  have hxt := one_add_mul_pos (Real.abs_tanh_lt_one x) (Real.abs_tanh_lt_one t)
  have hxH := one_add_mul_pos (Real.abs_tanh_lt_one x) (Real.abs_tanh_lt_one H)
  have hratio := (div_le_div_iff₀ hxH hxt).2 h
  have hdeficit : α * (1 - Real.tanh (x + H)) ≤ 1 - Real.tanh (x + t) := by
    rw [one_sub_tanh_add x H, one_sub_tanh_add x t]
    calc
      _ ≤ α * ((1 - Real.tanh x) * (D / (1 + Real.tanh x * Real.tanh t))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr (Real.tanh_lt_one x).le)) hα
      _ = _ := by dsimp [α]; field_simp [hD.ne', hxt.ne']
  rw [mul_sub, mul_one] at hdeficit
  linarith only [hdeficit]

/-- A single finite field shift gives both bounds of the Ding–Song–Sun algebraic step. -/
public theorem dingSongSunAlgebra : DingSongSun.partAlgebra.Stmt := by
  intro x y z t ht hxyz
  let a := Real.tanh x
  let b := Real.tanh y
  let c := Real.tanh t
  let D := 1 + c * Real.tanh z
  let D₀ := 1 + (a - b) / 2 * c
  have ha := Real.abs_tanh_lt_one x
  have hb := Real.abs_tanh_lt_one y
  have hc : 0 ≤ c := by
    dsimp [c]
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [ht])))
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hab : |(a - b) / 2| < 1 := by
    obtain ⟨ha₀, ha₁⟩ := abs_lt.mp ha
    obtain ⟨hb₀, hb₁⟩ := abs_lt.mp hb
    exact abs_lt.mpr ⟨by linarith only [ha₀, hb₁], by linarith only [ha₁, hb₀]⟩
  have hD₀ : 0 < D₀ := one_add_mul_pos hab (Real.abs_tanh_lt_one t)
  -- Increasing tanh z increases both bounds in their cross-multiplied form.
  have hD₀D : D₀ ≤ D := by
    have h : (a - b) / 2 ≤ Real.tanh z := (div_le_iff₀ two_pos).2 (by
      simpa only [a, b, mul_comm] using hxyz)
    simpa only [D₀, D, mul_comm c (Real.tanh z)] using
      add_le_add le_rfl (mul_le_mul_of_nonneg_right h hc)
  have hD := hD₀.trans_le hD₀D
  obtain ⟨d, hd, hfirst, hsecond⟩ := exists_cross ha hb hc hD₀
  let H := Real.artanh d
  have hH : Real.tanh H = d := Real.tanh_artanh (abs_lt.mp hd)
  have hx : (1 - d) * (1 + a * c) ≤ D * (1 + a * d) :=
    hfirst.trans (mul_le_mul_of_nonneg_right hD₀D (one_add_mul_pos ha hd).le)
  have hy : (1 + d) * (1 - b * c) ≤ D * (1 + b * d) :=
    hsecond.trans (mul_le_mul_of_nonneg_right hD₀D (one_add_mul_pos hb hd).le)
  refine ⟨H, tanh_le_blend hD (by simpa only [hH] using hx), ?_⟩
  have hneg : (1 - Real.tanh (-H)) * (1 + Real.tanh (-y) * Real.tanh t) ≤
      D * (1 + Real.tanh (-y) * Real.tanh (-H)) := by
    rw [Real.tanh_neg y, Real.tanh_neg H, hH, neg_mul_neg, neg_mul,
      sub_neg_eq_add, ← sub_eq_add_neg]
    exact hy
  have hright := tanh_le_blend hD hneg
  simp only [show -y + t = -(y - t) by ring, ← neg_add, Real.tanh_neg] at hright
  change (1 - c) / D * Real.tanh (y + H) - (1 - (1 - c) / D) ≤ Real.tanh (y - t)
  linarith only [hright]

end Phi44Eps.Proofs
