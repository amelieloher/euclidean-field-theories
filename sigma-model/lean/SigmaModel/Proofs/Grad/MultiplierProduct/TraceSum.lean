module

public import SigmaModel.Statements.Grad.Product
public import SigmaModel.Proofs.Grad.MultiplierProduct.PowerSum
public import SigmaModel.Proofs.Grad.MultiplierProduct.LogTaylor
public import SigmaModel.Proofs.Grad.MultiplierProduct.SummationByParts
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# p.grad.product/trace (`GradProductResult.traceSum : GradTraceSum.Stmt`)
P2:L3469–3471, L3478–3490. Summation by parts replaces `(n-2) c_j` by `γ` up to
`O(1/b_i)`; the expansion of `log (b_j / b_{j+1})` turns `γ / b_j` into the logarithm.
The name is in the namespace of p.grad.product, which uses it.
-/

public section

open scoped BigOperators

namespace SigmaModel

namespace GradProductResult

/-- All strengths below `i` are comparable from above with the one at `i`. -/
private theorem inv_le_div {J i j : ℕ} {H B : ℝ} {b : ℕ → ℝ} (hB : 0 < B)
    (hb : ∀ k ≤ J, (H + (J - k : ℕ)) / B ≤ b k ∧ b k ≤ B * (H + (J - k : ℕ)))
    (hji : j ≤ i) (hi : i ≤ J) (hbj : 0 < b j) (hbi : 0 < b i) :
    (b j)⁻¹ ≤ B ^ 2 / b i := by
  have hle : H + ((J - i : ℕ) : ℝ) ≤ H + (J - j : ℕ) := by
    have h : J - i ≤ J - j := by omega
    exact add_le_add_right (Nat.cast_le.2 h) H
  have h1 := (hb j (hji.trans hi)).1
  rw [div_le_iff₀ hB] at h1
  have h2 : b i ≤ B * (b j * B) :=
    (hb i hi).2.trans (mul_le_mul_of_nonneg_left (hle.trans h1) hB.le)
  rw [inv_eq_one_div, div_le_div_iff₀ hbj hbi]
  linarith [show B * (b j * B) = B ^ 2 * b j by ring]

/-- The sum of `b_j^(-2)` below `i`. -/
private theorem sum_inv_sq_le {J i : ℕ} {H B : ℝ} {b : ℕ → ℝ} (hH : 1 ≤ H) (hB : 0 < B)
    (hb : ∀ k ≤ J, (H + (J - k : ℕ)) / B ≤ b k ∧ b k ≤ B * (H + (J - k : ℕ)))
    (hi : i ≤ J) (hbi : 0 < b i) :
    ∑ j ∈ Finset.range i, (b j)⁻¹ ^ 2 ≤ B ^ 3 / b i := by
  set m : ℝ := H + (J - i : ℕ) with hm
  have hm0 : 0 < m := by
    have : (0 : ℝ) ≤ (J - i : ℕ) := Nat.cast_nonneg _
    linarith
  have hterm : ∀ j ∈ Finset.range i, (b j)⁻¹ ^ 2 ≤
      B ^ 2 * (m + (i - j : ℕ)) ^ (-(1 + 1 : ℝ)) := by
    intro j hj
    have hji : j < i := Finset.mem_range.1 hj
    have he : H + ((J - j : ℕ) : ℝ) = m + (i - j : ℕ) := by
      rw [hm, show J - j = (J - i) + (i - j) by omega, Nat.cast_add, add_assoc]
    have hpos : 0 < m + (i - j : ℕ) := by positivity
    have hlow : (m + (i - j : ℕ)) / B ≤ b j := he ▸ (hb j (hji.le.trans hi)).1
    have h := pow_le_pow_left₀ (inv_nonneg.2 ((div_pos hpos hB).le.trans hlow))
      (inv_anti₀ (div_pos hpos hB) hlow) 2
    refine h.trans (le_of_eq ?_)
    rw [show -(1 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hpos.le, Real.rpow_two, inv_div,
      div_pow, div_eq_mul_inv]
  have hreflect : ∑ j ∈ Finset.range i, (m + (i - j : ℕ)) ^ (-(1 + 1 : ℝ)) =
      ∑ k ∈ Finset.range i, (m + (k + 1 : ℕ)) ^ (-(1 + 1 : ℝ)) := by
    rw [← Finset.sum_range_reflect (fun k => (m + (k + 1 : ℕ)) ^ (-(1 + 1 : ℝ))) i]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j < i := Finset.mem_range.1 hj
    rw [show i - 1 - j + 1 = i - j by omega]
  have htail := sum_range_add_rpow_neg_le (p := 1) one_pos hm0 i
  rw [Real.rpow_neg_one, div_one] at htail
  have hbm : m⁻¹ ≤ B / b i := by
    rw [inv_eq_one_div, div_le_div_iff₀ hm0 hbi, one_mul]
    exact (hb i hi).2
  calc ∑ j ∈ Finset.range i, (b j)⁻¹ ^ 2
      ≤ ∑ j ∈ Finset.range i, B ^ 2 * (m + (i - j : ℕ)) ^ (-(1 + 1 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = B ^ 2 * ∑ k ∈ Finset.range i, (m + (k + 1 : ℕ)) ^ (-(1 + 1 : ℝ)) := by
        rw [← Finset.mul_sum, hreflect]
    _ ≤ B ^ 2 * (B / b i) := mul_le_mul_of_nonneg_left (htail.trans hbm) (sq_nonneg _)
    _ = B ^ 3 / b i := by ring

/-- A partial geometric sum is at most the full series. -/
private theorem sum_geometric_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (i : ℕ) :
    ∑ k ∈ Finset.range i, r ^ k ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ fun k _ => pow_nonneg hr k

/-- The boundary errors of the clock are summable, since `R̄_{j+1} = m L^(J-j-1)`. -/
private theorem sum_boundary_le {L J l i m : ℕ} {a : ℝ} {Rbar : ℕ → ℕ} (hL : 2 ≤ L)
    (ha : 0 < a) (hm : 0 < m) (hR : ∀ j ≤ J, Rbar j = m * L ^ (J - j)) (hi : i ≤ J) :
    ∑ j ∈ Finset.Ico l i, Real.exp (-a * Rbar (j + 1)) ≤ (1 - Real.exp (-a))⁻¹ := by
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ j ∈ Finset.range i,
      Real.exp (-a * Rbar (j + 1)) ≤ Real.exp (-a) ^ (i - 1 - j) := by
    intro j hj
    have hji : j < i := Finset.mem_range.1 hj
    have hk : i - 1 - j ≤ Rbar (j + 1) := by
      rw [hR (j + 1) (by omega)]
      have h1 : J - (j + 1) < L ^ (J - (j + 1)) := Nat.lt_pow_self (by omega)
      have h2 : L ^ (J - (j + 1)) ≤ m * L ^ (J - (j + 1)) := Nat.le_mul_of_pos_left _ hm
      omega
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hk) ha.le
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range i)
    (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
    (fun j _ _ => (Real.exp_pos _).le)).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_range_reflect (fun k => Real.exp (-a) ^ k) i]
  exact sum_geometric_le (Real.exp_pos _).le hr1 i

/-- One clock step: `γ / b` is the decrement of `log b` up to summable errors.
Here `x` is the next strength and `e` collects the geometric and boundary errors. -/
private theorem log_step {γ B b x e : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hb : 1 ≤ b)
    (hbig : 2 * B ≤ b) (hx : 0 < x) (hinc : |x - b| ≤ B)
    (hclock : |x - b + γ + γ / (2 * Real.pi * b)| ≤ B * (e + b ^ (-(3 / 2 : ℝ)))) :
    |γ * b⁻¹ - (Real.log b - Real.log x)| ≤
      (γ / (2 * Real.pi) + 2 * B ^ 2 + B) * b⁻¹ ^ 2 + B * e * b⁻¹ := by
  have hb0 : 0 < b := by linarith
  have hbi : 0 ≤ b⁻¹ := inv_nonneg.2 hb0.le
  set y : ℝ := (x - b) * b⁻¹ with hy
  have hyabs : |y| ≤ B * b⁻¹ := by
    rw [hy, abs_mul, abs_of_nonneg hbi]
    exact mul_le_mul_of_nonneg_right hinc hbi
  have hyhalf : |y| ≤ 1 / 2 := by
    refine hyabs.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hb0]
    linarith
  have hlog : Real.log (1 + y) = Real.log x - Real.log b := by
    have h : 1 + y = x / b := by
      rw [hy]
      field_simp
      ring
    rw [h, Real.log_div hx.ne' hb0.ne']
  have htaylor : |Real.log (1 + y) - y| ≤ 2 * B ^ 2 * b⁻¹ ^ 2 := by
    refine (abs_log_one_add_sub_self_le hyhalf).trans ?_
    have h := pow_le_pow_left₀ (abs_nonneg y) hyabs 2
    rw [sq_abs, mul_pow] at h
    linarith
  set d : ℝ := x - b + γ + γ / (2 * Real.pi * b) with hd
  have hpow : b ^ (-(3 / 2 : ℝ)) ≤ b⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have hdb : |d * b⁻¹| ≤ B * e * b⁻¹ + B * b⁻¹ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hbi]
    have h := hclock.trans (mul_le_mul_of_nonneg_left (add_le_add_right hpow e) hB)
    refine (mul_le_mul_of_nonneg_right h hbi).trans (le_of_eq ?_)
    ring
  have hπ : 0 ≤ γ / (2 * Real.pi) * b⁻¹ ^ 2 :=
    mul_nonneg (div_nonneg hγ (by positivity)) (sq_nonneg _)
  have hsplit : γ * b⁻¹ - (Real.log b - Real.log x) =
      (Real.log (1 + y) - y) + (d * b⁻¹ - γ / (2 * Real.pi) * b⁻¹ ^ 2) := by
    rw [hlog, hy, hd]
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h := abs_sub (d * b⁻¹) (γ / (2 * Real.pi) * b⁻¹ ^ 2)
  rw [abs_of_nonneg hπ] at h
  linarith

/-- The variation of `1 / b` in one step with a bounded increment. -/
private theorem abs_inv_sub_inv_le {B b x : ℝ} (hb : 0 < b) (hbig : 2 * B ≤ b)
    (hinc : |x - b| ≤ B) : |x⁻¹ - b⁻¹| ≤ 2 * B * b⁻¹ ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hinc
  have hx : b / 2 ≤ x := by linarith [(abs_le.1 hinc).1]
  have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx
  rw [inv_sub_inv hx0.ne' hb.ne', abs_div, abs_of_pos (mul_pos hx0 hb), abs_sub_comm,
    div_le_iff₀ (mul_pos hx0 hb)]
  have he : 2 * B * b⁻¹ ^ 2 * (x * b) = B * (2 * x * b⁻¹) := by
    field_simp
  have h1 : 1 ≤ 2 * x * b⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div₀ hb]
    linarith
  rw [he]
  exact hinc.trans (le_mul_of_one_le_right hB h1)

/-- p.grad.product/trace, P2:L3469–3471 and L3478–3490. -/
theorem traceSum : GradTraceSum.Stmt := by
  intro n L hn hL B ρ a hB hρ hρ1 ha
  have hν : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hγ : 0 ≤ stiffGamma n L := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    exact div_nonneg (mul_nonneg hν (Real.log_nonneg hL1)) (by positivity)
  have hB0 : 0 < B := by linarith
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set ν : ℝ := (n : ℝ) - 2 with hνdef
  set γ : ℝ := stiffGamma n L with hγdef
  set K : ℝ := γ / (2 * Real.pi) + 2 * B ^ 2 + B with hK
  set S : ℝ := (1 - ρ)⁻¹ + (1 - Real.exp (-a))⁻¹ with hS
  have hK0 : 0 ≤ K := by
    have : 0 ≤ γ / (2 * Real.pi) := div_nonneg hγ (by positivity)
    positivity
  have hS0 : 0 ≤ S := add_nonneg (inv_nonneg.2 (by linarith)) (inv_nonneg.2 (by linarith))
  set C : ℝ := ν * B * B ^ 3 + B * (1 + B ^ 2 + 2 * B * B ^ 3) + K * B ^ 3 + B * S * B ^ 2
    with hC
  have hC0 : 0 < C := by
    have h1 : 0 ≤ ν * B * B ^ 3 := by positivity
    have h2 : 0 < B * (1 + B ^ 2 + 2 * B * B ^ 3) := by positivity
    have h3 : 0 ≤ K * B ^ 3 := by positivity
    have h4 : 0 ≤ B * S * B ^ 2 := by positivity
    linarith
  refine ⟨C, 2 * B, hC0, by linarith, ?_⟩
  intro J H b c c₀ Rbar hH hclock hc hpref l i hli hi
  obtain ⟨hcomp, hinc, hstep, m, hm, hR⟩ := hclock
  have hH1 : 1 ≤ H := by linarith
  have hbig : ∀ j ≤ J, 2 * B ≤ b j := fun j hj => hH.trans (hcomp j hj).1
  have hbpos : ∀ j ≤ J, 0 < b j := fun j hj => by linarith [hbig j hj]
  have hmem : ∀ j ∈ Finset.Ico l i, j < J := fun j hj => (Finset.mem_Ico.1 hj).2.trans_le hi
  have hbi := hbpos i hi
  have hinv : ∀ j ≤ i, (b j)⁻¹ ≤ B ^ 2 / b i := fun j hj =>
    inv_le_div hB0 (fun k hk => (hcomp k hk).2) hj hi (hbpos j (hj.trans hi)) hbi
  have hsq : ∑ j ∈ Finset.Ico l i, (b j)⁻¹ ^ 2 ≤ B ^ 3 / b i :=
    (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range i)
      (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
      (fun j _ _ => sq_nonneg _)).trans
      (sum_inv_sq_le hH1 hB0 (fun k hk => (hcomp k hk).2) hi hbi)
  -- the difference of the two chains
  have h1 : |∑ j ∈ Finset.Ico l i, ν * (c j - c₀ j) * (b j)⁻¹| ≤ ν * B * B ^ 3 / b i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ j ∈ Finset.Ico l i,
        |ν * (c j - c₀ j) * (b j)⁻¹| ≤ ν * B * (b j)⁻¹ ^ 2 := by
      intro j hj
      have hj0 : 0 ≤ (b j)⁻¹ := inv_nonneg.2 (hbpos j (hmem j hj).le).le
      rw [abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg hj0]
      have h := (hc j (hmem j hj)).2.2
      rw [div_eq_mul_inv] at h
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hν) hj0).trans
        (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum h).trans ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hν hB0.le)
  -- summation by parts for the reference chain
  have h2 : |∑ j ∈ Finset.Ico l i, (ν * c₀ j - γ) * (b j)⁻¹| ≤
      B * (1 + B ^ 2 + 2 * B * B ^ 3) / b i := by
    have h := abs_sum_Ico_mul_le_of_prefix (fun j => ν * c₀ j - γ) (fun j => (b j)⁻¹)
      (J := J) (M := B) hpref hli hi
    refine h.trans ?_
    have hvar : ∑ j ∈ Finset.Ico l i, |(b (j + 1))⁻¹ - (b j)⁻¹| ≤ 2 * B * (B ^ 3 / b i) := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans
        ((Finset.mul_sum _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * B)))
      exact abs_inv_sub_inv_le (hbpos j (hmem j hj).le) (hbig j (hmem j hj).le)
        (hinc j (hmem j hj))
    rw [abs_of_nonneg (inv_nonneg.2 hbi.le),
      abs_of_nonneg (inv_nonneg.2 (hbpos l (hli.trans hi)).le), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0.le
    refine (add_le_add (add_le_add (le_refl (b i)⁻¹) (hinv l hli)) hvar).trans (le_of_eq ?_)
    ring
  -- expansion of the logarithm
  have h3 : |∑ j ∈ Finset.Ico l i, (γ * (b j)⁻¹ - (Real.log (b j) - Real.log (b (j + 1))))| ≤
      (K * B ^ 3 + B * S * B ^ 2) / b i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    set e : ℕ → ℝ := fun j => ρ ^ j + Real.exp (-a * Rbar (j + 1)) with he
    have he0 : ∀ j, 0 ≤ e j := fun j => add_nonneg (pow_nonneg hρ.le _) (Real.exp_pos _).le
    have h : ∀ j ∈ Finset.Ico l i,
        |γ * (b j)⁻¹ - (Real.log (b j) - Real.log (b (j + 1)))| ≤
          K * (b j)⁻¹ ^ 2 + B * (B ^ 2 / b i) * e j := by
      intro j hj
      have hjJ := hmem j hj
      have hclk : |b (j + 1) - b j + γ + γ / (2 * Real.pi * b j)| ≤
          B * (e j + b j ^ (-(3 / 2 : ℝ))) := by
        refine (hstep j hjJ).trans (le_of_eq ?_)
        simp only [he]
        ring
      have hs := log_step hγ hB0.le (by linarith [hbig j hjJ.le]) (hbig j hjJ.le)
        (hbpos (j + 1) (by omega)) (hinc j hjJ) hclk
      refine hs.trans (add_le_add le_rfl ?_)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hinv j (Finset.mem_Ico.1 hj).2.le) hB0.le) (he0 j)
    have hsume : ∑ j ∈ Finset.Ico l i, e j ≤ S := by
      rw [he, Finset.sum_add_distrib]
      refine add_le_add ?_ (sum_boundary_le hL ha hm hR hi)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range i)
        (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
        (fun j _ _ => pow_nonneg hρ.le _)).trans (sum_geometric_le hρ.le hρ1 i)
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left hsq hK0)
      (mul_le_mul_of_nonneg_left hsume
        (mul_nonneg hB0.le (div_nonneg (sq_nonneg _) hbi.le)))).trans (le_of_eq ?_)
    ring
  have htel : ∑ j ∈ Finset.Ico l i, (Real.log (b j) - Real.log (b (j + 1))) =
      Real.log (b l / b i) := by
    have h := Finset.sum_Ico_sub (fun k => Real.log (b k)) hli
    have h' := congrArg Neg.neg h
    rw [← Finset.sum_neg_distrib] at h'
    simp only [neg_sub] at h'
    rw [h', Real.log_div (hbpos l (hli.trans hi)).ne' hbi.ne']
  have hsplit : ν * (∑ j ∈ Finset.Ico l i, c j / b j) - Real.log (b l / b i) =
      (∑ j ∈ Finset.Ico l i, ν * (c j - c₀ j) * (b j)⁻¹) +
      (∑ j ∈ Finset.Ico l i, (ν * c₀ j - γ) * (b j)⁻¹) +
      ∑ j ∈ Finset.Ico l i, (γ * (b j)⁻¹ - (Real.log (b j) - Real.log (b (j + 1)))) := by
    rw [← htel, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans (le_of_eq ?_)
  rw [hC]
  ring

end GradProductResult

end SigmaModel
