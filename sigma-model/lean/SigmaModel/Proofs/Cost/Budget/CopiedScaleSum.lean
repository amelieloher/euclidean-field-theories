module

public import SigmaModel.Statements.Cost.Fixed
public import SigmaModel.Proofs.Cost.Budget.SeriesTools
public import SigmaModel.Proofs.Tools.Chain.Scales
public import Mathlib.Analysis.PSeries

/-! The geometric and reciprocal scale sums of L4942–L4951. -/

public section

open Filter

namespace SigmaModel.CostBudget

private theorem log_power_bound :
    ∃ M : ℝ, 1 < M ∧ ∀ x ≥ M, (1 + Real.log x) ^ 30 ≤ (2 : ℝ) ^ 30 * x := by
  have h := Tools.eventually_log_rpow_le 1 (a := 1 / 30) (ε := 1)
    (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨max 2 M, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith [le_max_left (2 : ℝ) M]
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≤ x ^ (1 / 30 : ℝ) := by
    simpa using hM x ((le_max_right 2 M).trans hx)
  have hr : 1 ≤ x ^ (1 / 30 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  calc
    _ ≤ (2 * x ^ (1 / 30 : ℝ)) ^ (30 : ℕ) := by
      gcongr
      · linarith [Real.log_nonneg hx1]
      · linarith
    _ = (2 : ℝ) ^ 30 * x := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 30 : ℝ)), ← Real.rpow_mul hx0.le]
      norm_num

private theorem summable_reciprocal {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => (1 + c * ((j : ℝ) + 1)) ^ (-3 : ℝ)) := by
  have h := Real.summable_nat_rpow.mpr (show (-3 : ℝ) < -1 by norm_num)
  have hs := ((summable_nat_add_iff 1).2 h).mul_left (c ^ (-3 : ℝ))
  refine hs.of_nonneg_of_le (fun j => by positivity) fun j => ?_
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← Real.mul_rpow hc.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

private theorem copied_geometric_term {L x y z Cstar K D r : ℝ} {l m : ℕ}
    (hL : 1 < L) (hz : 1 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (_hCs : 0 ≤ Cstar) (hK : 0 ≤ K) (hD : Cstar + 12 ≤ D) (hl : l < m)
    (hr : L ^ m * z ^ D ≤ r) (hlog : (1 + Real.log x) ^ 30 ≤ (2 : ℝ) ^ 30 * x) :
    (L ^ l * x ^ Cstar * (1 + Real.log x) ^ 30 /
      (r * Real.sqrt y) * (x / y) ^ K) * y ^ (7 : ℝ) ≤
      (2 : ℝ) ^ 30 * (1 / L) ^ (m - 1 - l) * (x / z) ^ (Cstar + 8 + K) := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz' : 0 < z := by linarith
  have hden : L ^ m * z ^ (Cstar + 8) ≤ r * Real.sqrt y := by
    calc
      _ ≤ L ^ m * z ^ D := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hz (by linarith)) (by positivity)
      _ ≤ r := hr
      _ ≤ r * Real.sqrt y := by
        have hs : 1 ≤ Real.sqrt y := by
          rw [Real.le_sqrt (by norm_num) hy.le]
          linarith
        have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
        nlinarith
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hratio : x / y ≤ x / z := by
    exact div_le_div_of_nonneg_left hx.le hz' hzy
  have hpow : x ^ Cstar * x * x ^ (7 : ℝ) = x ^ (Cstar + 8) := by
    calc
      _ = x ^ Cstar * x ^ (1 : ℝ) * x ^ (7 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  calc
    _ ≤ L ^ l * x ^ Cstar * ((2 : ℝ) ^ 30 * x) /
        (L ^ m * z ^ (Cstar + 8)) * (x / z) ^ K * x ^ (7 : ℝ) := by
      gcongr
    _ = (2 : ℝ) ^ 30 * (L ^ l / L ^ m) * (x / z) ^ (Cstar + 8 + K) := by
      rw [Real.rpow_add (x := x / z) (by positivity),
        Real.div_rpow hx.le hz'.le (Cstar + 8), ← hpow]
      ring
    _ ≤ _ := by
      gcongr
      have eq : L ^ l / L ^ m = (1 / L) ^ (m - l) := by
        rw [one_div_pow, pow_sub₀ L (by positivity) hl.le]
        field_simp
      rw [eq, show m - l = (m - 1 - l) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)

private theorem copied_reciprocal_term {x y q : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x)
    (hq : 0 < q) (hqx : q ≤ x) :
    (Real.sqrt (x / y) * x ^ (-10 : ℝ)) * y ^ (7 : ℝ) ≤ q ^ (-3 : ℝ) := by
  have hx : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hr : 1 ≤ x / y := (le_div_iff₀ hy').2 (by simpa using hyx)
  have hroot : Real.sqrt (x / y) ≤ x / y := by
    calc
      _ = (x / y) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (x / y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      _ = _ := Real.rpow_one _
  calc
    _ ≤ (x / y * x ^ (-10 : ℝ)) * y ^ (7 : ℝ) := by gcongr
    _ = x ^ (-9 : ℝ) * y ^ (6 : ℝ) := by
      have ex : x ^ (-9 : ℝ) = x * x ^ (-10 : ℝ) := by
        rw [show (-9 : ℝ) = 1 + -10 by norm_num, Real.rpow_add hx, Real.rpow_one]
      have ey : y ^ (7 : ℝ) = y * y ^ (6 : ℝ) := by
        rw [show (7 : ℝ) = 1 + 6 by norm_num, Real.rpow_add hy', Real.rpow_one]
      rw [ex, ey]
      field_simp
    _ ≤ x ^ (-9 : ℝ) * x ^ (6 : ℝ) := by gcongr
    _ = x ^ (-3 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hq hqx (by norm_num)

private theorem reversed_sum_bound {k m : ℕ} (hkm : k ≤ m)
    {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ j, 0 ≤ f j) :
    (∑ l ∈ Finset.range k, f (m - 1 - l)) ≤ ∑' j, f j := by
  calc
    _ ≤ ∑ l ∈ Finset.range m, f (m - 1 - l) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm) (fun _ _ _ => hn _)
    _ = ∑ l ∈ Finset.range m, f l := Finset.sum_range_reflect f m
    _ ≤ _ := hf.sum_le_tsum _ (fun j _ => hn j)

private theorem ratio_bound {B : ℕ → ℝ} {l m : ℕ} {C : ℝ} (hl : l < m)
    (hC : 0 ≤ C) (hb : 1 ≤ B m) (h : B l - B m ≤ C * ((m - l : ℕ) : ℝ)) :
    B l / B m ≤ 1 + C * (((m - 1 - l : ℕ) : ℝ) + 1) := by
  rw [show m - l = (m - 1 - l) + 1 by omega, Nat.cast_add, Nat.cast_one] at h
  rw [div_le_iff₀ (by linarith : 0 < B m)]
  nlinarith [mul_nonneg (mul_nonneg hC (show 0 ≤
    (((m - 1 - l : ℕ) : ℝ) + 1) by positivity)) (show 0 ≤ B m - 1 by linarith)]

end SigmaModel.CostBudget

namespace SigmaModel

open CostBudget

theorem CostCopiedScaleSum.proof : CostCopiedScaleSum.Stmt := by
  intro L hL c C Cstar K D hc hC hCs hK hD
  obtain ⟨M, hM, hlog⟩ := log_power_bound
  let ρ : ℝ := 1 / (L : ℝ)
  let a := Cstar + 8 + K
  let f (j : ℕ) := ρ ^ j * (1 + C * ((j : ℝ) + 1)) ^ a
  let g (j : ℕ) := (1 + c * ((j : ℝ) + 1)) ^ (-3 : ℝ)
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := by dsimp [ρ]; rw [div_lt_iff₀ (by positivity)]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hf : Summable f := summable_geometric_affine_rpow hρ hρ' hC ha
  have hg : Summable g := summable_reciprocal hc
  have hfn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hgn (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  let A := (2 : ℝ) ^ 30 * (∑' j, f j) + ∑' j, g j
  have hs₁ : 0 ≤ ∑' j, f j := tsum_nonneg hfn
  have hs₂ : 0 ≤ ∑' j, g j := tsum_nonneg hgn
  refine ⟨A, M, by dsimp [A]; positivity, hM, ?_⟩
  intro m k B hkm hm hcomp r hr
  have hBm : 1 ≤ B m := by linarith
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : B j ≤ B i := by
    have h := (hcomp i j hij hj).1
    linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) (j - i))]
  have hBk : 1 ≤ B k := hBm.trans (hmono k m hkm le_rfl)
  have hBk' : 0 < B k := by linarith
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hBk' (7 : ℝ))).mp
  have he : A * B k ^ (-7 : ℝ) * B k ^ (7 : ℝ) = A := by
    rw [mul_assoc, ← Real.rpow_add hBk']
    norm_num
  rw [he, Finset.sum_mul]
  calc
    _ ≤ ∑ l ∈ Finset.range k, ((2 : ℝ) ^ 30 * f (m - 1 - l) + g (k - 1 - l)) := by
      apply Finset.sum_le_sum
      intro l hl
      have hlk := Finset.mem_range.mp hl
      have hlm := hlk.trans_le hkm
      have hkl := hmono l k hlk.le hkm
      have hmk := hmono k m hkm le_rfl
      have hml := hmk.trans hkl
      have hBl : 0 < B l := by linarith
      rw [add_mul]
      apply add_le_add
      · refine (copied_geometric_term hL' hBm hmk hkl hCs hK hD hlm hr
          (hlog (B l) (hm.trans hml))).trans ?_
        dsimp only [f, a, ρ]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity)
            (ratio_bound hlm hC hBm (hcomp l m hlm.le le_rfl).2) ha) (by positivity)
      · have h := (hcomp l k hlk.le hkm).1
        rw [show k - l = (k - 1 - l) + 1 by omega, Nat.cast_add, Nat.cast_one] at h
        dsimp only [g]
        exact copied_reciprocal_term hBk hkl (by positivity)
          (by linarith)
    _ = (2 : ℝ) ^ 30 * (∑ l ∈ Finset.range k, f (m - 1 - l)) +
        ∑ l ∈ Finset.range k, g (k - 1 - l) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A := by
      dsimp [A]
      gcongr
      · exact reversed_sum_bound hkm hf hfn
      · exact reversed_sum_bound le_rfl hg hgn

end SigmaModel
