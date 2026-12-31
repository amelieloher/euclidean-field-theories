module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Series estimates for the limiting critical flow

The estimates below control the sums in the proof of `p.flow`,
`paper/phi44.tex` lines 2963–2973.
-/

open Filter
open scoped BigOperators Topology

namespace Phi44.Proofs

private theorem telescopingMajorant (f F : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hF : ∀ i, 0 ≤ F i) (h : ∀ i, f i ≤ F i - F (i + 1)) :
    Summable f ∧ ∑' i, f i ≤ F 0 := by
  have ht (n : ℕ) : ∑ i ∈ Finset.range n, f i ≤ F 0 - F n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, h n]
  have hb (n : ℕ) : ∑ i ∈ Finset.range n, f i ≤ F 0 := by
    linarith only [ht n, hF n]
  exact ⟨summable_of_sum_range_le hf hb, Real.tsum_le_of_sum_range_le hf hb⟩

/-- Shifted square and cubic reciprocal series, with their tail bounds. -/
private theorem criticalFlow_reciprocalSeries {a : ℝ} (ha : 1 ≤ a) :
    (Summable (fun i : ℕ => 1 / (a + i) ^ 2) ∧
      ∑' i : ℕ, 1 / (a + i) ^ 2 ≤ 2 / a) ∧
    (Summable (fun i : ℕ => 1 / (a + i) ^ 3) ∧
      ∑' i : ℕ, 1 / (a + i) ^ 3 ≤ 2 / a ^ 2) := by
  constructor
  · have h := telescopingMajorant (fun i => 1 / (a + i) ^ 2)
        (fun i => 2 / (a + i)) (fun _ => by positivity) (fun _ => by positivity) ?_
    · simpa only [Nat.cast_zero, add_zero] using h
    · intro i
      let x : ℝ := a + i
      have hx : 1 ≤ x := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
      have hx₀ : 0 < x := by linarith
      have hx₁ : 0 < x + 1 := by linarith
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      change 1 / x ^ 2 ≤ 2 / x - 2 / (x + 1)
      field_simp [hx₀.ne', hx₁.ne']
      nlinarith only [hx]
  · have h := telescopingMajorant (fun i => 1 / (a + i) ^ 3)
        (fun i => 2 / (a + i) ^ 2) (fun _ => by positivity) (fun _ => by positivity) ?_
    · simpa only [Nat.cast_zero, add_zero] using h
    · intro i
      let x : ℝ := a + i
      have hx : 1 ≤ x := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
      have hx₀ : 0 < x := by linarith
      have hx₁ : 0 < x + 1 := by linarith
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      change 1 / x ^ 3 ≤ 2 / x ^ 2 - 2 / (x + 1) ^ 2
      field_simp [hx₀.ne', hx₁.ne']
      nlinarith only [hx, sq_nonneg x]

/-- The harmonic bound used in the inverse-coupling estimate. -/
private theorem criticalFlow_harmonicBound {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (a + i) ≤ 2 * Real.log (1 + n / a) := by
  have ha₀ : 0 < a := by linarith
  have hstep (i : ℕ) :
      1 / (a + i) ≤ 2 * (Real.log (a + (i + 1 : ℕ)) - Real.log (a + i)) := by
    let x : ℝ := a + i
    have hx : 1 ≤ x := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
    have hx₀ : 0 < x := by linarith
    have hx₁ : 0 < x + 1 := by linarith
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    change 1 / x ≤ 2 * (Real.log (x + 1) - Real.log x)
    rw [← Real.log_div hx₁.ne' hx₀.ne']
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx₁ hx₀)
    rw [inv_div] at hlog
    have he : 1 - x / (x + 1) = 1 / (x + 1) := by
      field_simp
      ring
    rw [he] at hlog
    calc
      1 / x ≤ 2 / (x + 1) := by
        apply (div_le_div_iff₀ hx₀ hx₁).2
        linarith
      _ ≤ 2 * Real.log ((x + 1) / x) := by
        rw [div_eq_mul_inv]
        rw [one_div] at hlog
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
  calc
    _ ≤ ∑ i ∈ Finset.range n, 2 * (Real.log (a + (i + 1 : ℕ)) - Real.log (a + i)) :=
      Finset.sum_le_sum fun i _ => hstep i
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i : ℕ => Real.log (a + i)), Nat.cast_zero, add_zero,
        ← Real.log_div (by positivity : 0 < a + (n : ℝ)).ne' ha₀.ne']
      congr 2
      field_simp

private theorem flowTailBounds {l u q : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hq : 0 ≤ q) (hq₁ : q < 1) {a : ℝ} (ha : 1 ≤ a)
    {x : ℕ → ℝ} (hlo : ∀ i : ℕ, l / (a + i) ≤ x i)
    (hhi : ∀ i : ℕ, x i ≤ u / (a + i)) (m n : ℕ) :
    (∑ i ∈ Finset.range n, x (m + i) ^ 2) ≤ (2 * u ^ 2 / l) * x m ∧
    (∑ i ∈ Finset.range n, (x (m + i) ^ 3 + q ^ (m + i) * x (m + i) ^ 2)) ≤
      ((2 * u ^ 3 + u ^ 2 * (1 - q)⁻¹) / l ^ 2) * x m ^ 2 := by
  let d : ℝ := a + m
  have hd : 1 ≤ d := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have hd₀ : 0 < d := by linarith
  have hx (i : ℕ) : 0 ≤ x i := (div_pos hl (by positivity)).le.trans (hlo i)
  have hhigh (i : ℕ) : x (m + i) ≤ u / (d + i) := by
    simpa only [Nat.cast_add, ← add_assoc, d] using hhi (m + i)
  have hlow : 1 / d ≤ x m / l := by
    apply (le_div_iff₀ hl).2
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact hlo m
  obtain ⟨⟨hs₂, ht₂⟩, hs₃, ht₃⟩ := criticalFlow_reciprocalSeries hd
  have hsum₂ := (hs₂.sum_le_tsum (Finset.range n) fun i _ => by positivity).trans ht₂
  have hsum₃ := (hs₃.sum_le_tsum (Finset.range n) fun i _ => by positivity).trans ht₃
  have hgeo : ∑ i ∈ Finset.range n, q ^ i ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq₁]
    exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun i _ => pow_nonneg hq i)
  have hqshift (i : ℕ) : q ^ (m + i) ≤ q ^ i := by
    rw [pow_add]
    exact mul_le_of_le_one_left (pow_nonneg hq i) (pow_le_one₀ hq hq₁.le)
  constructor
  · calc
      _ ≤ ∑ i ∈ Finset.range n, u ^ 2 * (1 / (d + i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [div_pow, mul_one_div] using pow_le_pow_left₀ (hx _) (hhigh i) 2
      _ ≤ u ^ 2 * (2 / d) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum₂ (sq_nonneg u)
      _ = (2 * u ^ 2) * (1 / d) := by ring
      _ ≤ (2 * u ^ 2) * (x m / l) := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = _ := by ring
  · have hcube : ∑ i ∈ Finset.range n, x (m + i) ^ 3 ≤ u ^ 3 * (2 / d ^ 2) := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, u ^ 3 * (1 / (d + i) ^ 3) := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [div_pow, mul_one_div] using pow_le_pow_left₀ (hx _) (hhigh i) 3
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum₃ (by positivity)
    have hweighted : ∑ i ∈ Finset.range n, q ^ (m + i) * x (m + i) ^ 2 ≤
        (u / d) ^ 2 * (1 - q)⁻¹ := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, (u / d) ^ 2 * q ^ i := by
          apply Finset.sum_le_sum
          intro i _
          have hxi : x (m + i) ≤ u / d :=
            (hhigh i).trans (div_le_div_of_nonneg_left hu.le hd₀
              (le_add_of_nonneg_right (Nat.cast_nonneg i)))
          rw [mul_comm ((u / d) ^ 2)]
          exact mul_le_mul (hqshift i) (pow_le_pow_left₀ (hx _) hxi 2)
            (sq_nonneg _) (pow_nonneg hq i)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hgeo (sq_nonneg _)
    rw [Finset.sum_add_distrib]
    calc
      _ ≤ _ + _ := add_le_add hcube hweighted
      _ = (2 * u ^ 3 + u ^ 2 * (1 - q)⁻¹) * (1 / d) ^ 2 := by ring_nf
      _ ≤ (2 * u ^ 3 + u ^ 2 * (1 - q)⁻¹) * (x m / l) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 2) (by positivity)
      _ = _ := by ring

private theorem flowTelescopingBound {f e : ℕ → ℝ} {a B : ℝ}
    (hf : Tendsto f atTop (𝓝 a))
    (hB : ∀ n : ℕ, ∑ i ∈ Finset.range n, e i ≤ B)
    (hstep : ∀ i, |f (i + 1) - f i| ≤ e i) :
    |a - f 0| ≤ B := by
  apply le_of_tendsto' ((hf.sub_const (f 0)).abs)
  intro n
  calc
    |f n - f 0| = |∑ i ∈ Finset.range n, (f (i + 1) - f i)| := by
      rw [Finset.sum_range_sub f]
    _ ≤ ∑ i ∈ Finset.range n, |f (i + 1) - f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, e i := Finset.sum_le_sum fun i _ => hstep i
    _ ≤ B := hB n

private theorem flowBoundedIncrements {f e : ℕ → ℝ} {B : ℝ}
    (hB : ∀ n : ℕ, ∑ i ∈ Finset.range n, e i ≤ B)
    (hstep : ∀ i, |f (i + 1) - f i| ≤ e i) :
    ∃ a : ℝ, Tendsto f atTop (𝓝 a) := by
  let v (i : ℕ) := f (i + 1) - f i
  have hs : Summable (fun i => |v i|) :=
    summable_of_sum_range_le (fun i => abs_nonneg (v i))
      (fun n => (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hstep i).trans (hB n))
  have hv : Summable v := .of_norm (by simpa only [Real.norm_eq_abs] using hs)
  refine ⟨(∑' i, v i) + f 0, ?_⟩
  have ht := hv.hasSum.tendsto_sum_nat.add_const (f 0)
  convert ht using 1
  funext n
  dsimp only [v]
  rw [Finset.sum_range_sub f, sub_add_cancel]

private theorem flowInvStep {x y β E w R U : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxU : x ≤ U) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hE : 0 ≤ E) (hβ : 0 ≤ β) (hR : 0 ≤ R) (hxy : x / y ≤ R)
    (hstep : |y - (x - β * x ^ 2)| ≤ E * (x ^ 3 + w * x ^ 2)) :
    |1 / y - 1 / x - β| ≤ R * (E + β * (β + E * (U + 1))) * (x + w) := by
  have hd : |x - y| ≤ (β + E * (U + 1)) * x ^ 2 := by
    calc
      _ = |-(y - (x - β * x ^ 2)) + β * x ^ 2| := by congr 1; ring
      _ ≤ |y - (x - β * x ^ 2)| + β * x ^ 2 := by
        have h := abs_add_le (-(y - (x - β * x ^ 2))) (β * x ^ 2)
        rw [abs_neg, abs_of_nonneg (show 0 ≤ β * x ^ 2 from mul_nonneg hβ (sq_nonneg x))] at h
        exact h
      _ ≤ E * (x ^ 3 + w * x ^ 2) + β * x ^ 2 := add_le_add_left hstep _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (add_le_add hxU hw₁) (sq_nonneg x)) hE
        linarith only [show E * ((x + w) * x ^ 2) ≤ E * ((U + 1) * x ^ 2) from h]
  have hid : 1 / y - 1 / x - β =
      (x / y) * (-(y - (x - β * x ^ 2)) / x ^ 2 + β * ((x - y) / x)) := by
    field_simp [hx.ne', hy.ne']
    ring
  have h₁ : |-(y - (x - β * x ^ 2)) / x ^ 2| ≤ E * (x + w) := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg x)]
    apply (div_le_iff₀ (sq_pos_of_pos hx)).2
    exact hstep.trans_eq (by ring)
  have hU : 0 ≤ U := hx.le.trans hxU
  have hc : 0 ≤ β + E * (U + 1) := by positivity
  have h₂ : |β * ((x - y) / x)| ≤ β * (β + E * (U + 1)) * x := by
    rw [abs_mul, abs_of_nonneg hβ, abs_div, abs_of_pos hx]
    have h : |x - y| / x ≤ (β + E * (U + 1)) * x :=
      (div_le_iff₀ hx).2 (hd.trans_eq (by ring))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hβ
  rw [hid, abs_mul, abs_of_nonneg (div_nonneg hx.le hy.le)]
  calc
    _ ≤ (x / y) * (E * (x + w) + β * (β + E * (U + 1)) * x) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity)
    _ ≤ R * (E * (x + w) + β * (β + E * (U + 1)) * x) :=
      mul_le_mul_of_nonneg_right hxy (by positivity)
    _ ≤ _ := by
      have hh := mul_nonneg (mul_nonneg (mul_nonneg hR hβ) hc) hw
      linarith only [hh]

private theorem flowInverseBound {l u q β E g : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hq : 0 ≤ q) (hq₁ : q < 1) (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hg : 0 < g) (hg₁ : g ≤ 1) {x : ℕ → ℝ}
    (hlo : ∀ i : ℕ, l / (g⁻¹ + i) ≤ x i)
    (hhi : ∀ i : ℕ, x i ≤ u / (g⁻¹ + i)) (hinit : |x 0 - g| ≤ E * g ^ 2)
    (hstep : ∀ i, |x (i + 1) - (x i - β * x i ^ 2)| ≤
      E * (x i ^ 3 + q ^ i * x i ^ 2)) (m : ℕ) :
    |1 / x m - (1 / g + β * m)| ≤
      (E / l + (2 * u / l) * (E + β * (β + E * (u + 1))) * (2 * u + (1 - q)⁻¹)) *
        (1 + Real.log (1 + g * m)) := by
  let a := g⁻¹
  have ha : 1 ≤ a := (one_le_inv₀ hg).2 hg₁
  have hd (i : ℕ) : 0 < a + i := by positivity
  have hx (i : ℕ) : 0 < x i := (div_pos hl (hd i)).trans_le (hlo i)
  have hlo₀ : l * g ≤ x 0 := by simpa only [Nat.cast_zero, add_zero, div_inv_eq_mul] using hlo 0
  have hinit' : |1 / x 0 - 1 / g| ≤ E / l := by
    have he : 1 / x 0 - 1 / g = -(x 0 - g) / (x 0 * g) := by
      field_simp [(hx 0).ne', hg.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos (mul_pos (hx 0) hg)]
    apply (div_le_iff₀ (mul_pos (hx 0) hg)).2
    refine hinit.trans ?_
    rw [show E / l * (x 0 * g) = (E * (x 0 * g)) / l by ring]
    apply (le_div_iff₀ hl).2
    have hp := mul_le_mul_of_nonneg_right hlo₀ (mul_nonneg hE hg.le)
    linarith only [hp]
  let R := 2 * u / l
  let K := R * (E + β * (β + E * (u + 1)))
  have hK : 0 ≤ K := by positivity
  have hstep' (i : ℕ) : |1 / x (i + 1) - 1 / x i - β| ≤ K * (x i + q ^ i) := by
    have hxU : x i ≤ u :=
      (hhi i).trans (div_le_self hu.le (ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))))
    have hratio : x i / x (i + 1) ≤ R := by
      have hR : 0 ≤ R := by positivity
      have hcompare : u / (a + i) ≤ R * (l / (a + (i + 1 : ℕ))) := by
        dsimp only [R]
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        have he : 2 * u / l * (l / (a + i + 1)) = 2 * u / (a + i + 1) := by
          field_simp [hl.ne']
        rw [he]
        apply (div_le_div_iff₀ (hd i) (by positivity)).2
        have h := mul_nonneg hu.le
          (show 0 ≤ a + (i : ℝ) - 1 from sub_nonneg.mpr (ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))))
        linarith only [h]
      exact (div_le_iff₀ (hx (i + 1))).2
        ((hhi i).trans (hcompare.trans (mul_le_mul_of_nonneg_left (hlo (i + 1)) hR)))
    exact flowInvStep (hx i) (hx (i + 1)) hxU (pow_nonneg hq i) (pow_le_one₀ hq hq₁.le)
      hE hβ (by positivity) hratio (hstep i)
  have hsum : ∑ i ∈ Finset.range m, x i ≤ 2 * u * Real.log (1 + g * m) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, u * (1 / (a + i)) := by
        exact Finset.sum_le_sum (fun i _ => by simpa only [mul_one_div] using hhi i)
      _ ≤ u * (2 * Real.log (1 + m / a)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (criticalFlow_harmonicBound ha m) hu.le
      _ = _ := by
        dsimp only [a]
        rw [div_inv_eq_mul, mul_comm (m : ℝ) g, ← mul_assoc, mul_comm u 2]
  have hqsum : ∑ i ∈ Finset.range m, q ^ i ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq₁]
    exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun i _ => pow_nonneg hq i)
  let f (i : ℕ) := 1 / x i - β * i
  have htelescope : |f m - f 0| ≤ K * (2 * u * Real.log (1 + g * m) + (1 - q)⁻¹) := by
    calc
      _ = |∑ i ∈ Finset.range m, (f (i + 1) - f i)| := by rw [Finset.sum_range_sub f]
      _ ≤ ∑ i ∈ Finset.range m, |f (i + 1) - f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range m, K * (x i + q ^ i) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [show f (i + 1) - f i = 1 / x (i + 1) - 1 / x i - β by
          dsimp only [f]; rw [Nat.cast_add, Nat.cast_one]; ring] using hstep' i
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add hsum hqsum) hK
  have hlog : 0 ≤ Real.log (1 + g * m) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hh : 0 ≤ (1 - q)⁻¹ := by positivity
  calc
    _ = |(f m - f 0) + (1 / x 0 - 1 / g)| := by
      congr 1
      simp only [f, Nat.cast_zero, mul_zero, sub_zero]
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add htelescope hinit')
    _ ≤ _ := by
      change K * (2 * u * Real.log (1 + g * m) + (1 - q)⁻¹) + E / l ≤
        (E / l + K * (2 * u + (1 - q)⁻¹)) * (1 + Real.log (1 + g * m))
      linarith only [mul_nonneg (div_nonneg hE hl.le) hlog,
        mul_nonneg hK (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hu.le)
          (show 0 ≤ (1 : ℝ) by norm_num)), mul_nonneg (mul_nonneg hK hh) hlog]

/-- The four real-analysis consequences of the limiting recursion in `p.flow`.
The constant depends only on the recursion coefficients and the two-sided bounds. -/
public theorem criticalFlow_recursionConsequences {l u q β k E : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hq : 0 ≤ q) (hq₁ : q < 1) (hβ : 0 < β) (hk : 0 < k) (hE : 0 ≤ E) :
    ∃ C > (0 : ℝ), ∀ {g : ℝ}, 0 < g → g ≤ 1 → ∀ {x v : ℕ → ℝ},
      v 0 = 1 → |x 0 - g| ≤ E * g ^ 2 →
      (∀ i : ℕ, l / (g⁻¹ + i) ≤ x i) → (∀ i : ℕ, x i ≤ u / (g⁻¹ + i)) →
      (∀ i, |v i - 1| ≤ 1 / 4) →
      (∀ i, |x (i + 1) - (x i - β * x i ^ 2)| ≤ E * (x i ^ 3 + q ^ i * x i ^ 2)) →
      (∀ i, |v (i + 1) - v i * (1 + β * x i ^ 2 / k)| ≤ E * (x i ^ 3 + q ^ i * x i ^ 2)) →
      (∀ m : ℕ, |1 / x m - (1 / g + β * m)| ≤ C * (1 + Real.log (1 + g * m))) ∧
        Summable (fun i => x i ^ 2) ∧
        (∀ m : ℕ, |(∑' i, x (m + i) ^ 2) - x m / β| ≤ C * x m ^ 2) ∧
        ∃ V : ℝ, Tendsto v atTop (𝓝 V) ∧
          (∀ m : ℕ, |(V - v m) / V - x m / k| ≤ C * x m ^ 2) ∧
          |V - (1 + g / k)| ≤ C * g ^ 2 := by
  let A := 2 * u ^ 2 / l
  let B := (2 * u ^ 3 + u ^ 2 * (1 - q)⁻¹) / l ^ 2
  let J := (5 / 4 : ℝ) * (β / k) + E * (u + 1)
  let L := E / l + (2 * u / l) * (E + β * (β + E * (u + 1))) * (2 * u + (1 - q)⁻¹)
  let P := (1 + (5 / 4 : ℝ) / k) * E * B + (β / k) * (J * A) *
    B
  let R := P / (3 / 4 : ℝ)
  let W := (5 / 4 : ℝ) * R * u ^ 2 + (5 / 4 : ℝ) * E / k + J * A * u / k
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hJ : 0 ≤ J := by positivity
  have hL : 0 ≤ L := by positivity
  have hP : 0 ≤ P := by positivity
  have hR : 0 ≤ R := by positivity
  have hW : 0 ≤ W := by positivity
  let C := 1 + L + E * B / β + R + W
  refine ⟨C, by positivity, ?_⟩
  have hLC : L ≤ C := by
    have hh : 0 ≤ (1 : ℝ) + E * B / β + R + W := by positivity
    dsimp only [C]
    linarith only [hh]
  have hBC : E * B / β ≤ C := by
    have hh : 0 ≤ (1 : ℝ) + L + R + W := by positivity
    dsimp only [C]
    linarith only [hh]
  have hRC : R ≤ C := by
    have hh : 0 ≤ (1 : ℝ) + L + E * B / β + W := by positivity
    dsimp only [C]
    linarith only [hh]
  have hWC : W ≤ C := by
    have hh : 0 ≤ (1 : ℝ) + L + E * B / β + R := by positivity
    dsimp only [C]
    linarith only [hh]
  intro g hg hg₁ x v hv₀ hx₀ hlo hhi hv hstep hνstep
  have ha : 1 ≤ g⁻¹ := (one_le_inv₀ hg).2 hg₁
  have hx (i : ℕ) : 0 < x i := (div_pos hl (by positivity)).trans_le (hlo i)
  have hxu (i : ℕ) : x i ≤ u :=
    (hhi i).trans (div_le_self hu.le (ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))))
  have hxg : x 0 ≤ u * g := by simpa only [Nat.cast_zero, add_zero, div_inv_eq_mul] using hhi 0
  have htail := flowTailBounds hl hu hq hq₁ ha hlo hhi
  have hs (m : ℕ) : Summable (fun i => x (m + i) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (fun n => (htail m n).1)
  have hxt : Tendsto x atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => g⁻¹ + (n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_left (inv_nonneg.mpr hg.le))
        tendsto_natCast_atTop_atTop
    have ht' := (tendsto_inv_atTop_zero.comp ht).const_mul u
    rw [mul_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun i => (hx i).le) (fun i => by simpa only [Function.comp_apply, div_eq_mul_inv] using hhi i)
  have hvhi (i : ℕ) : v i ≤ 5 / 4 := by linarith only [(abs_le.mp (hv i)).2]
  have hvlo (i : ℕ) : 3 / 4 ≤ v i := by linarith only [(abs_le.mp (hv i)).1]
  have hvpos (i : ℕ) : 0 ≤ v i := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hvlo i)
  let err (i : ℕ) := x i ^ 3 + q ^ i * x i ^ 2
  have hνabs (i : ℕ) : |v (i + 1) - v i| ≤ J * x i ^ 2 := by
    have hd : 0 ≤ v i * (β * x i ^ 2 / k) := mul_nonneg (hvpos i) (by positivity)
    calc
      _ = |(v (i + 1) - v i * (1 + β * x i ^ 2 / k)) + v i * (β * x i ^ 2 / k)| := by
        congr 1
        ring
      _ ≤ E * err i + v i * (β * x i ^ 2 / k) := by
        exact (abs_add_le _ _).trans (add_le_add (hνstep i) (abs_of_nonneg hd).le)
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (add_le_add (hxu i) (pow_le_one₀ hq hq₁.le : q ^ i ≤ 1)) (sq_nonneg (x i))) hE
        have h₂ := mul_le_mul_of_nonneg_right (hvhi i) (show 0 ≤ β * x i ^ 2 / k by positivity)
        dsimp only [J, err]
        simp only [div_eq_mul_inv] at h₂ ⊢
        linarith only [h₁, h₂]
  obtain ⟨V, hV⟩ := flowBoundedIncrements (fun n =>
    calc
      ∑ i ∈ Finset.range n, J * x i ^ 2 = J * ∑ i ∈ Finset.range n, x i ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ J * (A * x 0) := by
        apply mul_le_mul_of_nonneg_left _ hJ
        simpa only [Nat.zero_add] using (htail 0 n).1) hνabs
  have hVlo := ge_of_tendsto' hV hvlo
  have hVhi := le_of_tendsto' hV hvhi
  have hVpos : 0 < V := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hVlo
  have hVdiff (m : ℕ) : |V - v m| ≤ J * A * x m := by
    apply flowTelescopingBound (f := fun i => v (m + i))
      (e := fun i => J * x (m + i) ^ 2) (hV.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat m))
    · intro n
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (htail m n).1 hJ
    · intro i
      simpa only [Nat.add_assoc] using hνabs (m + i)
  have hexp (m : ℕ) : |(V - v m) / V - x m / k| ≤ R * x m ^ 2 := by
    let z (i : ℕ) := v i + (V / k) * x i
    have hz : Tendsto z atTop (𝓝 V) := by
      simpa only [z, mul_zero, add_zero] using hV.add (hxt.const_mul (V / k))
    have hcoef : 0 ≤ (1 + (5 / 4 : ℝ) / k) * E + (β / k) * (J * A) := by positivity
    have hincr (i : ℕ) : |z (i + 1) - z i| ≤
        ((1 + (5 / 4 : ℝ) / k) * E + (β / k) * (J * A)) * err i := by
      have hid : z (i + 1) - z i =
          (v (i + 1) - v i * (1 + β * x i ^ 2 / k)) +
            (V / k) * (x (i + 1) - (x i - β * x i ^ 2)) +
            (β / k * x i ^ 2) * (v i - V) := by
        dsimp only [z]
        ring
      rw [hid]
      have h₁ : |(V / k) * (x (i + 1) - (x i - β * x i ^ 2))| ≤
          ((5 / 4 : ℝ) / k) * (E * err i) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hVpos.le hk.le)]
        exact mul_le_mul (div_le_div_of_nonneg_right hVhi hk.le) (hstep i)
          (abs_nonneg _) (by positivity)
      have h₂ : |(β / k * x i ^ 2) * (v i - V)| ≤
          (β / k * x i ^ 2) * (J * A * x i) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ β / k * x i ^ 2 by positivity), abs_sub_comm (v i)]
        exact mul_le_mul_of_nonneg_left (hVdiff i) (by positivity)
      have h₃ : x i ^ 3 ≤ err i := by
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hq i) (sq_nonneg _))
      calc
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
        _ ≤ _ := add_le_add (add_le_add (hνstep i) h₁) h₂
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left h₃
            (show 0 ≤ β / k * (J * A) by positivity)
          simp only [div_eq_mul_inv] at hh ⊢
          linarith only [hh]
    have hb : |V - z m| ≤ P * x m ^ 2 := by
      apply flowTelescopingBound (f := fun i => z (m + i))
        (e := fun i => ((1 + (5 / 4 : ℝ) / k) * E + (β / k) * (J * A)) * err (m + i))
        (hz.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat m))
      · intro n
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (htail m n).2 hcoef).trans_eq ?_
        dsimp only [P]
        ring
      · intro i
        simpa only [Nat.add_assoc] using hincr (m + i)
    rw [show (V - v m) / V - x m / k = (V - z m) / V by
      dsimp only [z]; field_simp [hVpos.ne', hk.ne']; ring, abs_div, abs_of_pos hVpos]
    calc
      _ ≤ P * x m ^ 2 / V := div_le_div_of_nonneg_right hb hVpos.le
      _ ≤ P * x m ^ 2 / (3 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hVlo
      _ = R * x m ^ 2 := by dsimp only [R]; ring
  refine ⟨?_, ?_, ?_, V, hV, ?_, ?_⟩
  · intro m
    exact (flowInverseBound hl hu hq hq₁ hβ.le hE hg hg₁ hlo hhi hx₀ hstep m).trans
      (mul_le_mul_of_nonneg_right hLC (by
        have hh : 0 ≤ Real.log (1 + g * m) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
        positivity))
  · simpa only [Nat.zero_add] using hs 0
  · intro m
    let f (n : ℕ) := x (m + n) + β * ∑ i ∈ Finset.range n, x (m + i) ^ 2
    have hf : Tendsto f atTop (𝓝 (β * ∑' i, x (m + i) ^ 2)) := by
      have hh := (hxt.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat m)).add
        ((hs m).hasSum.tendsto_sum_nat.const_mul β)
      simpa only [zero_add, f, Function.comp_apply] using hh
    have hb : |β * (∑' i, x (m + i) ^ 2) - x m| ≤ E * B * x m ^ 2 := by
      have hh := flowTelescopingBound hf (B := E * B * x m ^ 2) (e := fun i => E * err (m + i))
        (fun n => by
          rw [← Finset.mul_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_left (htail m n).2 hE)
        (fun i => by
          have he : f (i + 1) - f i = x (m + i + 1) - (x (m + i) - β * x (m + i) ^ 2) := by
            dsimp only [f]
            rw [Finset.sum_range_succ, Nat.add_assoc]
            ring
          rw [he]
          exact hstep (m + i))
      simpa only [f, Nat.add_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] using hh
    have he : (∑' i, x (m + i) ^ 2) - x m / β =
        (β * (∑' i, x (m + i) ^ 2) - x m) / β := by
      field_simp [hβ.ne']
    rw [he, abs_div, abs_of_pos hβ]
    exact (div_le_div_of_nonneg_right hb hβ.le).trans (by
      rw [show E * B * x m ^ 2 / β = (E * B / β) * x m ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
  · intro m
    exact (hexp m).trans (mul_le_mul_of_nonneg_right hRC (sq_nonneg _))
  · have hd₀ : |V - 1| ≤ J * A * (u * g) := by
      rw [← hv₀]
      exact (hVdiff 0).trans (mul_le_mul_of_nonneg_left hxg (by positivity))
    have he := hexp 0
    rw [hv₀] at he
    have hh₁ : |V * ((V - 1) / V - x 0 / k)| ≤ (5 / 4 : ℝ) * (R * (u * g) ^ 2) := by
      rw [abs_mul, abs_of_pos hVpos]
      exact mul_le_mul hVhi (he.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hx 0).le hxg 2) hR)) (abs_nonneg _) (by norm_num)
    have hh₂ : |(V / k) * (x 0 - g)| ≤ ((5 / 4 : ℝ) / k) * (E * g ^ 2) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hVpos.le hk.le)]
      exact mul_le_mul (div_le_div_of_nonneg_right hVhi hk.le) hx₀ (abs_nonneg _) (by positivity)
    have hh₃ : |(g / k) * (V - 1)| ≤ (g / k) * (J * A * (u * g)) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hg.le hk.le)]
      exact mul_le_mul_of_nonneg_left hd₀ (by positivity)
    calc
      _ = |V * ((V - 1) / V - x 0 / k) + (V / k) * (x 0 - g) + (g / k) * (V - 1)| := by
        congr 1
        field_simp [hVpos.ne', hk.ne']
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ _ := add_le_add (add_le_add hh₁ hh₂) hh₃
      _ = W * g ^ 2 := by dsimp only [W]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hWC (sq_nonneg _)

end Phi44.Proofs
