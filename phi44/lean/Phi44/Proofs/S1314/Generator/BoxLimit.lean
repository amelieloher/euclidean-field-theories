module

public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.S1314.Generator.BoundaryL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pathwise approximation by zero-exterior boxes in the weighted uniqueness class. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.Generator

private theorem mem_centeredBox {r : ℕ} {x : Site} :
    x ∈ box r ↔ ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem box_siteNorm {r : ℕ} {x : Site} (hx : x ∈ box r) :
    siteNorm x ≤ 2 * r := by
  rw [siteNorm, Real.sqrt_le_left (by positivity)]
  calc
    _ ≤ ∑ _ : Fin 4, (r : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl, hu⟩ := mem_centeredBox.mp hx i
      have ha : |(x i : ℝ)| ≤ r := abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
      rw [← sq_abs (x i : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha _
    _ = _ := by simp; ring

private theorem neighbours_mem {r : ℕ} {x : Site} (hx : x ∈ box r) (j : Fin 4) :
    x + unitVec j ∈ box (r + 1) ∧ x - unitVec j ∈ box (r + 1) := by
  constructor <;> rw [mem_centeredBox] <;> intro i
  all_goals
    obtain ⟨hl, hu⟩ := mem_centeredBox.mp hx i
    have huvec : 0 ≤ unitVec j i ∧ unitVec j i ≤ 1 := by
      by_cases h : i = j <;> simp [unitVec, h]
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

private theorem boundary_distance {r n : ℕ} {x y : Site} (hx : x ∈ box r)
    (hy : ∃ j : Fin 4, y + unitVec j ∉ box (n + r) ∨ y - unitVec j ∉ box (n + r)) :
    n ≤ siteDistOne x y := by
  by_contra h
  have hlt : siteDistOne x y < n := Nat.lt_of_not_ge h
  have hi (i : Fin 4) : (x i - y i).natAbs < n :=
    (Finset.single_le_sum (f := fun j : Fin 4 => (x j - y j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt hlt
  have hy' (i : Fin 4) : -((n + r : ℕ) : ℤ) < y i ∧ y i < (n + r : ℕ) := by
    have := mem_centeredBox.mp hx i
    have := hi i
    omega
  obtain ⟨j, hj⟩ := hy
  have hu (i : Fin 4) : 0 ≤ unitVec j i ∧ unitVec j i ≤ 1 := by
    by_cases h : i = j <;> simp [unitVec, h]
  apply hj.elim
  all_goals
    intro hn
    apply hn
    rw [mem_centeredBox]
    intro i
    simp only [Pi.add_apply, Pi.sub_apply]
    have := hy' i
    have := hu i
    omega

private theorem path_growth_bound {X : ℝ → Field} {t : ℝ} (h : weightedPathSize X t < ⊤)
    {s : ℝ} (hs : s ∈ Icc 0 t) (z : Site) :
    |X s z| ≤ (1 + (weightedPathSize X t).toReal) * Real.exp (siteNorm z / 2) := by
  let W := weightedPathSize X t
  have hW : W < ⊤ := h
  have he : ENNReal.ofReal (Real.exp (-siteNorm z) * X s z ^ 2) ≤ W := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul' le_rfl (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) =>
      ENNReal.ofReal (X s z ^ 2)) s hs)).trans ?_
    exact ENNReal.le_tsum (f := fun z : Site => ENNReal.ofReal (Real.exp (-siteNorm z)) *
      ⨆ s ∈ Icc 0 t, ENNReal.ofReal (X s z ^ 2)) z
  have hr := ENNReal.toReal_mono hW.ne he
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  have hsq : (|X s z| / Real.exp (siteNorm z / 2)) ^ 2 ≤ W.toReal := by
    rw [div_pow, sq_abs, pow_two (Real.exp _), ← Real.exp_add, show siteNorm z / 2 + siteNorm z / 2 = siteNorm z by ring, div_eq_mul_inv,
      ← Real.exp_neg, mul_comm]
    exact hr
  have hw : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  have hd : 0 ≤ |X s z| / Real.exp (siteNorm z / 2) := by positivity
  apply (div_le_iff₀ (Real.exp_pos _)).mp
  nlinarith only [hsq, hd, hw, sq_nonneg (W.toReal)]

private theorem tail_bound {t : ℝ} (ht : 0 ≤ t) {n d : ℕ} (hnd : n ≤ d) :
    expTail t d ≤ Real.exp (32 * t) * (1 / 4 : ℝ) ^ n := by
  let a (k : ℕ) := (32 * t) ^ k / (k.factorial : ℝ)
  let b (k : ℕ) := (1 / 4 : ℝ) ^ n * a k
  have hb : Summable b := (Real.summable_pow_div_factorial (32 * t)).mul_left _
  have hle (k : ℕ) :
      (if d ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) ≤ b k := by
    split_ifs with hk
    · have hpow : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hnd.trans hk)
      have he : (8 * t) ^ k / (k.factorial : ℝ) = (1 / 4 : ℝ) ^ k * a k := by
        dsimp [a]
        rw [← mul_div_assoc, ← mul_pow]
        congr 2
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right hpow (by dsimp [a]; positivity)
    · dsimp [b, a]
      positivity
  have hsum : Summable (fun k : ℕ => if d ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) :=
    hb.of_nonneg_of_le (fun k => by split_ifs <;> positivity) hle
  unfold expTail
  refine (hsum.tsum_le_tsum hle hb).trans_eq ?_
  rw [show (∑' k, b k) = (1 / 4 : ℝ) ^ n * ∑' k, a k from tsum_mul_left]
  rw [mul_comm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem source_bound {m : ℝ} {X Y : ℝ → Field} {r n : ℕ}
    {t : ℝ} (hW : weightedPathSize X t < ⊤)
    (hY : ∀ s z, z ∉ box (n + r) → Y s z = 0)
    {y : Site} (hy : y ∈ box (n + r)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    comparisonSource (box (n + r)) m m X Y s y ≤
      8 * ((1 + (weightedPathSize X t).toReal) * Real.exp (n + r + 1)) := by
  let B := (1 + (weightedPathSize X t).toReal) * Real.exp (n + r + 1)
  have hB : 0 ≤ B := by positivity
  have hb (z : Site) (hz : z ∈ box (n + r + 1)) : |X s z| ≤ B := by
    refine (path_growth_bound hW hs z).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hn := box_siteNorm hz
    push_cast at hn
    linarith only [hn]
  have hterm (z : Site) (hz : z ∈ box (n + r + 1)) :
      (if z ∈ box (n + r) then 0 else |X s z| + |Y s z|) ≤ B := by
    split_ifs with h
    · exact hB
    · simpa only [hY s z h, abs_zero, add_zero] using hb z hz
  simp only [comparisonSource, sub_self, abs_zero, zero_mul, zero_add]
  calc
    _ ≤ ∑ _ : Fin 4, (B + B) := Finset.sum_le_sum fun j _ =>
      add_le_add (hterm _ (neighbours_mem hy j).1) (hterm _ (neighbours_mem hy j).2)
    _ = 8 * B := by simp; ring

private theorem source_continuous {m : ℝ} {X Y : ℝ → Field}
    (hX : ∀ x, Continuous (fun t => X t x)) (hY : ∀ x, Continuous (fun t => Y t x))
    (S : Finset Site) (y : Site) :
    Continuous (fun s => comparisonSource S m m X Y s y) := by
  unfold comparisonSource
  apply (continuous_const.mul (hY y).abs).add
  apply continuous_finsetSum _ fun i _ => Continuous.add ?_ ?_
  · split_ifs
    · exact continuous_const
    · exact (hX _).abs.add (hY _).abs
  · split_ifs
    · exact continuous_const
    · exact (hX _).abs.add (hY _).abs

/-- At each fixed time, the zero-exterior solutions with the same initial spins and
additive forcing converge at each site of a weighted infinite-volume solution. -/
public theorem box_paths_tendsto (hwalk : WalkBounds.Stmt) {g m : ℝ} (hg : 0 ≤ g)
    {X : ℝ → Field} (Y : ℕ → ℝ → Field) {r : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hW : weightedPathSize X t < ⊤) (hX : ∀ x, Continuous (fun t => X t x))
    (hY : ∀ n x, Continuous (fun t => Y n t x))
    (hout : ∀ n s z, z ∉ box (n + r) → Y n s z = 0)
    (hinit : ∀ n y, y ∈ box (n + r) → Y n 0 y = X 0 y)
    (hnoise : ∀ n y, y ∈ box (n + r) → ∀ s, 0 ≤ s →
      X s y - X 0 y - (∫ u in (0 : ℝ)..s, langevinDrift m g (X u) y) =
      Y n s y - Y n 0 y - ∫ u in (0 : ℝ)..s, langevinDrift m g (Y n u) y)
    {x : Site} (hx : x ∈ box r) :
    Tendsto (fun n => Y n t x) atTop (𝓝 (X t x)) := by
  let C := (1 + (weightedPathSize X t).toReal) * Real.exp (r + 1)
  let K := Real.exp (|m| * t) * Real.exp (32 * t) * t * 8 * C
  have hbound (n : ℕ) : |X t x - Y n t x| ≤
      K * ((2 * (n + r) + 1 : ℕ) : ℝ) ^ 4 * (Real.exp 1 / 4) ^ n := by
    let S := box (n + r)
    let B := (1 + (weightedPathSize X t).toReal) * Real.exp (n + r + 1)
    let q (y : Site) (s : ℝ) := comparisonSource S m m X (Y n) s y
    have hcompare := hwalk.1 m m g hg S X (Y n) hX (hY n) (hnoise n) t ht x (box_mem_add hx n)
    have hterm (y : Site) (hy : y ∈ S) :
        expTail t (siteDistOne x y) *
          (|X 0 y - Y n 0 y| + ∫ s in (0 : ℝ)..t, q y s) ≤
          (Real.exp (32 * t) * (1 / 4 : ℝ) ^ n) * (t * (8 * B)) := by
      rw [hinit n y hy, sub_self, abs_zero, zero_add]
      by_cases h : ∃ j : Fin 4, y + unitVec j ∉ S ∨ y - unitVec j ∉ S
      · have hq := source_continuous (m := m) hX (hY n) S y
        have hI : (∫ s in (0 : ℝ)..t, q y s) ≤ t * (8 * B) := by
          have hm := intervalIntegral.integral_mono_on ht (hq.intervalIntegrable (μ := volume) 0 t)
            (intervalIntegrable_const (c := 8 * B))
            (fun s hs => source_bound (m := m) hW (hout n) hy hs)
          simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hm
        have h0 : 0 ≤ expTail t (siteDistOne x y) := by
          unfold expTail
          exact tsum_nonneg fun k => by split_ifs <;> positivity
        exact (mul_le_mul_of_nonneg_left hI h0).trans
          (mul_le_mul_of_nonneg_right (tail_bound ht (boundary_distance hx h)) (by positivity))
      · push Not at h
        have hz : ∀ s, q y s = 0 := by
          intro s
          simp [q, comparisonSource, (h _).1, (h _).2]
        simp_rw [hz]
        simp only [intervalIntegral.integral_zero, mul_zero]
        positivity
    have hsum := Finset.sum_le_sum hterm
    change |X t x - Y n t x| ≤ Real.exp (|m| * t) * ∑ y ∈ S, expTail t (siteDistOne x y) *
      (|X 0 y - Y n 0 y| + ∫ s in (0 : ℝ)..t, q y s) at hcompare
    refine hcompare.trans ((mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)).trans_eq ?_)
    have hcard : S.card = (2 * (n + r) + 1) ^ 4 := by
      simp only [S, box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
    simp only [B, C, K, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + r + 1 = n * 1 + (r + 1) by ring, Real.exp_add, Real.exp_nat_mul]
    simp only [div_pow, one_pow]
    ring
  have hlimit : Tendsto (fun n : ℕ => K * ((2 * (n + r) + 1 : ℕ) : ℝ) ^ 4 *
      (Real.exp 1 / 4) ^ n) atTop (𝓝 0) := by
    have hratio : |Real.exp 1 / 4| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_lt_one (by norm_num)).mpr (Real.exp_one_lt_three.trans (by norm_num))
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hratio
    have hh := h.const_mul (K * (2 * (r : ℝ) + 3) ^ 4)
    rw [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => by dsimp [K, C]; positivity) ?_ hh
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hb : 2 * ((n : ℝ) + r) + 1 ≤ (2 * (r : ℝ) + 3) * n := by
      nlinarith only [hn', mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr hn')]
    calc
      _ ≤ K * (((2 * (r : ℝ) + 3) * n) ^ 4) * (Real.exp 1 / 4) ^ n := by
        push_cast
        gcongr
      _ = (K * (2 * (r : ℝ) + 3) ^ 4) * ((n : ℝ) ^ 4 * (Real.exp 1 / 4) ^ n) := by
        rw [mul_pow]
        ring
  have hd := squeeze_zero (fun n => abs_nonneg (X t x - Y n t x)) hbound hlimit
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, abs_sub_comm] using hd

end Phi44.Proofs.Generator
