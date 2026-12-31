module

public import SigmaModel.Proofs.Bg.Lattice.Green.Fourier
public import SigmaModel.Proofs.Bg.Kernels.LogSum.LatticeLogSum
public import Mathlib.Analysis.PSeries

/-!
# Diagonal and square average of the torus Green function

Proves `TorusGreenDiagonal` using the logarithmic sum and the fourth-power
bound of L2580–L2584, and the bounded-aspect estimate of L3164–L3166.
-/

public section

open scoped BigOperators
open Finset

namespace SigmaModel.Bg

open TorusGreenLemmas

private theorem sin_symbol_error (p : ℝ) :
    |p ^ 2 - 4 * Real.sin (p / 2) ^ 2| ≤ p ^ 4 / 12 := by
  have hsum : |p / 2 + Real.sin (p / 2)| ≤ 2 * |p / 2| := by
    calc
      _ ≤ |p / 2| + |Real.sin (p / 2)| := abs_add_le _ _
      _ ≤ _ := by linarith [Real.abs_sin_le_abs (x := p / 2)]
  rw [show p ^ 2 - 4 * Real.sin (p / 2) ^ 2 =
      4 * ((p / 2 - Real.sin (p / 2)) * (p / 2 + Real.sin (p / 2))) by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ 4 * (|p / 2| ^ 3 / 6 * (2 * |p / 2|)) := by
      gcongr
      exact Real.abs_sub_sin_le _
    _ = (4 / 3) * |p / 2| ^ 4 := by ring
    _ = _ := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      ring

private noncomputable def momentumSq {t w : ℕ} (k : Site t w) : ℝ :=
  ∑ i, torusMomentum k i ^ 2

private theorem momentumSq_pos {t w : ℕ} [NeZero t] [NeZero w] (k : Site t w) (hk : k ≠ 0) :
    0 < momentumSq k := by
  obtain ⟨i, hi⟩ := momentum_ne_zero k hk
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

private theorem omega_inv_bound {t w : ℕ} [NeZero t] [NeZero w] (k : Site t w) (hk : k ≠ 0) :
    (latticeOmega (torusMomentum k))⁻¹ ≤ Real.pi ^ 2 / 4 * (momentumSq k)⁻¹ := by
  have hp := momentumSq_pos k hk
  have h := inv_anti₀ (mul_pos (by positivity : 0 < 4 / Real.pi ^ 2) hp) (omega_lower k)
  simpa only [momentumSq, mul_inv, inv_div] using h

private theorem omega_inv_error {t w : ℕ} [NeZero t] [NeZero w] (k : Site t w) (hk : k ≠ 0) :
    |(latticeOmega (torusMomentum k))⁻¹ - (momentumSq k)⁻¹| ≤ Real.pi ^ 2 / 48 := by
  let p := torusMomentum k
  let a := momentumSq k
  let b := latticeOmega p
  have ha : 0 < a := momentumSq_pos k hk
  have hb : 0 < b := omega_pos k hk
  have herr : |a - b| ≤ a ^ 2 / 12 := by
    change |(∑ i, p i ^ 2) - ∑ i, 4 * Real.sin (p i / 2) ^ 2| ≤ _
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i, |p i ^ 2 - 4 * Real.sin (p i / 2) ^ 2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i ^ 4 / 12 := sum_le_sum fun i _ => sin_symbol_error (p i)
      _ ≤ _ := by
        simp only [a, momentumSq, Fin.sum_univ_two]
        nlinarith [mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))]
  change |b⁻¹ - a⁻¹| ≤ _
  rw [show b⁻¹ - a⁻¹ = (a - b) / (a * b) by field_simp,
    abs_div, abs_of_pos (mul_pos ha hb)]
  calc
    _ ≤ (a ^ 2 / 12) / (a * b) := div_le_div_of_nonneg_right herr (by positivity)
    _ = (a / 12) * b⁻¹ := by field_simp
    _ ≤ (a / 12) * (Real.pi ^ 2 / 4 * a⁻¹) :=
      mul_le_mul_of_nonneg_left (omega_inv_bound k hk) (by positivity)
    _ = _ := by field_simp; ring

private theorem green_zero_eq {t w : ℕ} [NeZero t] [NeZero w] :
    torusGreen (0 : Site t w) = ((t : ℝ) * w)⁻¹ *
      ∑ k ∈ univ.erase (0 : Site t w), (latticeOmega (torusMomentum k))⁻¹ := by
  simp only [torusGreen, wave_zero, Complex.one_re, one_div]

private theorem green_diagonal_error {t w : ℕ} [NeZero t] [NeZero w] :
    |torusGreen (0 : Site t w) -
      (∑ k ∈ univ.erase (0 : Site t w), (momentumSq k)⁻¹) / ((t : ℝ) * w)| ≤
      Real.pi ^ 2 / 48 := by
  let v := (t : ℝ) * w
  have hv : 0 < v := by
    exact mul_pos (by exact_mod_cast NeZero.pos t) (by exact_mod_cast NeZero.pos w)
  rw [green_zero_eq, div_eq_inv_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hv),
    ← sum_sub_distrib]
  calc
    _ ≤ v⁻¹ * ∑ k ∈ univ.erase (0 : Site t w),
        |(latticeOmega (torusMomentum k))⁻¹ - (momentumSq k)⁻¹| := by
      gcongr
      exact abs_sum_le_sum_abs _ _
    _ ≤ v⁻¹ * ∑ _ ∈ univ.erase (0 : Site t w), (Real.pi ^ 2 / 48) := by
      gcongr with k hk
      exact omega_inv_error k (mem_erase.mp hk).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      have hcard : ((univ.erase (0 : Site t w)).card : ℝ) ≤ v := by
        dsimp [v]
        rw [← site_card (t := t) (w := w), ← card_univ]
        exact_mod_cast card_le_card (erase_subset _ _)
      calc
        _ ≤ (v⁻¹ * v) * (Real.pi ^ 2 / 48) := by gcongr
        _ = _ := by rw [inv_mul_cancel₀ hv.ne', one_mul]

private theorem green_fourth_bound {t w : ℕ} [NeZero t] [NeZero w] :
    ((t : ℝ) * w)⁻¹ * (∑ x : Site t w, torusGreen x ^ 2) ≤
      (((t : ℝ) * w)⁻¹) ^ 2 *
        ∑ k ∈ univ.erase (0 : Site t w), ((latticeOmega (torusMomentum k))⁻¹) ^ 2 := by
  let v := (t : ℝ) * w
  let c (k : Site t w) : ℂ := if k = 0 then 0 else ((latticeOmega (torusMomentum k))⁻¹ : ℝ)
  let W (x : Site t w) : ℂ := ∑ k, c k * rectWave k x
  have hv : 0 < v := by
    exact mul_pos (by exact_mod_cast NeZero.pos t) (by exact_mod_cast NeZero.pos w)
  have hg (x : Site t w) : torusGreen x = v⁻¹ * (W x).re := by
    change torusGreen x = v⁻¹ * (∑ k, c k * rectWave k x).re
    rw [torusGreen, Complex.re_sum, ← sum_erase_add _ _ (mem_univ (0 : Site t w))]
    congr 1
    rw [show (c 0 * rectWave 0 x).re = 0 by simp [c], add_zero]
    exact sum_congr rfl fun k hk => by
      rw [div_eq_mul_inv, mul_comm]
      simp only [c, ite_eq_right (mem_erase.mp hk).1, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
  have hW : (∑ x, ‖W x‖ ^ 2) =
      v * ∑ k ∈ univ.erase (0 : Site t w), ((latticeOmega (torusMomentum k))⁻¹) ^ 2 := by
    have ho (k l : Site t w) : (∑ x, rectWave k x * star (rectWave l x)) =
        if k = l then (v : ℂ) else 0 := by
      simpa [v, mul_comm, eq_comm (a := l)] using (TorusFourier.proof t w).2.1 l k
    rw [TorusFourier.sum_norm_sq_of_orthogonal rectWave v ho c]
    congr 1
    rw [← sum_erase_add _ _ (mem_univ (0 : Site t w))]
    rw [show ‖c 0‖ ^ 2 = 0 by simp [c], add_zero]
    exact sum_congr rfl fun k hk => by simp [c, (mem_erase.mp hk).1]
  change v⁻¹ * _ ≤ v⁻¹ ^ 2 * _
  simp_rw [hg, mul_pow, ← mul_sum]
  calc
    _ ≤ v⁻¹ * (v⁻¹ ^ 2 * ∑ x, ‖W x‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro x _
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg (W x))]
      exact Complex.abs_re_le_norm (W x)
    _ = _ := by rw [hW]; field_simp

private noncomputable def intWeight (x : ℤ) : ℝ := (1 + (x : ℝ) ^ 2)⁻¹

private theorem summable_intWeight : Summable intWeight := by
  classical
  have hs := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  have hf : Summable (fun x : ℤ => if x = 0 then (1 : ℝ) else 0) := by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro x hx
    by_contra hn
    exact hx (by simp [show x ≠ 0 from hn])
  have ht : Summable (fun x : ℤ => 1 / (x : ℝ) ^ 2 + if x = 0 then 1 else 0) :=
    hs.add hf
  apply ht.of_nonneg_of_le (fun _ => by unfold intWeight; positivity)
  intro x
  by_cases hx : x = 0
  · simp [hx, intWeight]
  · simp only [hx, ite_false, add_zero, intWeight, one_div]
    exact inv_anti₀ (sq_pos_of_ne_zero (by exact_mod_cast hx)) (by linarith)

private noncomputable def pairWeight (z : ℤ × ℤ) : ℝ := intWeight z.1 * intWeight z.2

private theorem pairWeight_nonneg (z : ℤ × ℤ) : 0 ≤ pairWeight z := by
  unfold pairWeight intWeight
  positivity

private theorem summable_pairWeight : Summable pairWeight :=
  summable_intWeight.mul_of_nonneg summable_intWeight
    (fun _ => by unfold intWeight; positivity) (fun _ => by unfold intWeight; positivity)

private theorem fourth_pow_comparison (z : ℤ × ℤ) (hz : z ≠ (0, 0)) :
    (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)⁻¹) ^ 2 ≤ 3 * pairWeight z := by
  let a := (z.1 : ℝ) ^ 2
  let b := (z.2 : ℝ) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hz' : 1 ≤ a + b := by
    have hi (x : ℤ) (hx : x ≠ 0) : 1 ≤ (x : ℝ) ^ 2 := by
      have h : (1 : ℤ) ≤ x ^ 2 := by
        by_cases hh : 0 ≤ x
        · have : 1 ≤ x := by omega
          nlinarith
        · have : x ≤ -1 := by omega
          nlinarith
      exact_mod_cast h
    by_cases h : z.1 = 0
    · have h' : z.2 ≠ 0 := fun h' => hz (Prod.ext h h')
      linarith [hi z.2 h']
    · linarith [hi z.1 h]
  change ((a + b)⁻¹) ^ 2 ≤ 3 * ((1 + a)⁻¹ * (1 + b)⁻¹)
  rw [← mul_inv, inv_pow, ← one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg ha hb, sq_nonneg a, sq_nonneg b,
    mul_nonneg (sub_nonneg.mpr hz') (by linarith : 0 ≤ a + b)]

private theorem uniform_green_square (s : ℕ) [NeZero s] :
    ((s : ℝ) ^ 2)⁻¹ * (∑ x : Site s s, torusGreen x ^ 2) ≤
      (3 / 256) * ∑' z, pairWeight z := by
  let coord (k : Site s s) : ℤ × ℤ := (k.1.valMinAbs, k.2.valMinAbs)
  have hi : Function.Injective coord := fun x y h =>
    Prod.ext (ZMod.injective_valMinAbs (congrArg Prod.fst h))
      (ZMod.injective_valMinAbs (congrArg Prod.snd h))
  let v := (s : ℝ) ^ 2
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hv : 0 < v := sq_pos_of_pos hs
  have hterm (k : Site s s) (hk : k ≠ 0) :
      v⁻¹ ^ 2 * (latticeOmega (torusMomentum k))⁻¹ ^ 2 ≤ (3 / 256) * pairWeight (coord k) := by
    let a := ((coord k).1 : ℝ) ^ 2 + ((coord k).2 : ℝ) ^ 2
    have hz : coord k ≠ (0, 0) := fun h => hk (hi (by simpa [coord] using h))
    have he : (4 / Real.pi ^ 2) * (∑ i, torusMomentum k i ^ 2) = (16 / v) * a := by
      rw [Fin.sum_univ_two]
      change (4 / Real.pi ^ 2) * ((2 * Real.pi * (k.1.valMinAbs : ℝ) / s) ^ 2 +
        (2 * Real.pi * (k.2.valMinAbs : ℝ) / s) ^ 2) = _
      dsimp [v, a, coord]
      field_simp [hs.ne', Real.pi_pos.ne']
      ring
    have hlow := omega_lower k
    rw [he] at hlow
    have hn : 0 < (16 / v) * a := by
      rw [← he]
      exact mul_pos (by positivity) (momentumSq_pos k hk)
    have hinv := inv_anti₀ hn hlow
    calc
      _ ≤ v⁻¹ ^ 2 * (((16 / v) * a)⁻¹) ^ 2 := by
        gcongr
        exact inv_nonneg.mpr (omega_pos k hk).le
      _ = (1 / 256) * (a⁻¹) ^ 2 := by
        rw [mul_inv, inv_div]
        field_simp [hv.ne']
        ring
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left (fourth_pow_comparison (coord k) hz)
          (by norm_num : (0 : ℝ) ≤ 1 / 256)]
  calc
    _ ≤ v⁻¹ ^ 2 * ∑ k ∈ univ.erase (0 : Site s s),
        (latticeOmega (torusMomentum k))⁻¹ ^ 2 := by
      simpa only [v, pow_two] using green_fourth_bound (t := s) (w := s)
    _ ≤ (3 / 256) * ∑ k ∈ univ.erase (0 : Site s s), pairWeight (coord k) := by
      simp only [mul_sum]
      exact sum_le_sum fun k hk => hterm k (mem_erase.mp hk).1
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← sum_image hi.injOn]
      exact summable_pairWeight.sum_le_tsum _ (fun z _ => pairWeight_nonneg z)

theorem TorusGreenDiagonal.proof : TorusGreenDiagonal.Stmt := by
  obtain ⟨C, hC, hlog⟩ := LatticeLogSum.proof
  let U := (3 / 256) * ∑' z, pairWeight z
  have hU : 0 ≤ U := mul_nonneg (by norm_num) (tsum_nonneg pairWeight_nonneg)
  refine ⟨C + Real.pi ^ 2 / 48 + U, by positivity, ?_, ?_⟩
  · intro s _ _
    refine ⟨?_, (uniform_green_square s).trans (show U ≤ C + Real.pi ^ 2 / 48 + U by
      linarith [show 0 ≤ Real.pi ^ 2 / 48 by positivity])⟩
    have h := green_diagonal_error (t := s) (w := s)
    rw [← pow_two] at h
    have hh := abs_sub_le (torusGreen (0 : Site s s))
      ((∑ k ∈ univ.erase (0 : Site s s), (momentumSq k)⁻¹) / (s : ℝ) ^ 2)
      (Real.log s / (2 * Real.pi))
    have hlog' : |(∑ k ∈ univ.erase (0 : Site s s), (momentumSq k)⁻¹) / (s : ℝ) ^ 2 -
        Real.log s / (2 * Real.pi)| ≤ C := hlog s
    exact hh.trans (by linarith [h, hlog'])
  · intro R hR
    obtain ⟨K, hK, hk⟩ := RectangularLatticeLogSum.proof R hR
    refine ⟨(Real.pi ^ 2 / 4) * K, by positivity, fun t w _ _ _ _ ht hw => ?_⟩
    rw [green_zero_eq]
    calc
      _ ≤ ((t : ℝ) * w)⁻¹ * ∑ k ∈ univ.erase (0 : Site t w),
          (Real.pi ^ 2 / 4) * (momentumSq k)⁻¹ := by
        gcongr with k hk
        exact omega_inv_bound k (mem_erase.mp hk).1
      _ = (Real.pi ^ 2 / 4) *
          ((∑ k ∈ univ.erase (0 : Site t w), (momentumSq k)⁻¹) / ((t : ℝ) * w)) := by
        rw [← mul_sum]
        ring
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact hk t w ht hw

end SigmaModel.Bg
