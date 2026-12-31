module

public import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The normalized second moment in `DriftFiniteSide`

The scalar free form contributes one in the affine test at L2308 and L2664.
The normalization follows from the fourth-order symbol expansion at zero.
-/

public section

namespace SigmaModel.DriftFiniteSide

open FreeStep Filter
open scoped Topology

private theorem form_sum_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    ∑' x, κ x = 0 := by
  have ⟨hl, hu⟩ := hκ.elliptic 0 (by simp [Real.pi_pos.le])
  have hz : latticeSymbol 0 = 0 := by simp [latticeSymbol]
  rw [hz, mul_zero] at hl hu
  simpa [formSymbol] using le_antisymm hu hl

theorem form_affine_one {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    driftAffine κ = 1 := by
  let r := F.rate / 4
  have hr : 0 < r := div_pos F.rate_pos (by norm_num)
  have habs := summable_abs_of_decay F.rate_pos.le hκ.decay
  have h₂' := (form_moments hκ 2).1
  have h₂ : Summable (fun x => |κ x| * latticeSize x ^ 2) := by
    refine h₂'.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    have hx : 0 ≤ latticeSize x := Finset.sum_nonneg fun i _ => abs_nonneg _
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (mul_nonneg hr.le hx))) (abs_nonneg _)
  let W := ∑' x, |κ x| * (latticeSize x ^ 4 * Real.exp (r * latticeSize x))
  let C := W + 24 / r ^ 4 * F.upper
  let p (t : ℝ) : Fin 2 → ℂ := ![(t : ℂ), 0]
  have hp (t : ℝ) : ‖p t‖ = |t| := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro i
      fin_cases i <;> simp [p, Real.norm_eq_abs]
    · simpa [p, Real.norm_eq_abs] using norm_le_pi_norm (p t) 0
  have he (t : ℝ) : momentumSquare (p t) = ↑t ^ 2 := by simp [p, momentumSquare, Fin.sum_univ_two]
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ r) : |driftAffine κ - 1| ≤ C * t ^ 2 := by
    have hnorm : ‖p t‖ ≤ r := by rwa [hp, abs_of_pos ht]
    have h₄' := DriftSchur.fourthOrderExpansion hκ.turn habs (form_sum_zero hκ) h₂
      (form_moments hκ 4).1 hnorm
    have hw := waveSymbol_quartic hκ hnorm
    have hstrip : p t ∈ Bg.momentumStrip (F.rate / 2) := by
      intro i
      fin_cases i <;> simp [p, half_pos F.rate_pos]
    have heq : waveSymbol κ (p t) = driftStripSymbol κ (p t) :=
      waveSymbol_eq_cos (even_of_turn hκ.turn) _ ((waveSymbol_of_sums F.rate_pos
        hκ.decay).2.1 _ hstrip)
    rw [← heq] at h₄'
    have hdiff := norm_sub_le ((driftAffine κ : ℂ) * momentumSquare (p t) - waveSymbol κ (p t))
      (momentumSquare (p t) - waveSymbol κ (p t))
    have hs : ‖((driftAffine κ : ℂ) - 1) * momentumSquare (p t)‖ ≤ C * ‖p t‖ ^ 4 := by
      rw [show ((driftAffine κ : ℂ) - 1) * momentumSquare (p t) =
        ((driftAffine κ : ℂ) * momentumSquare (p t) - waveSymbol κ (p t)) -
          (momentumSquare (p t) - waveSymbol κ (p t)) by ring]
      rw [norm_sub_rev (_ * _) (waveSymbol κ (p t)), norm_sub_rev (momentumSquare (p t))] at hdiff
      exact hdiff.trans ((add_le_add h₄' hw).trans_eq (by dsimp [C, W, r]; ring))
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      he, norm_pow, Complex.norm_real, Real.norm_eq_abs, hp, abs_of_pos ht] at hs
    apply le_of_mul_le_mul_right ?_ (pow_pos ht 2)
    simpa only [mul_assoc, ← pow_add, show 2 + 2 = 4 from rfl] using hs
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, |driftAffine κ - 1| ≤ C * t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht htr
    exact h t ht htr.le
  have hc : Continuous fun t : ℝ => C * t ^ 2 := by fun_prop
  have ht : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds ht hbound) (abs_nonneg _)))

private theorem form_coordinate_summable {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (i : Fin 2) : Summable (fun x => (x i : ℝ) ^ 2 * κ x) := by
  refine (form_moments hκ 2).1.of_norm_bounded fun x => ?_
  have hx : 0 ≤ latticeSize x := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hxi : |(x i : ℝ)| ≤ latticeSize x := Finset.single_le_sum
    (fun j _ => abs_nonneg (x j : ℝ)) (Finset.mem_univ i)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hxi 2
  rw [sq_abs] at hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm ((x i : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left (hs.trans ?_) (abs_nonneg _)
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by
    exact mul_nonneg (div_nonneg F.rate_pos.le (by norm_num)) hx))

theorem form_trace_moment {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    ∑' x, euclNorm x ^ 2 * κ x = -4 := by
  let e : Lattice ≃ Lattice :=
    { toFun := quarterTurn
      invFun := fun x => ![x 1, -x 0]
      left_inv := by intro x; funext i; fin_cases i <;> simp [quarterTurn]
      right_inv := by intro x; funext i; fin_cases i <;> simp [quarterTurn] }
  have he : (∑' x : Lattice, (x 1 : ℝ) ^ 2 * κ x) = ∑' x, (x 0 : ℝ) ^ 2 * κ x := by
    have h := e.tsum_eq (fun x => (x 0 : ℝ) ^ 2 * κ x)
    refine (tsum_congr fun x => ?_).trans h
    rw [show e x = quarterTurn x from rfl, hκ.turn]
    change (x 1 : ℝ) ^ 2 * κ x = ((-(x 1) : ℤ) : ℝ) ^ 2 * κ x
    rw [Int.cast_neg, even_two.neg_pow]
  have ha := form_affine_one hκ
  change -(∑' x : Lattice, (x 0 : ℝ) ^ 2 * κ x) / 2 = 1 at ha
  have hsq (x : Lattice) : euclNorm x ^ 2 * κ x =
      (x 0 : ℝ) ^ 2 * κ x + (x 1 : ℝ) ^ 2 * κ x := by
    rw [euclNorm, Real.sq_sqrt (by positivity), add_mul]
  rw [tsum_congr hsq, (form_coordinate_summable hκ 0).tsum_add (form_coordinate_summable hκ 1), he]
  linarith only [ha]

end SigmaModel.DriftFiniteSide