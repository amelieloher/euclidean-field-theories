module

public import SigmaModel.Proofs.Range.LatticeKernel.Kernel
public import SigmaModel.Proofs.Range.LatticeKernel.LineBounds
public import SigmaModel.Proofs.Range.LatticeKernel.FourierMoments
public import SigmaModel.Proofs.Range.LatticeKernel.PoissonTail

/-!
# Thermodynamic limit of the spatial bond pairing, P2:L6434–6437

Finite and infinite walk coefficients agree before a walk can reach the cyclic
boundary. The common Poisson tail gives uniform convergence on time windows.
-/

public section

namespace SigmaModel.RelaxBondLatticeLimit

open MeasureTheory Set Real

noncomputable section

variable {R : ℕ} [NeZero R]

private def pointMass (x : Site R R) : ℝ := if x = 0 then 1 else 0

private def latticePoint (R : ℕ) (a b : ℤ) : Site R R := (a, b)

omit [NeZero R] in
private theorem cast_zero_iff {a : ℤ} (ha : a.natAbs < R) :
    (a : ZMod R) = 0 ↔ a = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun hd => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using ha),
    fun h => h ▸ dvd_zero _⟩

omit [NeZero R] in
private theorem walk_abs (j : ℕ) (x : Site R R) :
    |(relaxBondAverage^[j]) (pointMass (R := R)) x| ≤ 1 := by
  induction j generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply, pointMass]
    split <;> norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply', relaxBondAverage, Fin.sum_univ_two,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
    exact (abs_add_le _ _).trans (by
      linarith [abs_add_le ((relaxBondAverage^[j]) pointMass (x + step R R 0))
        ((relaxBondAverage^[j]) pointMass (x - step R R 0)),
        abs_add_le ((relaxBondAverage^[j]) pointMass (x + step R R 1))
        ((relaxBondAverage^[j]) pointMass (x - step R R 1)),
        ih (x + step R R 0), ih (x - step R R 0),
        ih (x + step R R 1), ih (x - step R R 1)])

omit [NeZero R] in
private theorem walk_match (j : ℕ) (a b : ℤ) (h : a.natAbs + b.natAbs + j < R) :
    (relaxBondAverage^[j]) (pointMass (R := R)) (latticePoint R a b) = moment j a b := by
  induction j generalizing a b with
  | zero =>
    rw [moment_zero]
    simp [pointMass, latticePoint, Prod.ext_iff, cast_zero_iff (by omega : a.natAbs < R),
      cast_zero_iff (by omega : b.natAbs < R)]
  | succ j ih =>
    rw [Function.iterate_succ_apply', relaxBondAverage, Fin.sum_univ_two, moment_succ]
    have ha₁ := Int.natAbs_add_le a 1
    have ha₂ := Int.natAbs_add_le a (-1)
    have hb₁ := Int.natAbs_add_le b 1
    have hb₂ := Int.natAbs_add_le b (-1)
    simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, ← sub_eq_add_neg] at ha₁ ha₂ hb₁ hb₂
    have h1 : latticePoint R a b + step R R 0 = latticePoint R (a + 1) b := by
      simp [latticePoint, step]
    have h2 : latticePoint R a b - step R R 0 = latticePoint R (a - 1) b := by
      simp [latticePoint, step]
    have h3 : latticePoint R a b + step R R 1 = latticePoint R a (b + 1) := by
      simp [latticePoint, step]
    have h4 : latticePoint R a b - step R R 1 = latticePoint R a (b - 1) := by
      simp [latticePoint, step]
    rw [h1, h2, h3, h4, ih _ _ (by omega), ih _ _ (by omega),
      ih _ _ (by omega), ih _ _ (by omega)]

private theorem moment_partial {T ε : ℝ} {N : ℕ}
    (hN : ∀ t ∈ Icc 0 T, ∀ a : ℕ → ℝ, (∀ j, |a j| ≤ 1) →
      |(∑' j : ℕ, (4 * t) ^ j / (j.factorial : ℝ) * a j) -
        ∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) * a j| ≤ ε)
    (t : ℝ) (ht : t ∈ Icc 0 T) (a b : ℤ) :
    |relaxBondLineHeat t a * relaxBondLineHeat t b -
      exp (-4 * t) * ∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) * moment j a b| ≤ ε := by
  let c (p : ℝ × ℝ) := cos ((a : ℝ) * p.1) * cos ((b : ℝ) * p.2)
  let f (p : ℝ × ℝ) := exp (-4 * t) * exp (4 * t * walkSymbol p) * c p
  let g (p : ℝ × ℝ) := exp (-4 * t) *
    ∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) * (walkSymbol p ^ j * c p)
  have hf : Continuous f := by unfold f c walkSymbol; fun_prop
  have hg : Continuous g := by unfold g c walkSymbol; fun_prop
  have he : angularMean f = relaxBondLineHeat t a * relaxBondLineHeat t b :=
    angularMean_heat t a b
  have he' : angularMean g = exp (-4 * t) *
      ∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) * moment j a b := by
    unfold g
    rw [angularMean_mul, angularMean_sum _ _ (fun j => by unfold c walkSymbol; fun_prop)]
    simp_rw [angularMean_mul, moment]
    rfl
  rw [← he, ← he', ← angularMean_sub hf hg]
  apply angularMean_abs_le
  intro p
  have h := hN t ht (fun j => walkSymbol p ^ j) (fun j => by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (walkSymbol_abs p) j).trans_eq (one_pow _))
  have hseries : (∑' j : ℕ, (4 * t) ^ j / (j.factorial : ℝ) * walkSymbol p ^ j) =
      exp (4 * t * walkSymbol p) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    congr 1
    funext j
    rw [mul_pow]
    ring
  rw [hseries] at h
  have hfac : |exp (-4 * t) * c p| ≤ 1 := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have hcos : |c p| ≤ 1 := by
      unfold c
      rw [abs_mul]
      exact (mul_le_mul (abs_cos_le_one _) (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq
        (one_mul _)
    have ht0 : 0 ≤ t := ht.1
    exact (mul_le_mul (exp_le_one_iff.mpr (by linarith)) hcos (abs_nonneg _) (by norm_num)).trans_eq
      (one_mul _)
  have hfg : f p - g p = exp (-4 * t) * c p *
      (exp (4 * t * walkSymbol p) -
        ∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) * walkSymbol p ^ j) := by
    unfold f g
    simp only [mul_sub, Finset.mul_sum]
    rw [show exp (-4 * t) * exp (4 * t * walkSymbol p) * c p =
      exp (-4 * t) * c p * exp (4 * t * walkSymbol p) by ring]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfg, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hfac).trans h

private theorem point_limit (T ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (R : ℕ) [NeZero R], ∀ a b : ℤ, a.natAbs + b.natAbs + N ≤ R →
      ∀ t ∈ Icc 0 T,
        |relaxBondHeat t (pointMass (R := R)) (latticePoint R a b) -
          relaxBondLineHeat t a * relaxBondLineHeat t b| ≤ ε := by
  obtain ⟨N, hN⟩ := poisson_tail (T := T) (show 0 < ε / 2 by positivity)
  refine ⟨N, ?_⟩
  intro R _ a b hR t ht
  let S := exp (-4 * t) * ∑ j ∈ Finset.range N,
    (4 * t) ^ j / (j.factorial : ℝ) * moment j a b
  have h₁ := moment_partial hN t ht a b
  have h₂ := hN t ht (fun j => (relaxBondAverage^[j]) pointMass (latticePoint R a b))
    (fun j => walk_abs j _)
  have hmatch : (∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) *
      (relaxBondAverage^[j]) pointMass (latticePoint R a b)) =
      ∑ j ∈ Finset.range N, (4 * t) ^ j / (j.factorial : ℝ) * moment j a b := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [walk_match j a b (by have := Finset.mem_range.mp hj; omega)]
  rw [hmatch] at h₂
  have h₃ : |relaxBondHeat t (pointMass (R := R)) (latticePoint R a b) - S| ≤ ε / 2 := by
    unfold relaxBondHeat S
    rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    have ht0 : 0 ≤ t := ht.1
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by linarith))).trans h₂
  have h₄ := abs_sub_le (relaxBondHeat t (pointMass (R := R)) (latticePoint R a b))
    S (relaxBondLineHeat t a * relaxBondLineHeat t b)
  rw [abs_sub_comm S] at h₄
  exact h₄.trans (by change _ + |relaxBondLineHeat t a * relaxBondLineHeat t b - S| ≤ ε
                     linarith only [h₃, h₁])

private theorem heat_bond_eq (hR : 3 ≤ R) (t : ℝ) (ht : 0 ≤ t) (x : Site R R) :
    relaxBondHeat t (relaxBondF R) x =
      relaxBondHeat t (pointMass (R := R)) x -
        relaxBondHeat t (pointMass (R := R)) (x - step R R 1) := by
  have h := (RelaxBondLatticeKernel.proof R hR t ht (relaxBondF R)).2.1.2.2 x
  change relaxBondHeat t (relaxBondF R) x =
    ∑ y, relaxBondHeat t pointMass y * relaxBondF R (x - y) at h
  rw [h]
  simp only [relaxBondF, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  have hz (y : Site R R) : x - y = 0 ↔ y = x := by
    rw [sub_eq_zero, eq_comm]
  have hs (y : Site R R) : x - y = step R R 1 ↔ y = x - step R R 1 := by
    rw [eq_comm (a := y), sub_eq_iff_eq_add, sub_eq_iff_eq_add,
      add_comm (step R R 1) y]
  simp_rw [hz, hs]
  simp [eq_comm]

private theorem pairing_eq (hR : 3 ≤ R) (t : ℝ) (ht : 0 ≤ t) :
    relaxBondK R t =
      2 * relaxBondHeat t (pointMass (R := R)) (latticePoint R 1 0) -
        relaxBondHeat t (pointMass (R := R)) (latticePoint R 1 (-1)) -
        relaxBondHeat t (pointMass (R := R)) (latticePoint R 1 1) := by
  unfold relaxBondK relaxBondG relaxBondF
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have hz (x : Site R R) : x - step R R 0 = 0 ↔ x = step R R 0 := sub_eq_zero
  have hs (x : Site R R) : x - step R R 0 = step R R 1 ↔
      x = step R R 1 + step R R 0 := sub_eq_iff_eq_add
  simp_rw [hz, hs]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change relaxBondHeat t (relaxBondF R) (step R R 0) -
    relaxBondHeat t (relaxBondF R) (step R R 1 + step R R 0) = _
  rw [heat_bond_eq hR t ht, heat_bond_eq hR t ht, add_comm (step R R 1),
    add_sub_cancel_right]
  have h1 : step R R 0 = latticePoint R 1 0 := by simp [step, latticePoint]
  have h2 : step R R 0 - step R R 1 = latticePoint R 1 (-1) := by
    simp [step, latticePoint]
  have h3 : step R R 0 + step R R 1 = latticePoint R 1 1 := by
    simp [step, latticePoint]
  rw [h2, h3, h1]
  ring

private theorem line_neg (t : ℝ) : relaxBondLineHeat t (-1) = relaxBondLineHeat t 1 := by
  simp [relaxBondLineHeat, cos_neg]

private theorem pairing_limit (T ε : ℝ) (_hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ (R : ℕ) [NeZero R], R₀ ≤ R →
      ∀ t ∈ Icc 0 T, |relaxBondK R t - relaxBondKLimit t| ≤ ε := by
  obtain ⟨N, hN⟩ := point_limit T (ε / 4) (by positivity)
  refine ⟨N + 3, by omega, ?_⟩
  intro R _ hR t ht
  have h₀ := hN R 1 0 (by simp; omega) t ht
  have h₁ := hN R 1 (-1) (by simp; omega) t ht
  have h₂ := hN R 1 1 (by simp; omega) t ht
  rw [line_neg] at h₁
  rw [pairing_eq (by omega : 3 ≤ R) t ht.1, relaxBondKLimit]
  let p := relaxBondHeat t (pointMass (R := R)) (latticePoint R 1 0) -
      relaxBondLineHeat t 1 * relaxBondLineHeat t 0
  let q := relaxBondHeat t (pointMass (R := R)) (latticePoint R 1 (-1)) -
      relaxBondLineHeat t 1 * relaxBondLineHeat t 1
  let r := relaxBondHeat t (pointMass (R := R)) (latticePoint R 1 1) -
      relaxBondLineHeat t 1 * relaxBondLineHeat t 1
  have h : |p + p - q - r| ≤ ε := by
    apply (abs_sub_le (p + p - q) 0 r).trans
    simp only [sub_zero, zero_sub, abs_neg]
    have hp := abs_sub_le (p + p) 0 q
    simp only [sub_zero, zero_sub, abs_neg] at hp
    have hp' := abs_add_le p p
    have hr : |p + p - q| ≤ |p| + |p| + |q| := hp.trans (by linarith)
    change |p| ≤ ε / 4 at h₀
    change |q| ≤ ε / 4 at h₁
    change |r| ≤ ε / 4 at h₂
    linarith only [hr, h₀, h₁, h₂]
  convert h using 2
  unfold p q r
  ring

end

end SigmaModel.RelaxBondLatticeLimit

namespace SigmaModel

open RelaxBondLatticeLimit in
theorem RelaxBondLatticeLimit.proof : RelaxBondLatticeLimit.Stmt := by
  obtain ⟨C, hC, hb⟩ := limit_bound
  exact ⟨C, hC, hb, limit_continuous.continuousOn, limit_integrable, pairing_limit⟩

end SigmaModel
