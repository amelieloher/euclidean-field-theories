module

public import SigmaModel.Proofs.Obs.EdgeLift.AtZero
public import SigmaModel.Statements.Obs.Edges
public import SigmaModel.Proofs.Bg.Kernels.Strip.KernelSymbol
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier symbols of the input form and the Laplacian (EdgeLift, L790–L794, L869)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg
open scoped Matrix

noncomputable def latticeSize (x : Lattice) : ℝ := ∑ i, |(x i : ℝ)|

theorem euclNorm_le_size (x : Lattice) : euclNorm x ≤ latticeSize x := by
  rw [euclNorm, Real.sqrt_le_iff]
  simp only [latticeSize, Fin.sum_univ_two]
  constructor
  · positivity
  · nlinarith [sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ),
      mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 1 : ℝ))]

theorem size_le_two_euclNorm (x : Lattice) : latticeSize x ≤ 2 * euclNorm x := by
  have h (i : Fin 2) : |(x i : ℝ)| ≤ euclNorm x := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    change |(x i : ℝ)| ^ 2 ≤ (√((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)) ^ 2
    rw [Real.sq_sqrt (by positivity), sq_abs]
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ)]
  rw [latticeSize, Fin.sum_univ_two, two_mul]
  exact add_le_add (h 0) (h 1)

theorem weighted_summable {a B : ℝ} (ha : 0 ≤ a) {κ : Lattice → ℝ}
    (hκ : FormDistLe κ 0 a B) : Summable fun x => |κ x| := by
  apply summable_of_sum_le (fun _ => abs_nonneg _)
  intro S
  refine (Finset.sum_le_sum fun x (_ : x ∈ S) => ?_).trans (hκ S)
  simp only [Pi.zero_apply, sub_zero]
  exact le_mul_of_one_le_left (abs_nonneg (κ x))
    (Real.one_le_exp (mul_nonneg ha (show 0 ≤ euclNorm x from Real.sqrt_nonneg _)))

noncomputable def waveSymbol (κ : Lattice → ℝ) (p : Momentum) : ℂ :=
  ∑' x, (κ x : ℂ) * latticeWave p x

theorem waveSymbol_weighted {a B : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (hκ : FormDistLe κ 0 a B) :
    StripSymbol (a / 2) B (waveSymbol κ) ∧
      (∀ p ∈ momentumStrip (a / 2), Summable fun x => ‖(κ x : ℂ) * latticeWave p x‖) ∧
      planeCoeff (fun p => waveSymbol κ (realMomentum p)) = fun x => (κ x : ℂ) := by
  have hs (S : Finset Lattice) :
      ∑ x ∈ S, Real.exp (a / 2 * latticeSize x) * ‖(κ x : ℂ)‖ ≤ B := by
    refine (Finset.sum_le_sum fun x (_ : x ∈ S) => ?_).trans (hκ S)
    simp only [Complex.norm_real, Real.norm_eq_abs, Pi.zero_apply, sub_zero]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (size_le_two_euclNorm x) ha.le]
  have hn (x : Lattice) : 0 ≤ Real.exp (a / 2 * latticeSize x) * ‖(κ x : ℂ)‖ := by positivity
  exact KernelSymbol.proof (a / 2) B (half_pos ha) (fun x => (κ x : ℂ))
    (summable_of_sum_le hn hs) (Real.tsum_le_of_sum_le hn hs)

theorem wave_add (p : Momentum) (x y : Lattice) :
    latticeWave p (x + y) = latticeWave p x * latticeWave p y := by
  simp only [latticeWave, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

theorem wave_neg (p : Momentum) (x : Lattice) : latticeWave (-p) x = latticeWave p (-x) := by
  simp only [latticeWave, Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg]

@[simp] theorem wave_at_zero (p : Momentum) : latticeWave p 0 = 1 := by
  simp [latticeWave]

@[simp] theorem wave_zero_momentum (x : Lattice) : latticeWave 0 x = 1 := by
  simp [latticeWave]

theorem wave_step (p : Momentum) (i : Fin 2) :
    latticeWave p (unitStep i) = Complex.exp (Complex.I * p i) := by
  rw [latticeWave, Finset.sum_eq_single i]
  · simp [unitStep]
  · intro j _ hji
    simp [unitStep, Pi.single_eq_of_ne hji]
  · simp

private theorem wave_real_formula (p : Fin 2 → ℝ) (x : Lattice) :
    latticeWave (realMomentum p) x =
      Complex.exp (((∑ i, p i * (x i : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold latticeWave realMomentum
  push_cast
  rw [mul_comm]

theorem wave_real_norm (p : Fin 2 → ℝ) (x : Lattice) :
    ‖latticeWave (realMomentum p) x‖ = 1 := by
  rw [wave_real_formula, mul_comm, Complex.norm_exp_I_mul_ofReal]

theorem wave_real_star (p : Fin 2 → ℝ) (x : Lattice) :
    star (latticeWave (realMomentum p) x) = latticeWave (realMomentum p) (-x) := by
  rw [Complex.star_def, wave_real_formula, ← Complex.exp_conj, wave_real_formula]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply, Int.cast_neg,
    mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg, neg_mul]

theorem waveSymbol_real {κ : Lattice → ℝ} (heven : ∀ x, κ (-x) = κ x)
    (hs : Summable fun x => |κ x|) (p : Fin 2 → ℝ) :
    waveSymbol κ (realMomentum p) = (formSymbol κ p : ℂ) := by
  let f (x : Lattice) := (κ x : ℂ) * latticeWave (realMomentum p) x
  have hf : Summable f := by
    apply Summable.of_norm
    simpa [f, norm_mul, wave_real_norm, Real.norm_eq_abs] using hs
  have hr : (∑' x, f x).re = formSymbol κ p := by
    change Complex.reCLM (∑' x, f x) = _
    rw [Complex.reCLM.map_tsum hf]
    simp only [formSymbol, f, Complex.reCLM_apply, Complex.re_ofReal_mul,
      wave_real_formula, Complex.exp_ofReal_mul_I_re]
  have hc : star (∑' x, f x) = ∑' x, f x := by
    change Complex.conjCLE.toContinuousLinearMap (∑' x, f x) = _
    rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hf]
    have he (x : Lattice) : star (f x) = f (-x) := by
      simp [f, heven, wave_real_star]
    change (∑' x, star (f x)) = _
    simp_rw [he]
    exact (Equiv.neg Lattice).tsum_eq f
  exact ((Complex.conj_eq_iff_re).mp hc).symm.trans (congrArg Complex.ofReal hr)

theorem turn_twice (x : Lattice) : quarterTurn (quarterTurn x) = -x := by
  ext i
  fin_cases i <;> simp [quarterTurn]

theorem form_even {F : FormClass} {κ : Lattice → ℝ} (h : IsForm F κ) (x : Lattice) :
    κ (-x) = κ x := by rw [← turn_twice, h.turn, h.turn]

theorem stepNorm_eq_one (x : Lattice) :
    stepNorm x = 1 ↔ x = unitStep 0 ∨ x = -unitStep 0 ∨
      x = unitStep 1 ∨ x = -unitStep 1 := by
  constructor
  · intro h
    change (x 0).natAbs + (x 1).natAbs = 1 at h
    have hpair : ((x 0).natAbs = 1 ∧ (x 1).natAbs = 0) ∨
        ((x 0).natAbs = 0 ∧ (x 1).natAbs = 1) := by omega
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hz := Int.natAbs_eq_zero.mp h1
      rcases (show x 0 = 1 ∨ x 0 = -1 by simpa [h0] using Int.natAbs_eq (x 0)) with he | he
      · exact Or.inl (by ext i; fin_cases i <;> simp [he, hz, unitStep])
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [he, hz, unitStep]))
    · have hz := Int.natAbs_eq_zero.mp h0
      rcases (show x 1 = 1 ∨ x 1 = -1 by simpa [h1] using Int.natAbs_eq (x 1)) with he | he
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [he, hz, unitStep])))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [he, hz, unitStep])))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

open Classical in
theorem laplace_stencil (z : Lattice) :
    laplaceForm z = (if z = 0 then 4 else 0) -
      (if z = unitStep 0 then 1 else 0) - (if z = -unitStep 0 then 1 else 0) -
      (if z = unitStep 1 then 1 else 0) - (if z = -unitStep 1 then 1 else 0) := by
  have ne01 : (0 : Lattice) ≠ (unitStep 0 : Lattice) := by decide
  have ne02 : (0 : Lattice) ≠ (-unitStep 0 : Lattice) := by decide
  have ne03 : (0 : Lattice) ≠ (unitStep 1 : Lattice) := by decide
  have ne04 : (0 : Lattice) ≠ (-unitStep 1 : Lattice) := by decide
  have ne12 : (unitStep 0 : Lattice) ≠ (-unitStep 0 : Lattice) := by decide
  have ne13 : (unitStep 0 : Lattice) ≠ (unitStep 1 : Lattice) := by decide
  have ne14 : (unitStep 0 : Lattice) ≠ (-unitStep 1 : Lattice) := by decide
  have ne23 : (-unitStep 0 : Lattice) ≠ (unitStep 1 : Lattice) := by decide
  have ne24 : (-unitStep 0 : Lattice) ≠ (-unitStep 1 : Lattice) := by decide
  have ne34 : (unitStep 1 : Lattice) ≠ (-unitStep 1 : Lattice) := by decide
  by_cases h0 : z = (0 : Lattice)
  · subst z
    norm_num [laplaceForm, ne01, ne02, ne03,
      ne04, show stepNorm (0 : Lattice) = 0 by decide]
  · by_cases h1 : z = (unitStep 0 : Lattice)
    · subst z
      norm_num [laplaceForm, Ne.symm ne01, ne12, ne13,
        ne14, show stepNorm (unitStep 0 : Lattice) = 1 by decide]
    · by_cases h2 : z = (-unitStep 0 : Lattice)
      · subst z
        norm_num [laplaceForm, Ne.symm ne02, Ne.symm ne12, ne23,
          ne24, show stepNorm (-unitStep 0 : Lattice) = 1 by decide]
      · by_cases h3 : z = (unitStep 1 : Lattice)
        · subst z
          norm_num [laplaceForm, Ne.symm ne03, Ne.symm ne13, Ne.symm ne23,
            ne34, show stepNorm (unitStep 1 : Lattice) = 1 by decide]
        · by_cases h4 : z = (-unitStep 1 : Lattice)
          · subst z
            norm_num [laplaceForm, Ne.symm ne04, Ne.symm ne14, Ne.symm ne24,
              Ne.symm ne34, show stepNorm (-unitStep 1 : Lattice) = 1 by decide]
          · simp [laplaceForm, h0, stepNorm_eq_one, h1, h2, h3, h4]

private def stencil : Finset Lattice := {0, unitStep 0, -unitStep 0, unitStep 1, -unitStep 1}

theorem laplace_decay (a : ℝ) :
    ∃ M : ℝ, 0 < M ∧ FormDistLe laplaceForm 0 a M := by
  classical
  let f (x : Lattice) := Real.exp (a * euclNorm x) * |laplaceForm x|
  refine ⟨1 + ∑ x ∈ stencil, f x, by positivity, fun S => ?_⟩
  simp only [Pi.zero_apply, sub_zero]
  change ∑ x ∈ S, f x ≤ _
  have hsum : ∑ x ∈ S ∩ stencil, f x = ∑ x ∈ S, f x := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hs
    have hn : x ∉ stencil := fun h => hs (Finset.mem_inter.mpr ⟨hx, h⟩)
    simp only [stencil, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [f, laplace_stencil, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]
  rw [← hsum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => by positivity)).trans (le_add_of_nonneg_left zero_le_one)

open Classical in
private theorem laplace_wave_term (p : Momentum) (x : Lattice) :
    (laplaceForm x : ℂ) * latticeWave p x =
      (if x = 0 then 4 else 0) -
      (if x = unitStep 0 then latticeWave p (unitStep 0) else 0) -
      (if x = -unitStep 0 then latticeWave p (-unitStep 0) else 0) -
      (if x = unitStep 1 then latticeWave p (unitStep 1) else 0) -
      (if x = -unitStep 1 then latticeWave p (-unitStep 1) else 0) := by
  rw [laplace_stencil]
  push_cast
  simp only [sub_mul]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_ofNat, Complex.ofReal_zero,
    Complex.ofReal_one, ite_mul, zero_mul]
  have hc (y : Lattice) : (if x = y then 1 * latticeWave p x else 0) =
      if x = y then latticeWave p y else 0 := by
    split_ifs with h
    · simp [h]
    · rfl
  have h0 : (if x = 0 then 4 * latticeWave p x else 0) = if x = 0 then 4 else 0 := by
    split_ifs with h
    · simp [h]
    · rfl
  simp only [hc, h0]

open Classical in
private theorem laplace_tsum (p : Momentum) :
    waveSymbol laplaceForm p = 4 - latticeWave p (unitStep 0) -
      latticeWave p (-unitStep 0) - latticeWave p (unitStep 1) - latticeWave p (-unitStep 1) := by
  let δ (x : Lattice) (v : ℂ) (y : Lattice) := if y = x then v else 0
  have hδ (x : Lattice) (v : ℂ) : HasSum (δ x v) v := hasSum_ite_eq x v
  have h0 := (hδ 0 4).sub (hδ (unitStep 0) (latticeWave p (unitStep 0)))
  have h1 := h0.sub (hδ (-unitStep 0) (latticeWave p (-unitStep 0)))
  have h2 := h1.sub (hδ (unitStep 1) (latticeWave p (unitStep 1)))
  have ht := h2.sub (hδ (-unitStep 1) (latticeWave p (-unitStep 1)))
  have hs := ht.tsum_eq
  exact (tsum_congr (laplace_wave_term p)).trans hs

theorem laplace_wave (p : Momentum) :
    waveSymbol laplaceForm p = 4 - Complex.exp (Complex.I * p 0) -
      Complex.exp (Complex.I * (-p 0)) - Complex.exp (Complex.I * p 1) -
      Complex.exp (Complex.I * (-p 1)) := by
  simp only [laplace_tsum, ← wave_neg p, wave_step, Pi.neg_apply]

end SigmaModel.ObsEdgeLift
