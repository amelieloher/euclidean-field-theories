module

public import SigmaModel.Proofs.Obs.Energy.BlockCoercivity
public import SigmaModel.Proofs.Obs.Energy.PrecisionGram
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
public import SigmaModel.Proofs.Drift.Schur.FourierCoercivity
public import SigmaModel.Proofs.Drift.Schur.LaplaceEnergy
public import SigmaModel.Defs.Step.FormalStep
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
import Mathlib.Tactic.Ring

/-! Finite restriction coercivity for Covariance (L863–L867, L6665–L6670). -/

public section

open scoped Matrix

namespace SigmaModel.ObsCovariance

open ObsEnergy ObsFold FreeStep DriftSchur

private theorem plane_coarse (g : StepGrid) : Periods.plane.IsCoarse g Periods.plane := by
  intro x
  change x = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ x = g.mat *ᵥ Y
  constructor
  · intro h
    exact ⟨0, rfl, by simp [h]⟩
  · rintro ⟨Y, rfl, h⟩
    simpa using h

private theorem plane_avg (g : StepGrid) :
    foldKernel Periods.plane.lift Periods.plane.proj g.avg = g.avg :=
  foldKernel_id (fun _ => rfl) (fun _ => rfl) _

private theorem weighted_input {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Summable (fun x => Real.exp (F.rate / 2 * latticeSize x) * |κ x|) := by
  refine summable_of_sum_le (fun x => by positivity) (c := F.upper) ?_
  intro S
  refine (Finset.sum_le_sum fun x (_ : x ∈ S) => ?_).trans (hκ.decay S)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm x) F.rate_pos.le]

theorem precision_symmetric {F : FormClass} {κ : Lattice → ℝ}
    (g : StepGrid) (hκ : IsForm F κ) (x y : Lattice) :
    g.precision κ x y = g.precision κ y x := by
  unfold StepGrid.precision convKer
  rw [show x - y = -(y - x) by abel, even_of_turn hκ.turn]
  congr 1
  by_cases h : g.index x = g.index y
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

private theorem laplace_compare_real {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (S : Finset Lattice) (f : Lattice → ℝ) :
    let u x := if x ∈ S then f x else 0
    F.lower * (∑' e : EdgeOf Lattice, edgeDiff Periods.plane u e ^ 2) ≤
      ∑ x ∈ S, ∑ y ∈ S, f x * convKer κ x y * f y := by
  classical
  intro u
  have h := convolution_compare (half_pos F.rate_pos) (weighted_input hκ)
    (laplace_scaled_summable F.lower (fun z => Real.exp (F.rate / 2 * latticeSize z)))
    (even_of_turn hκ.turn) (laplace_scaled_even F.lower)
    (fun p hp => (laplace_scaled_symbol F.lower p).trans_le (hκ.elliptic p hp).1)
    S (fun x => (f x : ℂ))
  rw [laplace_scaledEnergy] at h
  simp only [Complex.re_sum, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h
  have hterm (x : Lattice) (i : Fin 2) :
      ‖(if hx : x + unitStep i ∈ S then (f (x + unitStep i) : ℂ) else 0) -
        (if hx : x ∈ S then (f x : ℂ) else 0)‖ ^ 2 =
      edgeDiff Periods.plane u (x,i) ^ 2 := by
    simp only [edgeDiff, Periods.step, Periods.plane, AddMonoidHom.id_apply, u]
    split_ifs <;> simp [← Complex.ofReal_sub, Complex.norm_real, sq_abs]
  simp only [hterm] at h
  have hs (i : Fin 2) : Summable (fun x => edgeDiff Periods.plane u (x,i) ^ 2) := by
    let T := S ∪ S.map (Equiv.subRight (unitStep i)).toEmbedding
    apply summable_of_ne_finset_zero (s := T)
    intro x hx
    have hx₀ : x ∉ S := fun hh => hx (Finset.mem_union_left _ hh)
    have hxi : x + unitStep i ∉ S := fun hh =>
      hx (Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨x + unitStep i, hh, add_sub_cancel_right _ _⟩))
    simp [edgeDiff, Periods.step, Periods.plane, u, hx₀, hxi]
  have hprod : Summable (fun e : EdgeOf Lattice => edgeDiff Periods.plane u e ^ 2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => Summable.of_finite, by
        simpa [tsum_fintype] using summable_sum (fun i (_ : i ∈ Finset.univ) => hs i)⟩
  rw [hprod.tsum_prod]
  simp only [tsum_fintype]
  refine h.trans_eq ?_
  rw [← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_coe_sort S (fun y => f x * convKer κ x y * f y)

/-- Coercivity of the precision, for real test functions on finite subsets. -/
theorem precision_coercive_real {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ)
    {N : ℝ} (hN : 1 ≤ N) (hcard : (Fintype.card g.block : ℝ) ≤ N)
    (S : Finset Lattice) (f : Lattice → ℝ) :
    min F.lower 1 / (2 * N ^ 2) * ∑ x ∈ S, f x ^ 2 ≤
      ∑ x ∈ S, ∑ y ∈ S, f x * g.precision κ x y * f y := by
  classical
  let u x := if x ∈ S then f x else 0
  have hzero (x : Lattice) (hx : x ∉ S) : u x = 0 := ite_eq_right hx
  have hu : Summable fun x => u x ^ 2 :=
    summable_of_ne_finset_zero (s := S) fun x hx => by simp [hzero x hx]
  have hsum : (∑' x, u x ^ 2) = ∑ x ∈ S, f x ^ 2 := by
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [hzero x hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [u, hx]
  let D := gradKer unitStep
  have hd := (gram_quadratic D
    (fun x y => (ObsTorus.grad_abs.transpose.mul ObsTorus.grad_abs).1 x y |>.of_norm) S f).1
  have hgrad (e : EdgeOf Lattice) : (∑ x ∈ S, D e x * f x) = edgeDiff Periods.plane u e := by
    simp [D, edgeDiff, gradKer, sub_mul, ite_mul, Finset.sum_sub_distrib, u, Periods.step,
      Periods.plane]
  simp only [hgrad] at hd
  obtain ⟨hq, hgQ⟩ := gram_quadratic g.avg
    (fun x y => ((avg_abs hg).transpose.mul (avg_abs hg)).1 x y |>.of_norm) S f
  let q Y := ∑ x ∈ S, g.avg Y x * f x
  have hqa (Y : Lattice) : q Y =
      ∑ k : g.block, g.weight k * u (blockSiteEquiv hg.lawful (plane_coarse g) (Y,k)) := by
    have hs : Summable fun x =>
        foldKernel Periods.plane.lift Periods.plane.proj g.avg Y x * u x :=
      summable_of_ne_finset_zero (s := S) fun x hx => by simp [hzero x hx]
    rw [← avg_apply hg.lawful (plane_coarse g) Y u hs, plane_avg,
      tsum_eq_sum (s := S) (fun x hx => by simp [hzero x hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [u, hx]
  have hp := grid_coercivity hg (plane_coarse g) hN hcard u hu hd q hq hqa
  rw [hsum] at hp
  have hmin : 0 ≤ min F.lower 1 := le_min F.lower_pos.le zero_le_one
  have hden : 0 < 2 * N ^ 2 := by positivity
  have hlap := laplace_compare_real hκ S f
  change F.lower * _ ≤ _ at hlap
  rw [precision_eq hg.lawful]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [hgQ]
  calc
    _ ≤ min F.lower 1 * ((∑' e, edgeDiff Periods.plane u e ^ 2) + ∑' Y, q Y ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      convert mul_le_mul_of_nonneg_left hp hmin using 1
      ring
    _ ≤ F.lower * (∑' e, edgeDiff Periods.plane u e ^ 2) + ∑' Y, q Y ^ 2 := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (tsum_nonneg fun _ => sq_nonneg _))
        (by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right (min_le_right F.lower 1)
              (tsum_nonneg fun Y => sq_nonneg (q Y))))
    _ ≤ _ := add_le_add hlap le_rfl

/-- The same coercivity bound on complex test vectors. -/
theorem precision_coercive {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ)
    {N : ℝ} (hN : 1 ≤ N) (hcard : (Fintype.card g.block : ℝ) ≤ N)
    (S : Finset Lattice) :
    Bg.IsKernelCoercive (Matrix.of fun x y : S => (g.precision κ x y : ℂ))
      (min F.lower 1 / (2 * N ^ 2)) := by
  classical
  intro v
  let u (x : Lattice) := if h : x ∈ S then v ⟨x,h⟩ else 0
  have hr := precision_coercive_real hg hκ hN hcard S (fun x => (u x).re)
  have hi := precision_coercive_real hg hκ hN hcard S (fun x => (u x).im)
  have hreal (f : Lattice → ℝ) :
      (∑ x ∈ S, ∑ y ∈ S, f x * g.precision κ x y * f y) =
      ∑ x : S, ∑ y : S, f x * g.precision κ x y * f y := by
    rw [Finset.sum_coe_sort S (fun x => ∑ y : S, f x * g.precision κ x y * f y)]
    apply Finset.sum_congr rfl
    intro x _
    exact (Finset.sum_coe_sort S _).symm
  rw [hreal, ← Finset.sum_coe_sort] at hr hi
  simp only [u, Subtype.property, dite_true] at hr hi
  change _ ≤ (∑ x : S, star (v x) *
      ((Matrix.of fun x y : S => (g.precision κ x y : ℂ)) *ᵥ v) x).re
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Complex.re_sum,
    Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hn (x : S) : ‖v x‖ ^ 2 = (v x).re ^ 2 + (v x).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [hn, Finset.sum_add_distrib, mul_add]
  have he (x y : S) :
      (v x).re * (g.precision κ x y * (v y).re) -
        -(v x).im * (g.precision κ x y * (v y).im) =
      (v x).re * g.precision κ x y * (v y).re +
        (v x).im * g.precision κ x y * (v y).im := by ring
  simp only [he, Finset.sum_add_distrib]
  simp only [Finset.mul_sum] at hr hi
  exact add_le_add hr hi

end SigmaModel.ObsCovariance

