module

public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S7.Ref.GammaCost
import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.S7.Ref.PrecisionKernel
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Algebra.Order.Star.Real

/-!
# Exponential decay of the conditional covariance

Paper lines 681–702. The block Poincaré inequality supplies the gap at
scale `b`, and the Sobolev inequality bounds the weighted inverse column.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem ref_laplacian_form_nonneg {N : ℕ} [NeZero N] (f : TorusField N) :
    0 ≤ f ⬝ᵥ (-laplacian N *ᵥ f) := by
  classical
  have hdir (a : TorusSite N) : 0 ≤ ∑ x, f x * (2 * f x - f (x + a) - f (x - a)) := by
    have hu : (∑ x, f (x + a) ^ 2) = ∑ x, f x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => f x ^ 2)
    have hd : (∑ x, f (x - a) ^ 2) = ∑ x, f x ^ 2 := by
      simpa only [sub_eq_add_neg, Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-a)) (fun x => f x ^ 2)
    have hterm (x : TorusSite N) :
        2 * f x ^ 2 - ((f x ^ 2 + f (x + a) ^ 2) / 2 + (f x ^ 2 + f (x - a) ^ 2) / 2) ≤ f x * (2 * f x - f (x + a) - f (x - a)) := by
      nlinarith only [sq_nonneg (f x - f (x + a)), sq_nonneg (f x - f (x - a))]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hu, hd] at hh
    linarith only [hh]
  simp only [Matrix.neg_mulVec, dotProduct, Pi.neg_apply, mul_neg, laplacian_mulVec_apply,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun k _ => (hdir (unitSite k)).trans_eq (by
    exact Finset.sum_congr rfl fun x _ => by ring)

private theorem ref_massive_form {N : ℕ} [NeZero N] (t : ℝ) (f : TorusField N) :
    f ⬝ᵥ ((-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f) =
      f ⬝ᵥ (-laplacian N *ᵥ f) + t * ∑ x, f x ^ 2 := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  congr 1
  simp only [dotProduct, pow_two]

private theorem ref_gram_form {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : Matrix κ ι ℝ) (f : ι → ℝ) :
    f ⬝ᵥ ((Tᵀ * T) *ᵥ f) = ∑ y, (T *ᵥ f) y ^ 2 := by
  rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

private theorem torusDist1_self {N : ℕ} (x : TorusSite N) : torusDist1 x x = 0 := by
  simp [torusDist1, cdist, ZMod.val_zero]

private theorem inverse_column_of_weighted_form {N : ℕ} [NeZero N] (b : ℕ)
    (Θ : Matrix (TorusSite N) (TorusSite N) ℝ) (hΘ : IsUnit Θ.det)
    (y : TorusSite N) (r A C : ℝ) (hr : 0 ≤ r) (hA : 0 < A) (hC : 0 < C)
    (hform : ∀ f : TorusField N, A * (f ⬝ᵥ ((-laplacian N + ((b : ℝ) ^ 2)⁻¹ •
          (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f)) ≤
        (fun x => Real.exp ((r / b) * (torusDist1 x y : ℝ)) * f x) ⬝ᵥ
          (Θ *ᵥ fun x => Real.exp (-((r / b) * (torusDist1 x y : ℝ))) * f x))
    (hSob : ∀ f : TorusField N, Real.sqrt (∑ x, f x ^ 4) ≤
      C * (f ⬝ᵥ ((-laplacian N + ((b : ℝ) ^ 2)⁻¹ •
        (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f))) :
    ∀ x : TorusSite N, |Θ⁻¹ x y| ≤ (C / A) * Real.exp (-r * torusDist x y / b) := by
  classical
  let ψ (x : TorusSite N) := (r / b) * (torusDist1 x y : ℝ)
  let f (x : TorusSite N) := Real.exp (ψ x) * Θ⁻¹ x y
  let L := -laplacian N + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)
  have he : (fun x => Real.exp (-ψ x) * f x) = Θ⁻¹ *ᵥ Pi.single y 1 := by
    rw [Matrix.mulVec_single_one]
    funext x
    dsimp only [f]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, Matrix.col_apply]
  have hψ0 : ψ y = 0 := by simp only [ψ, torusDist1_self, Nat.cast_zero, mul_zero]
  have hbound : A * (f ⬝ᵥ (L *ᵥ f)) ≤ f y := by
    have hh := hform f
    change A * (f ⬝ᵥ (L *ᵥ f)) ≤ (fun x => Real.exp (ψ x) * f x) ⬝ᵥ
      (Θ *ᵥ fun x => Real.exp (-ψ x) * f x) at hh
    rwa [he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΘ, Matrix.one_mulVec,
      dotProduct_single_one, hψ0, Real.exp_zero, one_mul] at hh
  have hsq (x : TorusSite N) : (A / C) * f x ^ 2 ≤ f y := by
    have hx : f x ^ 2 ≤ Real.sqrt (∑ v, f v ^ 4) := by
      calc
        _ = Real.sqrt (f x ^ 4) := by rw [show f x ^ 4 = (f x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
        _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun v => f v ^ 4)
          (fun v _ => (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; exact sq_nonneg _))
          (Finset.mem_univ x))
    have hh := mul_le_mul_of_nonneg_left (hx.trans (hSob f)) (div_nonneg hA.le hC.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hC.ne'] at hh
    exact hh.trans hbound
  have hfy : f y ≤ C / A := by
    by_cases h : 0 < f y
    · apply (le_div_iff₀ hA).mpr
      have hh : ((A / C) * f y) * f y ≤ (1 : ℝ) * f y := by
        rw [mul_assoc, ← pow_two, one_mul]
        exact hsq y
      have hh' := (mul_le_mul_iff_left₀ h).mp hh
      rw [div_mul_eq_mul_div] at hh'
      simpa only [mul_comm A] using (div_le_one hC).mp hh'
    · exact (le_of_not_gt h).trans (div_nonneg hC.le hA.le)
  intro x
  have ha : 0 < A / C := div_pos hA hC
  have hx : f x ^ 2 ≤ (C / A) ^ 2 := by
    have hh := (hsq x).trans hfy
    apply (mul_le_mul_iff_right₀ ha).mp
    have heq : (A / C) * (C / A) ^ 2 = C / A := by field_simp [hA.ne', hC.ne']
    rwa [heq]
  have hfx : |f x| ≤ C / A := le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg hC.le hA.le)
    (by simpa only [sq_abs] using hx)
  change |Real.exp (ψ x) * Θ⁻¹ x y| ≤ C / A at hfx
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm, ← le_div_iff₀ (Real.exp_pos _),
    div_eq_mul_inv, ← Real.exp_neg] at hfx
  refine hfx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hC.le hA.le))
  dsimp only [ψ]
  rw [← neg_mul, ← neg_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (torusDist_le_dist1 x y) (neg_nonpos.mpr hr)) (Nat.cast_nonneg b)

/-- Proposition 7.1, equation `e.refgamma`: the conditional covariance
decays exponentially at scale `b`, with absolute constants. -/
public theorem refGamma_decay (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hi : GaussianReference.inequalities.Stmt)
    (hf : TorusFourier.Stmt) (hpoisson : TorusPoissonSummation.Stmt) (hcontour : ContourShift.periodic.Stmt) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ m : ℕ,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : TorusSite (b * N),
        |refGamma b m N ν t x y| ≤ C * Real.exp (-c * torusDist x y / b) := by
  obtain ⟨a, ha₀, M, hM, hdecay⟩ := refPrecision_decay hp ha hf hpoisson hcontour
  obtain ⟨D, hD, hrow⟩ := refGamma_row_cost hp ha₀ hM
  obtain ⟨C, hC, hSob⟩ := hi.2
  let d : ℝ := 1 / 72
  let r := min (min 1 (a / 4)) (d / (2 * (D + 1)))
  have hd : 0 < d := by norm_num [d]
  have hr : 0 < r := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hra : r ≤ a / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hcost : D * r ^ 2 ≤ d / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp
      (min_le_right (min 1 (a / 4)) (d / (2 * (D + 1))))
    have hs : r ^ 2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left hr1 hr.le]
    exact (mul_le_mul_of_nonneg_left hs hD.le).trans (by nlinarith only [hh, hr.le])
  refine ⟨r, hr, C / (d / 2), by positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν hν t ht x y
  let P := (refCov b m (b * N) ν t)⁻¹
  let T := blockAvg b N
  let Θ := P + Tᵀ * T
  let L := -laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hpos := ((referenceMatricesPosDef (b * N)).2 b m ν t hνpos ht.1).2.inv
  have hGram : (Tᵀ * T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self T
  have hΘ : Θ.PosDef := hpos.add_posSemidef hGram
  have hdet := (Matrix.isUnit_iff_isUnit_det Θ).mp hΘ.isUnit
  have hform := (refPrecision_form_bounds hp ha hf hb hodd (hN.mul_left b) m hν ht).1
  have hbase (f : TorusField (b * N)) : d * (f ⬝ᵥ (L *ᵥ f)) ≤ f ⬝ᵥ (Θ *ᵥ f) := by
    have hh := hform f
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ref_massive_form] at hh
    have hLap := ref_laplacian_form_nonneg f
    have hT : 0 ≤ ∑ j, (T *ᵥ f) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP := hi.1 b hb hodd N f
    have htE := mul_nonneg ht.1.le (Finset.sum_nonneg (s := Finset.univ) fun z _ => sq_nonneg (f z))
    change _ ≤ f ⬝ᵥ ((P + Tᵀ * T) *ᵥ f)
    rw [show f ⬝ᵥ (L *ᵥ f) = _ from ref_massive_form _ f,
      Matrix.add_mulVec, dotProduct_add, ref_gram_form]
    change _ ≤ f ⬝ᵥ (P *ᵥ f) + _
    change _ ≤ f ⬝ᵥ (P *ᵥ f) at hh
    change _ ≤ _ + 2 * ∑ y, (T *ᵥ f) y ^ 2 at hP
    dsimp only [d]
    linarith only [hh, hP, hT, htE]
  have hmass (f : TorusField (b * N)) :
      ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 ≤ f ⬝ᵥ (L *ᵥ f) := by
    simp only [L, ref_massive_form]
    exact le_add_of_nonneg_left (ref_laplacian_form_nonneg f)
  let ψ (z : TorusSite (b * N)) := (r / b) * (torusDist1 z y : ℝ)
  have hP (z z' : TorusSite (b * N)) : |P z z'| ≤ M * Real.exp (-a * torusDist z z') := by
    have hh := hdecay b (b * N) hb hodd (hN.mul_left b) m ν hν t ht z z'
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)
  have hweighted (f : TorusField (b * N)) :
      (d / 2) * (f ⬝ᵥ (L *ᵥ f)) ≤ (fun x => Real.exp (ψ x) * f x) ⬝ᵥ
        (Θ *ᵥ fun x => Real.exp (-ψ x) * f x) := by
    have hh := ref_weightedForm_lower Θ hΘ.isHermitian.isSymm ψ f (D * (r / b) ^ 2)
      (fun z => hrow b N hodd P hP hr.le hr1 hra y z)
    refine le_trans ?_ hh
    have hcost' : D * (r / b) ^ 2 * ∑ x, f x ^ 2 ≤ (d / 2) * (f ⬝ᵥ (L *ᵥ f)) := by
      rw [div_pow, div_eq_mul_inv, ← mul_assoc D, mul_assoc (D * r ^ 2)]
      exact (mul_le_mul_of_nonneg_right hcost (by positivity)).trans
        (mul_le_mul_of_nonneg_left (hmass f) (half_pos hd).le)
    have he := hbase f
    dsimp only [d] at he hcost' ⊢
    linarith only [he, hcost']
  have hSob' (f : TorusField (b * N)) : Real.sqrt (∑ z, f z ^ 4) ≤ C * (f ⬝ᵥ (L *ᵥ f)) := by
    have hbn : b ≤ b * N := Nat.le_mul_of_pos_right _ (NeZero.pos N)
    have hh := hSob b (Nat.succ_le_of_lt (NeZero.pos b)) (b * N) hbn y f
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)).trans hh
  exact inverse_column_of_weighted_form b Θ hdet y r (d / 2) C hr.le (half_pos hd) hC
    hweighted hSob' x

end Phi44.Proofs
