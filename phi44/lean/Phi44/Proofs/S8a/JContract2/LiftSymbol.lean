module

public import Phi44.Proofs.S8a.JContract2.Lift
import Phi44.Proofs.S8a.JContract2.Taylor
import Phi44.Proofs.S7.Capacity.Weighted

/-!
# Fourth-order cancellation of the lifted symbol

The signed lifts give a product of four cosines. The coordinate permutation
symmetry makes their quadratic terms identical, as in paper lines 1673–1676.
-/

open Matrix Finset Complex
open scoped Matrix

namespace Phi44.Proofs.JContract2

variable {N : ℕ} [NeZero N]

/-- The positive Fourier phase at an arbitrary lattice site. -/
@[expose] public noncomputable def siteWave (p : Fin 4 → ℝ) (z : Site) : ℂ :=
  exp (momentumDot p z * I)

/-- At a torus frequency the phase depends only on the residue of the site. -/
public theorem siteWave_reduce (j : TorusSite N) (z : Site) :
    siteWave (torusMomentum j) z = formWave j (coef_reduce N z) := by
  rw [formWave_char]
  have hx : (∑ k, j k * coef_reduce N z k) =
      ((∑ k, ((j k).val : ℤ) * z k : ℤ) : ZMod N) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, coef_reduce]
  rw [hx, ZMod.stdAddChar_coe]
  unfold siteWave torusMomentum momentumDot
  apply congrArg exp
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The phase is a character in its torus site variable. -/
private theorem wave_add (j x y : TorusSite N) : formWave j (x + y) = formWave j x * formWave j y := by
  simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- The averaged symbol of the shortest lift, with the same averaging as line 1673. -/
@[expose] public noncomputable def liftSymbol
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ y, F 0 y * ∏ i, Real.cos (p i * (torusLift y i : ℝ))

private theorem sum_signed_phase (p : Fin 4 → ℝ) (z : Site) :
    (∑ e : Fin 4 → Bool, siteWave p (signed e z)) =
      (16 : ℂ) * ∏ i, (Real.cos (p i * (z i : ℝ)) : ℂ) := by
  have he (e : Fin 4 → Bool) : siteWave p (signed e z) =
      ∏ i, exp (((p i * ((if e i = true then -z i else z i : ℤ) : ℝ) : ℝ) : ℂ) * I) := by
    unfold siteWave momentumDot signed
    rw [ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (i : Fin 4) (e : Bool) =>
    exp (((p i * ((if e = true then -z i else z i : ℤ) : ℝ) : ℝ) : ℂ) * I))]
  have h (i : Fin 4) : (∑ e : Bool,
      exp (((p i * ((if e = true then -z i else z i : ℤ) : ℝ) : ℝ) : ℂ) * I)) =
      (2 : ℂ) * (Real.cos (p i * (z i : ℝ)) : ℂ) := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true, Int.cast_neg, mul_neg,
      ofReal_neg, neg_mul]
    rw [add_comm, ← neg_mul, ← two_cos, ← ofReal_cos]
  simp_rw [h, prod_mul_distrib]
  norm_num [Finset.prod_const, Fintype.card_fin]

/-- The product-of-cosines symbol sums the full lattice lift. -/
public theorem lift_symbol_hasSum (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (p : Fin 4 → ℝ) :
    HasSum (fun z => (liftKernel F z : ℂ) * siteWave p z) (liftSymbol F p : ℂ) := by
  have h := lift_pairing F (siteWave p)
  simp only [Complex.real_smul] at h
  rw [sum_comm] at h
  simp only [liftSymbol, ofReal_sum, ofReal_mul, ofReal_prod]
  convert h using 1
  apply sum_congr rfl
  intro y _
  rw [← mul_sum, sum_signed_phase]
  simp only [ofReal_mul, ofReal_inv, ofReal_ofNat]
  ring

/-- The averaged symbol is periodic in each momentum coordinate. -/
public theorem lift_symbol_translate (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (p : Fin 4 → ℝ) (v : Site) :
    liftSymbol F (fun i => p i + 2 * Real.pi * (v i : ℝ)) = liftSymbol F p := by
  unfold liftSymbol
  refine sum_congr rfl fun y _ => congrArg (F 0 y * ·) (prod_congr rfl fun i _ => ?_)
  rw [show (p i + 2 * Real.pi * (v i : ℝ)) * (torusLift y i : ℝ) =
      p i * (torusLift y i : ℝ) + ((v i * torusLift y i : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi]

/-- The fine torus eigenvalues are samples of the lifted symbol. -/
public theorem lift_period_wave {M : ℕ} [NeZero M]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (j : TorusSite M) :
    (liftPeriod M F).map ofRealHom *ᵥ formWave j = (liftSymbol F (torusMomentum j) : ℂ) • formWave j := by
  classical
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe,
    liftPeriod, ofReal_sum, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (TorusSite M)))]
  have he (e : Fin 4 → Bool) (a : TorusSite N) :
      (∑ y : TorusSite M, ((if y - x = coef_reduce M (signed e (torusLift a))
        then (16 : ℝ)⁻¹ * F 0 a else 0 : ℝ) : ℂ) * formWave j y) =
      (((16 : ℝ)⁻¹ * F 0 a : ℝ) : ℂ) * siteWave (torusMomentum j) (signed e (torusLift a)) *
        formWave j x := by
    simp only [sub_eq_iff_eq_add, apply_ite Complex.ofReal, ofReal_zero, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, wave_add, siteWave_reduce, mul_assoc]
  simp_rw [he, ← sum_mul]
  have h := (lift_symbol_hasSum F (torusMomentum j)).unique (lift_pairing F (siteWave (torusMomentum j)))
  simp only [Complex.real_smul] at h
  rw [← h]

private theorem coordinate_moment (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hs : MatrixLatticeSymmetric F) (i : Fin 4) :
    (∑ y, F 0 y * (torusLift y i : ℝ)^2) = secondMoment F := by
  let e : TorusSite N ≃ TorusSite N :=
    (Equiv.swap (0 : Fin 4) i).arrowCongr (Equiv.refl (ZMod N))
  rw [← e.sum_comp]
  unfold secondMoment
  refine sum_congr rfl fun y _ => ?_
  have h (y : TorusSite N) : e y = y ∘ Equiv.swap 0 i := by
    funext j
    rfl
  rw [h, show torusLift (y ∘ ⇑(Equiv.swap 0 i)) i = torusLift y 0 by
    simp [torusLift]]
  have hh : F 0 (y ∘ ⇑(Equiv.swap 0 i)) = F 0 y := hs.1 (Equiv.swap 0 i) 0 y
  rw [hh]
  exact mul_comm _ _

/-- The fourth-order remainder for the zero-total, zero-second-moment lift. -/
public theorem lift_fourth (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hs : MatrixLatticeSymmetric F) (h0 : matrixTotal F = 0) (h2 : secondMoment F = 0)
    {r ε : ℝ} (hr : 0 < r)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε) (p : Fin 4 → ℝ) :
    |liftSymbol F p| ≤ (24 / r^4) * ε * (∑ i, p i^2)^2 := by
  have hquad : ∑ y : TorusSite N, F 0 y * (∑ i, (p i * (torusLift y i : ℝ))^2) = 0 := by
    simp only [mul_sum, mul_pow]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    simp only [← mul_left_comm (p i ^ 2), ← mul_sum, coordinate_moment F hs, h2, mul_zero]
  have hzero : (∑ y, F 0 y) = 0 := h0
  have he : liftSymbol F p =
      ∑ y, F 0 y * ((∏ i, Real.cos (p i * (torusLift y i : ℝ))) - 1 +
        (∑ i, (p i * (torusLift y i : ℝ))^2) / 2) := by
    simp only [liftSymbol, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
      ← mul_div_assoc, ← sum_div, hzero, hquad, zero_div, sub_zero, add_zero]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, ((24 / r^4) * (∑ i, p i^2)^2) * (Real.exp (r * torusDist 0 y) * |F 0 y|) := by
      apply sum_le_sum
      intro y _
      rw [abs_mul]
      have h := prod_cos_fourth univ (fun i => p i * (torusLift y i : ℝ))
      have hnorm (i : Fin 4) : (torusLift y i : ℝ)^2 ≤ torusDist 0 y ^ 2 := by
        have hc := capacity_cdist_valMinAbs (0 : ZMod N) (y i)
        rw [zero_sub, ZMod.natAbs_valMinAbs_neg] at hc
        have hh : (cdist (0 : ZMod N) (y i) : ℝ)^2 ≤ torusDist 0 y ^ 2 := by
          unfold torusDist
          rw [Real.sq_sqrt (by positivity)]
          exact single_le_sum (f := fun i => (cdist ((0 : TorusSite N) i) (y i) : ℝ)^2)
            (fun _ _ => sq_nonneg _) (mem_univ i)
        rw [hc, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs] at hh
        exact hh
      have hsum : ∑ i, (p i * (torusLift y i : ℝ))^2 ≤
          (∑ i, p i^2) * torusDist 0 y ^ 2 := by
        rw [sum_mul]
        exact sum_le_sum fun i _ => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hnorm i) (sq_nonneg _)
      have hd := pow_le_weight hr (show 0 ≤ torusDist 0 y from Real.sqrt_nonneg _) 4
      norm_num [Nat.factorial] at hd
      refine (mul_le_mul_of_nonneg_left (h.trans
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hsum _)) (abs_nonneg _)).trans ?_
      rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by decide, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq (by ring)

/-- The absolute bound from the weighted row norm, without moment conditions. -/
private theorem lift_abs (F : Matrix (TorusSite N) (TorusSite N) ℝ) {r ε : ℝ} (hr : 0 ≤ r)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε) (p : Fin 4 → ℝ) :
    |liftSymbol F p| ≤ ε := by
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)).trans hF
  rw [abs_mul, mul_comm, Finset.abs_prod]
  have hc : (∏ i, |Real.cos (p i * (torusLift y i : ℝ))|) ≤ 1 :=
    prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
  have he : 1 ≤ Real.exp (r * torusDist 0 y) := Real.one_le_exp (mul_nonneg hr (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (hc.trans he) (abs_nonneg _)

/-- The uniform and fourth-order bounds on the lifted symbol. -/
public theorem lift_min (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hs : MatrixLatticeSymmetric F) (h0 : matrixTotal F = 0) (h2 : secondMoment F = 0)
    {r ε : ℝ} (hr : 0 < r)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε) (p : Fin 4 → ℝ) :
    |liftSymbol F p| ≤ min ε ((24 / r^4) * ε * (∑ i, p i^2)^2) :=
  le_min (lift_abs F hr.le hF p) (lift_fourth F hs h0 h2 hr hF p)

end Phi44.Proofs.JContract2
