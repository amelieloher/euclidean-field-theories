module

public import Phi44.Statements.S8a.Interp
import Phi44.Proofs.S8b.Zstep.FieldDerivative
import Phi44.Proofs.S8b.Zstep.JetAlgebra
import Phi44.Proofs.S7.Ref.TorusDistance

/-! # The fitted-equation smallness conditions at the fine level -/

open scoped ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

omit [NeZero N] in
private theorem zstep_dist_self (x : TorusSite N) : torusDist x x = 0 := by
  simp [torusDist, cdist]

/-- The exponential of the pair distance is one term of the two-index
envelope. -/
public theorem zstep_exp_dist_le_env (r : ℝ) (x y : TorusSite N) :
    Real.exp (-r * torusDist x y) ≤ env r 1 ![x, y] := by
  unfold env
  have h := Finset.single_le_sum (f := fun z : TorusSite N =>
    (1 : TorusField N) z * Real.exp (-r * ∑ i, torusDist z (![x, y] i)))
    (fun z _ => mul_nonneg (by simp only [Pi.one_apply]; norm_num) (Real.exp_nonneg _))
    (Finset.mem_univ x)
  simpa only [Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, zstep_dist_self, zero_add] using h

/-- Dropping the field-growth factor from the envelope decreases it,
since the factor at the summation site is at least one. -/
public theorem zstep_env_le_growth {k : ℕ} (r : ℝ) (xs : Fin k → TorusSite N) (φ : TorusField N) :
    env r 1 xs ≤ envGrowth r 1 xs φ := by
  unfold env envGrowth
  refine Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (mul_nonneg (by simp only [Pi.one_apply]; norm_num) (Real.exp_nonneg _)) ?_
  have h := Finset.single_le_sum (f := fun u : TorusSite N => Real.exp (-r * torusDist y u + |φ u|))
    (fun u _ => Real.exp_nonneg _) (Finset.mem_univ y)
  apply le_trans _ h
  simp only [zstep_dist_self, mul_zero, zero_add]
  exact Real.one_le_exp (abs_nonneg _)

/-- The mean Hessian agrees with the reference precision up to the mass
coordinate and the weighted quadratic remainder. -/
public theorem zstep_window_coordB_bound {cst : AdmConstants} {t K K' g a ν r gm L : ℝ}
    {H : TorusField N → ℝ} (h : InWindow b m N cst t K K' g a H ν r gm)
    (hT : ∀ x y, |refInvDerivT b m N ν t x y| ≤ L * env cst.ϱ' 1 ![x, y])
    (x y : TorusSite N) :
    |coordB b m N t H ν x y| ≤ (K' * gm ^ 2 + 2 * (K' * gm ^ 2 + a) * L) *
      env cst.ϱ' 1 ![x, y] := by
  let F := coordF2 b m N t H ν r
  let T := refInvDerivT b m N ν t
  let e := env cst.ϱ' 1 ![x, y]
  have hrow := h.2.2.2.1.2.1 x
  have hle : Real.exp (cst.ϱ' * torusDist x y) * |F x y| ≤ K' * gm ^ 2 :=
    (Finset.single_le_sum (f := fun u => Real.exp (cst.ϱ' * torusDist x u) * |F x u|)
      (fun u _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (Finset.mem_univ y)).trans hrow
  have hG : 0 ≤ K' * gm ^ 2 := (by positivity : 0 ≤ Real.exp (cst.ϱ' * torusDist x y) * |F x y|).trans hle
  have hF : |F x y| ≤ K' * gm ^ 2 * e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (zstep_exp_dist_le_env cst.ϱ' x y) hG)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hle)
  have hν := h.2.2.1.2.1
  have hr := h.2.2.2.2.2.2.2
  have hv : |ν * r| ≤ 2 * (K' * gm ^ 2 + a) := by
    rw [abs_mul, abs_of_nonneg (by linarith [hν.1])]
    exact mul_le_mul hν.2 hr (abs_nonneg _) (by norm_num)
  have he : coordB b m N t H ν x y = F x y + (ν * r) * T x y := by
    simp only [F, T, coordF2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_cancel]
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, add_mul, mul_assoc (2 * _)]
  exact add_le_add hF (mul_le_mul hv (hT x y) (abs_nonneg _)
    ((abs_nonneg _).trans hv))

/-- The order-four base bound and the order-five growth bound in admixture
give an order-four growth bound proportional to the window coupling. -/
public theorem zstep_window_fourth_bound {cst : AdmConstants} {t K K' g a ν r gm : ℝ}
    {H : TorusField N → ℝ} (h : InWindow b m N cst t K K' g a H ν r gm)
    (hϱ : 0 < cst.ϱ') (hK : 0 < K) (hgm : gm ≤ 1) :
    let W := (2 * (1 - Real.exp (-(cst.ϱ' / 2)))⁻¹) ^ 4
    DerivBound cst.ϱ' 4 H ((cst.ς ^ 2 * K ^ 2 + 2 * W * K ^ 3) * gm) := by
  dsimp only
  let W := (2 * (1 - Real.exp (-(cst.ϱ' / 2)))⁻¹) ^ 4
  let ε := K * Real.sqrt gm
  obtain ⟨ν₀, t₀, hBase⟩ := h.2.1.2.2.1
  have hg := h.2.2.2.2.1
  have hsm : ContDiff ℝ (4 + 1 : ℕ) H := h.2.2.1.1.2.2.1.of_le (by norm_num)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hp : ε ^ 2 = K ^ 2 * gm := by dsimp only [ε]; rw [mul_pow, Real.sq_sqrt hg.le]
  have hh : Real.sqrt gm ≤ 1 := (Real.sqrt_le_one).2 hgm
  have hcube : ε ^ 3 ≤ K ^ 3 * gm := by
    calc
      _ = K ^ 3 * gm * Real.sqrt gm := by
        rw [show ε ^ 3 = ε ^ 2 * ε by ring, hp]
        dsimp only [ε]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hh
  intro φ xs
  have hf := zstep_field_entry_from_zero_le (k := 4) hsm hϱ (pow_nonneg hε 3) hBase.2.2.2.2 φ xs
  have hz := hBase.2.2.2.1 xs
  have hz' : |derivEntry 4 H 0 xs| ≤
      cst.ς ^ 2 * (K ^ 2 * gm) * envGrowth cst.ϱ' 1 xs φ := by
    rw [← hp]
    exact hz.trans (mul_le_mul_of_nonneg_left (zstep_env_le_growth cst.ϱ' xs φ) (by positivity))
  have hf' := hf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcube (show 0 ≤ 2 * W by dsimp [W]; positivity))
    (zstep_envGrowth_nonneg xs φ))
  have hadd := abs_add_le (derivEntry 4 H φ xs - derivEntry 4 H 0 xs) (derivEntry 4 H 0 xs)
  rw [sub_add_cancel] at hadd
  nlinarith only [hadd, hz', hf']

end Phi44.Proofs
