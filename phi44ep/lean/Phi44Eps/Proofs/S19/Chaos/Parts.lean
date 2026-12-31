module

public import Phi44Eps.Proofs.S19.Chaos.Expansion
public import Phi44Eps.Proofs.S19.Chaos.Facts
import Phi44Eps.Proofs.S19.BlockBounds.Conv
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The contributions of the two parts of `Ψ`

Paper `paper/phi44eps.tex`, lines 8457–8478. The kernels of both parts are nonnegative and translation invariant, so `Model.schur` applies.
* `linear_le` (Step 2): the linear part contributes at most `C ε² ‖v‖_h²`. The powers of `r` and `R` give `(R/r)^{4α-6} = e^{2εK} ≤ 3`.
* `quadratic_le` (e.upper.positive and Step 3): the quadratic part contributes at most `|v̄|²` times a sum over two momenta.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.Chaos

open BlockSymbol

variable {B : UpperBlock} {C₀ c₀ C : ℝ}

/-! ### Invariance -/

/-- `V₂` is invariant under translations. -/
theorem V₂_shift (B : UpperBlock) (a x y z w : TorusSite B.N) : B.V₂ ![x + a, y + a, z + a, w + a] = B.V₂ ![x, y, z, w] := by
  have h1 : (B.law 0).map (fun φ x => φ (x + a)) = B.law 0 := freeStateInvariant.2 B.N B.ε B.g B.lam (torusCutKernel B.N B.ε B.r) 0 a
  have e : (![x + a, y + a, z + a, w + a] : Fin 4 → TorusSite B.N) = fun i => ![x, y, z, w] i + a := by
    funext i
    fin_cases i <;> rfl
  rw [UpperBlock.V₂, UpperBlock.V₂, e]
  conv_rhs => rw [← h1]
  exact (FreeLaws.signedCumulant_map _ (fun z : TorusSite B.N => z + a) ![x, y, z, w]).symm

private theorem inv_conv (x y : TorusSite B.N) : B.S⁻¹ x y = B.S⁻¹ (x - y) 0 := by
  have h1 : B.S.submatrix (Equiv.addRight y) (Equiv.addRight y) = B.S := by
    ext u w
    have hD (u w : TorusSite B.N) : B.D (u + y) (w + y) = B.D u w := by rw [D_apply, D_apply B u w, add_sub_add_right_eq_sub]
    have hG (u w : TorusSite B.N) : B.G 0 (u + y) (w + y) = B.G 0 u w := by rw [G_apply, G_apply B u w, add_sub_add_right_eq_sub]
    have h2 : (B.D * B.G 0) (u + y) (w + y) = (B.D * B.G 0) u w := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight y)]
      exact sum_congr rfl fun z _ => by rw [Equiv.coe_addRight, hD, hG]
    simp only [UpperBlock.S, Matrix.submatrix_apply, Matrix.sub_apply, Equiv.coe_addRight, h2, Matrix.one_apply, add_left_inj]
  have h2 : B.S⁻¹.submatrix (Equiv.addRight y) (Equiv.addRight y) = B.S⁻¹ := by rw [← Matrix.inv_submatrix_equiv, h1]
  have h3 := congrFun (congrFun h2 (x - y)) 0
  have h4 : B.S⁻¹ (x - y + y) (0 + y) = B.S⁻¹ (x - y) 0 := h3
  rwa [sub_add_cancel, zero_add] at h4

/-! ### The vectors `v̄` and `h̄` -/

theorem one_le_w (hB : BlockFacts C₀ c₀ B) (h : B.Fld) (x : TorusSite B.N) : 1 ≤ B.w h x :=
  le_add_of_nonneg_right (BlockWeights.amplitude_nonneg (hB.contractive.pos.trans hB.contractive.lt) h x)

/-- `‖v̄‖_h ≤ C ‖v‖_h` (line 8317). -/
theorem normSq_vbar_le (F : ChaosFacts C₀ c₀ C B) (h v : B.Fld) : B.normSq h (B.vbar v) ≤ C ^ 2 * B.normSq h v := by
  have hB := F.block
  have hR := hB.contractive.pos.trans hB.contractive.lt
  have hρ := rho_pos hB
  have h1 := blockBoundsConv B hR h (fun x => B.ρ * B.S⁻¹ x 0) v 40 le_rfl
  have e (x : TorusSite B.N) : B.vbar v x = ∑ y, B.ρ * B.S⁻¹ (x - y) 0 * v y := by
    change B.ρ * ∑ y, B.S⁻¹ x y * v y = _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [inv_conv x y, mul_assoc]
  simp only [UpperBlock.normSq, e]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_w hB h x)) _) (sq_nonneg _)))
  have h2 : ∑ x, |B.ρ * B.S⁻¹ x 0| * (1 + torusNorm x / B.R) ^ 20 = B.ρ * ∑ x, B.S⁻¹ x 0 * (1 + torusNorm x / B.R) ^ 20 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [abs_of_nonneg (mul_nonneg hρ.le (F.inv_nonneg x 0)), mul_assoc]
  have h3 : B.ρ * ∑ x, B.S⁻¹ x 0 * (1 + torusNorm x / B.R) ^ 20 ≤ C :=
    (mul_le_mul_of_nonneg_left F.inv_moment hρ.le).trans_eq (mul_div_cancel₀ _ hρ.ne')
  rw [h2]
  refine pow_le_pow_left₀ (mul_nonneg hρ.le (sum_nonneg fun x _ => mul_nonneg (F.inv_nonneg x 0) ?_)) h3 2
  exact pow_nonneg (add_nonneg zero_le_one (div_nonneg (FiniteSet.torusNorm_nonneg x) hR.le)) 20

theorem sum_sq_vbar_le (hB : BlockFacts C₀ c₀ B) (h f : B.Fld) {m : ℕ} (hm : m ≤ 40) : ∑ x, B.w h x ^ m * f x ^ 2 ≤ B.normSq h f :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_w hB h x) hm) (sq_nonneg _)

/-- (e.upper.hbar), line 8319. -/
private theorem abs_hbar_le (F : ChaosFacts C₀ c₀ C B) (h : B.Fld) (z : TorusSite B.N) : |B.hbar h z| ≤ C / B.ρ * B.R ^ (-((3 + B.α) / 2)) * B.w h z := by
  have hB := F.block
  have hR := hB.contractive.pos.trans hB.contractive.lt
  have hw (u : TorusSite B.N) : 0 ≤ B.w h u := zero_le_one.trans (one_le_w hB h u)
  have hp : 0 ≤ B.R ^ (-((3 + B.α) / 2)) := Real.rpow_nonneg hR.le _
  have h1 (u : TorusSite B.N) : |h u| ≤ B.R ^ (-((3 + B.α) / 2)) * B.w h u := by
    have h2 := abs_le_amplitudeFrom (ε := B.ε) (h := h) (ρ := fun y => torusNorm (y - u)) hR (fun _ => FiniteSet.torusNorm_nonneg _) (Set.finite_range _).bddAbove u
    have h0 : torusNorm (u - u) = 0 := by simp [torusNorm, torusRep, siteNorm_eq]
    rw [h0, zero_div, add_zero, mul_one] at h2
    have h3 : amplitudeFrom B.ε B.R (fun y => torusNorm (y - u)) h ≤ B.w h u := le_add_of_nonneg_left zero_le_one
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h3 hp
  have h4 (u : TorusSite B.N) : B.w h u ≤ B.w h z * (1 + torusNorm (z - u) / B.R) ^ 20 := by
    have h5 := BlockWeights.amp_shift (ε := B.ε) hR h u z
    have h6 := BlockWeights.one_le_dist hR (z - u)
    rw [BlockWeights.dist_comm] at h5
    refine h5.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw z)
    exact le_self_pow₀ h6 (by norm_num)
  calc |B.hbar h z| ≤ ∑ u, B.S⁻¹ z u * |h u| := by
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun u _ => ?_)
        rw [abs_mul, abs_of_nonneg (F.inv_nonneg z u)]
    _ ≤ ∑ u, B.R ^ (-((3 + B.α) / 2)) * B.w h z * (B.S⁻¹ (z - u) 0 * (1 + torusNorm (z - u) / B.R) ^ 20) := by
        refine sum_le_sum fun u _ => ?_
        rw [inv_conv z u]
        have h7 := mul_le_mul_of_nonneg_left ((h1 u).trans (mul_le_mul_of_nonneg_left (h4 u) hp)) (F.inv_nonneg (z - u) 0)
        exact h7.trans_eq (by ring)
    _ = B.R ^ (-((3 + B.α) / 2)) * B.w h z * ∑ u, B.S⁻¹ u 0 * (1 + torusNorm u / B.R) ^ 20 := by
        rw [← mul_sum]
        exact congrArg _ ((Equiv.subLeft z).sum_comp fun u => B.S⁻¹ u 0 * (1 + torusNorm u / B.R) ^ 20)
    _ ≤ B.R ^ (-((3 + B.α) / 2)) * B.w h z * (C / B.ρ) := mul_le_mul_of_nonneg_left F.inv_moment (mul_nonneg hp (hw z))
    _ = _ := by ring

/-! ### The linear part -/

/-- `(R/r)^{4α-6} = e^{2εK} ≤ 3`. -/
theorem exp_eps_K_le (F : ChaosFacts C₀ c₀ C B) : B.ε * B.K ≤ 1 / 16 := by
  have h0 := F.block.eps_pos
  have h1 : Real.log (1 / B.ε) ≤ 1 / B.ε := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc B.ε * B.K ≤ B.ε * (1 / 16 * (1 / B.ε)) := mul_le_mul_of_nonneg_left (F.K_le.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) h0.le
    _ = 1 / 16 := by field_simp

theorem ratio_eq (hB : BlockFacts C₀ c₀ B) : B.R = B.r * Real.exp B.K := by
  have hr := hB.contractive.pos
  rw [UpperBlock.K, Real.exp_log (div_pos (hr.trans hB.contractive.lt) hr)]
  field_simp

theorem rho_exp (hB : BlockFacts C₀ c₀ B) : B.ρ = Real.exp (-(B.α * B.K)) := by
  have hr := hB.contractive.pos
  rw [hB.rho_eq, ratio_eq hB, div_mul_cancel_left₀ hr.ne', ← Real.exp_neg, ← Real.exp_mul]
  congr 1
  ring

private theorem powers_le (F : ChaosFacts C₀ c₀ C B) :
    (B.r ^ (-B.α) * (1 / B.ρ * B.R ^ (-((3 + B.α) / 2))) * B.r ^ (3 + 2 * B.α)) ^ 2 * (B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3)) ≤ 3 := by
  have hB := F.block
  have hr := hB.contractive.pos
  have hα := (alpha_mem hB).1
  have hK := exp_eps_K_le F
  have e : (B.r ^ (-B.α) * (1 / B.ρ * B.R ^ (-((3 + B.α) / 2))) * B.r ^ (3 + 2 * B.α)) ^ 2 * (B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3)) = Real.exp (2 * (B.ε * B.K)) := by
    have hα0 : B.α ≠ 0 := by linarith
    have hα2 : B.α = (3 + B.ε) / 2 := rfl
    have hrl : B.r = Real.exp (Real.log B.r) := (Real.exp_log hr).symm
    rw [ratio_eq hB, rho_exp hB]
    set L := Real.log B.r
    rw [hrl]
    simp only [← Real.exp_add, ← Real.exp_mul, one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    field_simp
    rw [hα2]
    push_cast
    ring
  rw [e]
  have h1 : Real.exp (2 * (B.ε * B.K)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_one_lt_three]

/-- **Step 2** (line 8468): the contribution of the linear part. -/
theorem linear_le (F : ChaosFacts C₀ c₀ C B) (hC₀ : 0 < C₀) (hC : 0 < C) (h v : B.Fld) :
    ∑ x, ∑ i, ∑ j, (modelOne F.block F.unit F.inv_nonneg).op (kerOne B (B.vbar v) (B.hbar h)) x i *
      (modelOne F.block F.unit F.inv_nonneg).op (kerOne B (B.vbar v) (B.hbar h)) x j * cov B i j ≤ 3 * C₀ ^ 2 * C ^ 7 * B.ε ^ 2 * B.normSq h v := by
  have hB := F.block
  have hr := hB.contractive.pos
  have hR := hr.trans hB.contractive.lt
  have hd := mass_pos hB
  have hρ := rho_pos hB
  have hε := hB.eps_pos
  set M := modelOne F.block F.unit F.inv_nonneg with hM
  set H := C / B.ρ * B.R ^ (-((3 + B.α) / 2)) with hH
  have hH0 : 0 ≤ H := mul_nonneg (div_nonneg hC.le hρ.le) (Real.rpow_nonneg hR.le _)
  let J (z : TorusSite B.N) : ℝ := 1 + torusNorm z / B.r
  have hJ (z : TorusSite B.N) : 0 ≤ J z := add_nonneg zero_le_one (div_nonneg (FiniteSet.torusNorm_nonneg z) hr.le)
  let U (x y w : TorusSite B.N) : ℝ := B.d * H * ∑ z, B.V₂ ![x, y, z, w] * J (z - y)
  let f (y : TorusSite B.N) : ℝ := B.w h y * |B.vbar v y|
  have hw (u : TorusSite B.N) : 0 ≤ B.w h u := zero_le_one.trans (one_le_w hB h u)
  have hU0 (x y w : TorusSite B.N) : 0 ≤ U x y w := mul_nonneg (mul_nonneg hd.le hH0) (sum_nonneg fun z _ => mul_nonneg (F.V_nonneg _) (hJ _))
  have hUs (a x y w : TorusSite B.N) : U (x + a) (y + a) (M.shift a w) = U x y w := by
    change B.d * H * ∑ z, B.V₂ ![x + a, y + a, z, w + a] * J (z - (y + a)) = _
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine congrArg _ (sum_congr rfl fun z _ => ?_)
    rw [Equiv.coe_addRight, V₂_shift, add_sub_add_right_eq_sub]
  -- the kernel is dominated
  have hdom (x w : TorusSite B.N) : |kerOne B (B.vbar v) (B.hbar h) x w| ≤ ∑ y, f y * U x y w := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    have h1 (z : TorusSite B.N) : |B.V₂ ![x, y, z, w] * B.hbar h z| ≤ H * B.w h y * (B.V₂ ![x, y, z, w] * J (z - y)) := by
      have h2 := BlockWeights.amp_shift (ε := B.ε) hR h z y
      have h3 : BlockWeights.dist B.R (z - y) ≤ J (z - y) :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (FiniteSet.torusNorm_nonneg _) hr hB.contractive.lt.le)
      have h4 : |B.hbar h z| ≤ H * (J (z - y) * B.w h y) :=
        (abs_hbar_le F h z).trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 (hw y))) hH0)
      rw [abs_mul, abs_of_nonneg (F.V_nonneg _)]
      exact (mul_le_mul_of_nonneg_left h4 (F.V_nonneg _)).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_of_pos hd]
    calc |B.vbar v y| * (B.d * |∑ z, B.V₂ ![x, y, z, w] * B.hbar h z|) ≤ |B.vbar v y| * (B.d * ∑ z, H * B.w h y * (B.V₂ ![x, y, z, w] * J (z - y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => h1 z)) hd.le) (abs_nonneg _)
      _ = f y * U x y w := by
          rw [← mul_sum]
          simp only [f, U]
          ring
  have hop (x w : TorusSite B.N) : |M.op (kerOne B (B.vbar v) (B.hbar h)) x w| ≤ ∑ y, f y * M.op (fun x j => U x y j) x w :=
    (M.abs_op_le hdom x w).trans_eq (M.op_sum f U x w)
  have hsch := M.schur hU0 hUs f
  have hf : ∑ y, f y ^ 2 ≤ C ^ 2 * B.normSq h v := by
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) ((sum_sq_vbar_le hB h (B.vbar v) (m := 2) (by norm_num)).trans (normSq_vbar_le F h v))
    rw [mul_pow, sq_abs]
  have hsum : ∑ y, ∑ j, U 0 y j ≤ B.d * H * (C * B.ε * B.r ^ (3 + 2 * B.α)) := by
    simp only [U, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (sum_congr rfl fun y _ => sum_comm)) F.V_row) (mul_nonneg hd.le hH0)
  have hmode : ∑ κ, M.c κ * ((1 + M.τ κ) / (M.σ (M.mom κ) + M.τ κ)) ^ 2 ≤ C * B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3) := by
    refine le_trans ?_ F.sum_three
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    change modeVar B k * ((1 + B.σ k) / (B.σ k + B.σ k)) ^ 2 ≤ _
    have hσ := sigma_pos hB k
    have h1 : (1 + B.σ k) / (B.σ k + B.σ k) ≤ 1 / B.σ k := by
      rw [div_le_div_iff₀ (by positivity) hσ]
      nlinarith [(sigma_bounds hB k).2.2]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (modeVar_nonneg hB k)).trans_eq ?_
    rw [modeVar]
    field_simp
  have hUsum : 0 ≤ ∑ y, ∑ j, U 0 y j := sum_nonneg fun y _ => sum_nonneg fun j _ => hU0 0 y j
  have hmode0 : 0 ≤ ∑ κ, M.c κ * ((1 + M.τ κ) / (M.σ (M.mom κ) + M.τ κ)) ^ 2 := sum_nonneg fun κ _ => mul_nonneg (M.c_nonneg κ) (sq_nonneg _)
  have hN : 0 ≤ B.normSq h v := sum_nonneg fun x _ => mul_nonneg (pow_nonneg (hw x) _) (sq_nonneg _)
  have hdr : B.d ≤ C₀ * B.r ^ (-B.α) := by
    rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
    exact hB.mass_mul_le
  have hra : 0 ≤ B.r ^ (3 + 2 * B.α) := Real.rpow_nonneg hr.le _
  have hP0 : 0 ≤ C * B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3) := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hρ.le _)
  calc _ ≤ ∑ x, ∑ i, ∑ j, (∑ y, f y * M.op (fun x j => U x y j) x i) * (∑ y, f y * M.op (fun x j => U x y j) x j) * cov B i j := by
        refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (M.P_nonneg i j)
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hop x i) (hop x j) (abs_nonneg _) ((abs_nonneg _).trans (hop x i))
    _ ≤ (∑ y, f y ^ 2) * ((∑ y, ∑ j, U 0 y j) ^ 2 * ∑ κ, M.c κ * ((1 + M.τ κ) / (M.σ (M.mom κ) + M.τ κ)) ^ 2) := hsch
    _ ≤ C ^ 2 * B.normSq h v * ((C₀ * B.r ^ (-B.α) * H * (C * B.ε * B.r ^ (3 + 2 * B.α))) ^ 2 * (C * B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3))) := by
        have h1 : ∑ y, ∑ j, U 0 y j ≤ C₀ * B.r ^ (-B.α) * H * (C * B.ε * B.r ^ (3 + 2 * B.α)) :=
          hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdr hH0) (mul_nonneg (mul_nonneg hC.le hε.le) hra))
        exact mul_le_mul hf (mul_le_mul (pow_le_pow_left₀ hUsum h1 2) hmode hmode0 (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hmode0) (mul_nonneg (sq_nonneg _) hN)
    _ = C₀ ^ 2 * C ^ 7 * B.ε ^ 2 * B.normSq h v *
          ((B.r ^ (-B.α) * (1 / B.ρ * B.R ^ (-((3 + B.α) / 2))) * B.r ^ (3 + 2 * B.α)) ^ 2 * (B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3))) := by rw [hH]; ring
    _ ≤ C₀ ^ 2 * C ^ 7 * B.ε ^ 2 * B.normSq h v * 3 := mul_le_mul_of_nonneg_left (powers_le F) (mul_nonneg (by positivity) hN)
    _ = _ := by ring

/-! ### The quadratic part -/

/-- The factor `𝓜(a₁,a₂,a₃) = (a₁a₂)⁻¹ ((1+a₁+a₂)/(a₁+a₂+a₃))²` (line 8483). -/
@[expose] noncomputable def modeFactor (a₁ a₂ a₃ : ℝ) : ℝ := 1 / (a₁ * a₂) * ((1 + a₁ + a₂) / (a₁ + a₂ + a₃)) ^ 2

/-- (e.upper.positive) and the first bound of Step 3 (line 8480): the contribution of the quadratic part. -/
theorem quadratic_le (F : ChaosFacts C₀ c₀ C B) (v : B.Fld) :
    ∑ x, ∑ i, ∑ j, (modelTwo F.block F.unit F.inv_nonneg).op (kerTwo B (B.vbar v)) x i *
      (modelTwo F.block F.unit F.inv_nonneg).op (kerTwo B (B.vbar v)) x j * (cov B i.1 j.1 * cov B i.2 j.2) ≤
      sqNorm (B.vbar v) * ((B.d / 2 * ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w]) ^ 2 * (B.d ^ 2 * ((B.N : ℝ)⁻¹ ^ 6 *
        ∑ k, ∑ k', (1 - B.s (B.mom k)) * (1 - B.s (B.mom k')) * modeFactor (B.σ k) (B.σ k') (B.σ (k + k'))))) := by
  have hB := F.block
  set M := modelTwo F.block F.unit F.inv_nonneg with hM
  let U (x y : TorusSite B.N) (j : TorusSite B.N × TorusSite B.N) : ℝ := B.d / 2 * B.V₂ ![x, y, j.1, j.2]
  have hU0 (x y : TorusSite B.N) (j : TorusSite B.N × TorusSite B.N) : 0 ≤ U x y j := mul_nonneg (div_nonneg (mass_pos hB).le zero_le_two) (F.V_nonneg _)
  have hUs (a x y : TorusSite B.N) (j : TorusSite B.N × TorusSite B.N) : U (x + a) (y + a) (M.shift a j) = U x y j := by
    change B.d / 2 * B.V₂ ![x + a, y + a, j.1 + a, j.2 + a] = _
    rw [V₂_shift]
  have hop (x : TorusSite B.N) (j : TorusSite B.N × TorusSite B.N) : M.op (kerTwo B (B.vbar v)) x j = ∑ y, B.vbar v y * M.op (fun x j => U x y j) x j := M.op_sum (B.vbar v) U x j
  simp only [hop]
  refine (M.schur hU0 hUs (B.vbar v)).trans (le_of_eq ?_)
  rw [sqNorm]
  congr 2
  · simp only [U, Fintype.sum_prod_type, ← mul_sum]
  · rw [mul_sum, mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k' _ => ?_
    change modeVar B k * modeVar B k' * ((1 + (B.σ k + B.σ k')) / (B.σ (k + k') + (B.σ k + B.σ k'))) ^ 2 = _
    have h1 := sigma_pos hB k
    have h2 := sigma_pos hB k'
    rw [modeVar, modeVar, modeFactor, ← add_assoc, add_comm (B.σ (k + k'))]
    field_simp

end Phi44Eps.Proofs.Chaos
