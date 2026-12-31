module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Periodic

/-!
# Pointwise bounds of the heat kernel on the torus

For `1 ≤ r ≤ N` the kernel of `(-r²Δ)^i e^{r²Δ}` on the torus of side `N` and its differences of order `k` are at most `C r^{-3-k} (1+|x|/r)^{-M}` (`heatPower_le`). For `i = 0` the bounds
(e.ferro.heat) of `paper/phi44eps.tex`, line 970, are summed over the periodic images, whose distances are at least `N/2` apart in each coordinate. The Laplacian is a sum of second
differences with shifts, which gives the powers.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerKernel

variable {N : ℕ} [NeZero N]

/-- `∇_{k₁} ⋯ ∇_{k_m} f` on the torus. -/
@[expose] noncomputable def diffs (dirs : List (Fin 3)) (f : TorusField N) : TorusField N := dirs.foldr torusDiff f

omit [NeZero N] in
theorem diffs_nil (f : TorusField N) : diffs [] f = f := rfl

omit [NeZero N] in
theorem diffs_cons (j : Fin 3) (l : List (Fin 3)) (f : TorusField N) : diffs (j :: l) f = torusDiff j (diffs l f) := rfl

/-! ### The images -/

omit [NeZero N] in
private theorem torusProj_add_single (z : Site) (k : Fin 3) : torusProj N (z + Pi.single k 1) = torusProj N z + Pi.single k 1 := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [torusProj]
  · simp [torusProj, hi]

omit [NeZero N] in
private theorem hasSum_fibre_diff {a : Site → ℝ} {K : TorusField N} (h : ∀ x, HasSum (fun z : Site => if torusProj N z = x then a z else 0) (K x))
    (k : Fin 3) (x : TorusSite N) : HasSum (fun z : Site => if torusProj N z = x then latticeDiff k a z else 0) (torusDiff k K x) := by
  have h1 := (Equiv.addRight (Pi.single k 1 : Site)).hasSum_iff.mpr (h (x + Pi.single k 1))
  refine (h1.sub (h x)).congr_fun fun z => ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, torusProj_add_single, add_left_inj, latticeDiff]
  split_ifs <;> simp

omit [NeZero N] in
private theorem hasSum_fibre_diffs {a : Site → ℝ} {K : TorusField N} (h : ∀ x, HasSum (fun z : Site => if torusProj N z = x then a z else 0) (K x))
    (dirs : List (Fin 3)) (x : TorusSite N) :
    HasSum (fun z : Site => if torusProj N z = x then iteratedLatticeDiff dirs a z else 0) (diffs dirs K x) := by
  induction dirs generalizing x with
  | nil => exact h x
  | cons j l ih => exact hasSum_fibre_diff ih j x

private theorem hasSum_prod_line {f : ℤ → ℝ} {a : ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : HasSum f a) :
    HasSum (fun x : Site => ∏ k, f (x k)) (a * (a * a)) := by
  have h2 : HasSum (fun p : ℤ × ℤ => f p.1 * f p.2) (a * a) := hf.mul hf (hf.summable.mul_of_nonneg hf.summable hf0 hf0)
  have h3 : HasSum (fun p : ℤ × ℤ × ℤ => f p.1 * (f p.2.1 * f p.2.2)) (a * (a * a)) :=
    hf.mul h2 (hf.summable.mul_of_nonneg h2.summable hf0 fun p => mul_nonneg (hf0 _) (hf0 _))
  let e : Site ≃ ℤ × ℤ × ℤ :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun x => by funext k; fin_cases k <;> rfl
      right_inv := fun p => rfl }
  refine (e.hasSum_iff.mpr h3).congr_fun fun x => ?_
  rw [Fin.prod_univ_three, mul_assoc]
  rfl

private theorem summable_line : Summable fun n : ℤ => Real.exp (1 / 2 - |(n : ℝ)|) := by
  have h : Summable fun n : ℕ => Real.exp (1 / 2 - (n : ℝ)) := by
    refine (Real.summable_exp_neg_nat.mul_left (Real.exp (1 / 2))).congr fun n => ?_
    rw [← Real.exp_add, sub_eq_add_neg]
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h
  · simpa using h

/-- The images of a site, with an exponential decay at the length `r ≤ N`. -/
private theorem image_le {r : ℝ} (hr : 0 < r) (hrN : r ≤ N) (x : TorusSite N) (w : Site) :
    Real.exp (-(6 * siteNorm (torusRep x + (N : ℤ) • w) / r)) ≤
      Real.exp (-(3 * (torusNorm x / r))) * ∏ k, Real.exp (1 / 2 - |(w k : ℝ)|) := by
  set z := torusRep x + (N : ℤ) • w with hz
  have hN : (0 : ℝ) < N := hr.trans_le hrN
  have h1 : torusNorm x ≤ siteNorm z := by
    have h := torusNorm_torusProj_le (N := N) z
    have hp : torusProj N z = x := by
      conv_rhs => rw [← torusProj_torusRep x]
      funext k
      simp [hz, torusProj]
    rwa [hp] at h
  have h2 (k : Fin 3) : |(w k : ℝ)| - 1 / 2 ≤ siteNorm z / r := by
    have h3 := KernelBounds.abs_coord_le_siteNorm z k
    have h4 := two_mul_abs_torusRep_le x k
    have h5 : (z k : ℝ) = torusRep x k + N * w k := by simp [hz]
    have h6 : N * |(w k : ℝ)| ≤ |(z k : ℝ)| + |(torusRep x k : ℝ)| := by
      have : (N : ℝ) * w k = z k - torusRep x k := by rw [h5]; ring
      calc (N : ℝ) * |(w k : ℝ)| = |(N : ℝ) * w k| := by rw [abs_mul, abs_of_pos hN]
        _ ≤ _ := by rw [this]; exact abs_sub _ _
    have h7 : |(w k : ℝ)| - 1 / 2 ≤ siteNorm z / N := by
      rw [le_div_iff₀ hN]
      linarith
    exact h7.trans (div_le_div_of_nonneg_left (norm_nonneg _) hr hrN)
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  simp only [Fin.sum_univ_three]
  have h3 : torusNorm x / r ≤ siteNorm z / r := div_le_div_of_nonneg_right h1 hr.le
  have h4 : 6 * siteNorm z / r = 6 * (siteNorm z / r) := mul_div_assoc _ _ _
  rw [h4]
  linarith [h2 0, h2 1, h2 2]

/-- The differences of the heat kernel of the torus. -/
private theorem heat_le (k M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 1 ≤ r → r ≤ N → ∀ dirs : List (Fin 3), dirs.length = k →
    ∀ x : TorusSite N, |diffs dirs (torusHeatKernel N (r ^ 2)) x| ≤ C * (r ^ (3 + k))⁻¹ * (wt r x ^ M)⁻¹ := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 k 6 (by norm_num)
  obtain ⟨S, hS⟩ := summable_line
  have hS0 : 0 ≤ S := hS.nonneg fun n => (Real.exp_pos _).le
  set K : ℝ := M.factorial * ((3 : ℝ)⁻¹ ^ M * Real.exp 3) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(|C| + 1) * (S * (S * S) + 1) * K, by positivity, fun N _ r hr hrN dirs hd x => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hp : (r ^ 2) ^ (-((3 + k : ℝ) / 2)) = (r ^ (3 + k))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
    congr 1
    push_cast
    ring
  have h1 := (Periodisation.hasSum_images_iff N x _ _).mpr
    (hasSum_fibre_diffs (fun x => Kernels.hasSum_torusHeatKernel N (sq_nonneg r) x) dirs x)
  have h2 := (hasSum_prod_line (fun n => (Real.exp_pos _).le) hS).mul_left (|C| * (r ^ (3 + k))⁻¹ * Real.exp (-(3 * (torusNorm x / r))))
  have h3 := h1.norm_le_of_bounded h2 fun w => by
    rw [Real.norm_eq_abs]
    refine (hC (r ^ 2) hr2 _ dirs hd).trans ?_
    rw [hp, Real.sqrt_sq hr0.le, mul_assoc (|C| * _)]
    have := image_le hr0 hrN x w
    have hC' := le_abs_self C
    gcongr
  rw [Real.norm_eq_abs] at h3
  have hy : 0 ≤ torusNorm x / r := div_nonneg (torusNorm_nonneg x) hr0.le
  have h4 : Real.exp (-(3 * (torusNorm x / r))) ≤ K * (wt r x ^ M)⁻¹ := by
    have hw : 0 < wt r x ^ M := pow_pos (wt_pos hr0 x) M
    have h := one_add_pow_le_exp M (c := 3) (by norm_num) hy
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hw, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
    exact h
  calc _ ≤ |C| * (r ^ (3 + k))⁻¹ * Real.exp (-(3 * (torusNorm x / r))) * (S * (S * S)) := h3
    _ ≤ (|C| + 1) * (r ^ (3 + k))⁻¹ * (K * (wt r x ^ M)⁻¹) * (S * (S * S) + 1) := by
        have hw : 0 < wt r x ^ M := pow_pos (wt_pos hr0 x) M
        gcongr <;> linarith
    _ = _ := by ring

/-! ### Powers of the Laplacian -/

private theorem single_char (k : TorusSite N) (j : Fin 3) : Fourier.torusChar k (Pi.single j 1) = ZMod.stdAddChar (k j) := by
  rw [Fourier.torusChar, Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- `-Δ` is the sum of second differences with a shift. -/
private theorem laplace_mul (S : ℝ → ℝ) (x : TorusSite N) :
    torusLaplaceKernel N (fun X => X * S X) x =
      ∑ j : Fin 3, -(diffs [j, j] (torusLaplaceKernel N S) (x - Pi.single j 1)) := by
  apply Complex.ofReal_injective
  have hdiff (j : Fin 3) : -(diffs [j, j] (torusLaplaceKernel N S) (x - Pi.single j 1)) =
      2 * torusLaplaceKernel N S x - torusLaplaceKernel N S (x + Pi.single j 1) - torusLaplaceKernel N S (x - Pi.single j 1) := by
    simp only [diffs_cons, diffs_nil, torusDiff, sub_add_cancel]
    ring
  simp_rw [hdiff]
  push_cast
  simp only [Fourier.torusLaplaceKernel_eq_sum_char, mul_left_comm (2 : ℂ), ← mul_sub, ← mul_sum]
  congr 1
  simp_rw [mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hω : (lapSymbol (torusMomentum k) : ℂ) = ∑ j : Fin 3, (2 - Fourier.torusChar k (Pi.single j 1) - Fourier.torusChar k (-Pi.single j 1)) := by
    rw [lapSymbol]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Fourier.conj_torusChar, single_char, ← Complex.ofReal_cos, Fourier.cos_torusMomentum, sub_sub, Complex.add_conj]
    push_cast
    ring
  push_cast
  rw [hω, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg x, Fourier.torusChar_add_right, Fourier.torusChar_add_right]
  ring

omit [NeZero N] in
private theorem diffs_append (l l' : List (Fin 3)) (f : TorusField N) : diffs (l ++ l') f = diffs l (diffs l' f) := List.foldr_append

omit [NeZero N] in
private theorem diffs_shift (dirs : List (Fin 3)) (c : ℝ) (g : Fin 3 → TorusField N) (e : Fin 3 → TorusSite N) (x : TorusSite N) :
    diffs dirs (fun x => c * ∑ j, -(g j (x - e j))) x = c * ∑ j, -(diffs dirs (g j) (x - e j)) := by
  induction dirs generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [diffs_cons, torusDiff, ih]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [add_sub_right_comm]
    ring

/-- **The kernel of `(-r²Δ)^i e^{r²Δ}` on the torus** and its differences, for `1 ≤ r ≤ N`. -/
theorem heatPower_le (i k M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 1 ≤ r → r ≤ N → ∀ dirs : List (Fin 3), dirs.length = k →
    ∀ x : TorusSite N, |diffs dirs (torusLaplaceKernel N fun X => (r ^ 2 * X) ^ i * Real.exp (-(r ^ 2 * X))) x| ≤
      C * (r ^ (3 + k))⁻¹ * (wt r x ^ M)⁻¹ := by
  induction i generalizing k with
  | zero =>
    obtain ⟨C, hC, h⟩ := heat_le k M
    refine ⟨C, hC, fun N _ r hr hrN dirs hd x => ?_⟩
    simp only [pow_zero, one_mul]
    rw [torusHeat_eq]
    exact h N r hr hrN dirs hd x
  | succ i ih =>
    obtain ⟨C, hC, h⟩ := ih (k + 2)
    refine ⟨3 * (C * 2 ^ M), by positivity, fun N _ r hr hrN dirs hd x => ?_⟩
    have hr0 : 0 < r := one_pos.trans_le hr
    have he : torusLaplaceKernel N (fun X => (r ^ 2 * X) ^ (i + 1) * Real.exp (-(r ^ 2 * X))) = fun x => r ^ 2 *
        ∑ j : Fin 3, -(diffs [j, j] (torusLaplaceKernel N fun X => (r ^ 2 * X) ^ i * Real.exp (-(r ^ 2 * X))) (x - Pi.single j 1)) := by
      funext x
      rw [← laplace_mul, ← torusLaplaceKernel_const_mul]
      congr 1
      funext X
      ring
    rw [he, diffs_shift, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)]
    have h1 (j : Fin 3) : |-(diffs dirs (diffs [j, j] (torusLaplaceKernel N fun X => (r ^ 2 * X) ^ i * Real.exp (-(r ^ 2 * X)))) (x - Pi.single j 1))| ≤
        C * 2 ^ M * (r ^ (3 + (k + 2)))⁻¹ * (wt r x ^ M)⁻¹ := by
      rw [abs_neg, ← diffs_append]
      refine (h N r hr hrN (dirs ++ [j, j]) (by simp [hd]) _).trans ?_
      have hw := wt_pos hr0 x
      have hw' := wt_pos hr0 (x - Pi.single j 1)
      have h2 : wt r x ≤ 2 * wt r (x - Pi.single j 1) :=
        (wt_le_mul_sub hr0 x (Pi.single j 1)).trans (mul_le_mul_of_nonneg_right (wt_single_le hr j) hw'.le)
      have h3 : (wt r (x - Pi.single j 1) ^ M)⁻¹ ≤ 2 ^ M * (wt r x ^ M)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm, ← mul_pow]
        exact pow_le_pow_left₀ hw.le h2 M
      calc _ ≤ C * (r ^ (3 + (k + 2)))⁻¹ * (2 ^ M * (wt r x ^ M)⁻¹) := by gcongr
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h1 j)) (by positivity)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : r ^ (3 + (k + 2)) = r ^ 2 * r ^ (3 + k) := by ring
    rw [this]
    field_simp
    norm_num

/-- The weighted sums of the same kernels are bounded. -/
theorem wsum_heatPower_le (i M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 1 ≤ r → r ≤ N →
    wsum r M (torusLaplaceKernel N fun X => (r ^ 2 * X) ^ i * Real.exp (-(r ^ 2 * X))) ≤ C := by
  obtain ⟨C, hC, h⟩ := heatPower_le i 0 (M + 6)
  refine ⟨64 * C, by positivity, fun N _ r hr hrN => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  refine (wsum_le_of_abs_le hr M (B := C * (r ^ 3)⁻¹) (by positivity) fun x => h N r hr hrN [] rfl x).trans (le_of_eq ?_)
  field_simp

end Phi44Eps.Proofs.LowerKernel
