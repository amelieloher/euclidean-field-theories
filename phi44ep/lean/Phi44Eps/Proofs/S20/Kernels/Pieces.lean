module

public import Phi44Eps.Proofs.S20.Kernels.Key
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Phi44Eps.Proofs.S8.Cutoff.Profile

/-!
# The kernels of Lemma 20.5, one by one

On `X ≥ 0` one has `A + D_t = d_t F(u)/F(0)` and `D_t = d_t (F(u) - u^{α/2})/F(0)` with `u = r_t²X` and the profile `F` of e.crit.F (`den_eq`, `symD_eq`). So `f_t`, `k_t` and `d_t⁻¹ f_t (A + D_t)` are multipliers `ann g B t` with tame `g`.

* `abs_diffs_ann_le`: the pointwise bound for `f_t`, `k_t` and the gradient of `k_t`.
* `wsum_FU_le`: part (ii).
* `abs_ker_le`: the bound for `𝒦_{s,t}`. The factor `e^{-2i(t-s)}` comes from `ann_mul_heat`.
* `abs_diffs_cov_le`: the bound for `𝒞_{s,t}` and its gradient, from `D_s - D_0 = ∫₀ˢ α d_σ e^{r_σ²Δ} dσ`. At the level `σ` the factor `e^{-2i(t-σ)}` pays for the change of the weight from `r_σ` to `r_s`.
* `exists_cov_factor`: `𝒞_{s,t} = e^{r_s²Δ} q`; in the integral `e^{r_σ²Δ} = e^{r_s²Δ} e^{(r_σ²-r_s²)Δ}`, and the last factor has the `ℓ¹` norm one.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerKernel

/-- `F(u)/F(0)`. -/
@[expose] noncomputable def profA (ε _Ξ u : ℝ) : ℝ := cutoffProfile ε u * (cutoffProfile ε 0)⁻¹

/-- `(F(u) - u^{α/2})/F(0)`. -/
@[expose] noncomputable def profD (ε _Ξ u : ℝ) : ℝ := (cutoffProfile ε u - u ^ (alphaExp ε / 2)) * (cutoffProfile ε 0)⁻¹

theorem tame_profA : Tame profA := tame_profile.mul tame_profile_zero_inv

theorem tame_profD : Tame profD := (tame_profile.sub tame_rpow).mul tame_profile_zero_inv

theorem symF_eq (B : LowerBlock) (t X : ℝ) : B.symF t X = cutSym B.ε B.Ξ (B.len t ^ 2 * X) := by
  rw [LowerBlock.symF, cutSym, mul_pow, mul_assoc]

theorem symF_eq_ann (B : LowerBlock) (t : ℝ) : B.symF t = ann (fun _ _ _ => 1) B t := by
  funext X
  rw [ann, symF_eq, mul_one]

theorem symF_zero (B : LowerBlock) (t : ℝ) : B.symF t 0 = 0 := by
  rw [symF_eq]
  exact cutSym_eq_zero_of_le (by simp)

variable {B : LowerBlock}

theorem den_eq (hB : Valid B) (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symA X + B.symD t X = B.d t * profA B.ε B.Ξ (B.len t ^ 2 * X) := by
  have h := Cutoff.symbol_eq hB.ε_pos.le hB.ε_le (B.len_pos hB.r_pos t) hX
  have h0 := (Cutoff.cutoffProfile_zero_pos hB.ε_pos.le hB.ε_le).ne'
  rw [LowerBlock.symA, LowerBlock.symD, LowerBlock.α, h, LowerBlock.d, cutMass_eq_mul_cutoffProfile, profA]
  field_simp

theorem symD_eq (hB : Valid B) (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symD t X = B.d t * profD B.ε B.Ξ (B.len t ^ 2 * X) := by
  have hl := B.len_pos hB.r_pos t
  have h := den_eq hB t hX
  have h0 := (Cutoff.cutoffProfile_zero_pos hB.ε_pos.le hB.ε_le).ne'
  have h1 : B.symA X = B.len t ^ (-alphaExp B.ε) * (B.len t ^ 2 * X) ^ (alphaExp B.ε / 2) := by
    rw [LowerBlock.symA, LowerBlock.α, Real.mul_rpow (sq_nonneg _) hX, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← mul_assoc, ← Real.rpow_add hl]
    rw [show -alphaExp B.ε + ((2 : ℕ) : ℝ) * (alphaExp B.ε / 2) = 0 by push_cast; ring, Real.rpow_zero, one_mul]
  have h2 : B.d t * profD B.ε B.Ξ (B.len t ^ 2 * X) = B.d t * profA B.ε B.Ξ (B.len t ^ 2 * X) - B.symA X := by
    rw [h1, LowerBlock.d, cutMass_eq_mul_cutoffProfile, profA, profD]
    field_simp
  rw [h2, ← h]
  ring

theorem symk_eq (hB : Valid B) (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symk t X = ann profD B t X := by
  have hd := (d_pos hB.ε_pos hB.ε_le hB.r_pos t).ne'
  rw [LowerBlock.symk, symD_eq hB t hX, symF_eq, ann, inv_mul_cancel_left₀ hd, mul_comm]

/-- `f_t 𝒰⁰_{s,t}`. -/
theorem symFU_eq (hB : Valid B) (s t : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    B.symF t X * B.symU s t X = Real.exp (-(B.α * (t - s))) * B.d t * (ann profA B t X * B.symG s X) := by
  rw [LowerBlock.symU, den_eq hB t hX, symF_eq, ann]
  ring

/-! ### Part (i) -/

/-- Multipliers with the support of `f_t` have kernels of the size `Ξ^C r_t⁻³` that decay at the length `r_t`. -/
theorem abs_diffs_ann_le {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (k M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ t, 1 ≤ B.len t → B.len t ≤ B.N →
    ∀ dirs : List (Fin 3), dirs.length = k → ∀ x, |diffs dirs (B.op (ann g B t)) x| ≤ B.Ξ ^ C * (B.len t ^ (3 + k))⁻¹ * (wt (B.len t) x ^ M)⁻¹ := by
  have hg' : Tame fun ε Ξ u => g ε Ξ u * Real.exp u := hg.mul (tame_id.exp (K := 3) fun _ _ _ _ _ u hu => hu.2.le)
  obtain ⟨C₁, hC₁, h₁⟩ := wsum_ann_le hg' M
  obtain ⟨K, hK, h₂⟩ := heatPower_le 0 k M
  obtain ⟨C, hC, h₃⟩ := absorb K C₁ hC₁
  refine ⟨C, hC, fun B hB t ht htN dirs hd x => ?_⟩
  have hl := B.len_pos hB.r_pos t
  have he : B.op (ann g B t) = B.op fun X => ann (fun ε Ξ u => g ε Ξ u * Real.exp u) B t X * heatPow B 0 t X := op_congr B fun X _ => by
    have h : Real.exp (B.len t ^ 2 * X) * Real.exp (-(B.len t ^ 2 * X)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [ann, ann, heatPow, pow_zero, one_mul]
    linear_combination -(cutSym B.ε B.Ξ (B.len t ^ 2 * X) * g B.ε B.Ξ (B.len t ^ 2 * X)) * h
  rw [he]
  refine (abs_diffs_op_mul_le B hl M _ _ dirs (h₂ B.N (B.len t) ht htN dirs hd) x).trans ?_
  have hw := wt_pos hl x
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (h₁ B hB t ht htN) hK.le).trans (h₃ _ hB.two_le)

/-! ### Part (ii) -/

/-- `wsum_ann_gauss_le` with the factor `d_t`. -/
theorem wsum_ann_gauss_le' {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ s t, s ≤ t → 1 ≤ B.len t → B.len s ≤ B.N →
    ∀ r, B.len t ≤ r → wsum r M (B.op fun X => B.d t * (ann g B t X * B.symG s X)) ≤ B.Ξ ^ C := by
  obtain ⟨C, hC, h⟩ := wsum_ann_gauss_le hg M
  refine ⟨C, hC, fun B hB s t hst ht hsN r hr => ?_⟩
  have hd := d_pos hB.ε_pos hB.ε_le hB.r_pos t
  refine (wsum_anti (B.len_pos hB.r_pos t) hr M _).trans ?_
  rw [op_const_mul, wsum_const_mul, abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left (h B hB s t hst ht hsN) hd.le).trans_eq ?_
  rw [mul_left_comm, mul_inv_cancel₀ hd.ne', mul_one]

theorem wsum_FU_le (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ s t, s ≤ t → 1 ≤ B.len t → B.len s ≤ B.N →
    wsum (B.len s) M (B.op (B.symF t * B.symU s t)) ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) := by
  obtain ⟨C, hC, h⟩ := wsum_ann_gauss_le' tame_profA M
  refine ⟨C, hC, fun B hB s t hst ht hsN => ?_⟩
  have he : B.op (B.symF t * B.symU s t) = B.op fun X => Real.exp (-(B.α * (t - s))) * (B.d t * (ann profA B t X * B.symG s X)) :=
    op_congr B fun X hX => by rw [Pi.mul_apply, symFU_eq hB s t hX, mul_assoc]
  rw [he, op_const_mul, wsum_const_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h B hB s t hst ht hsN _ (len_anti hB.r_pos hst)) (Real.exp_pos _).le

/-! ### Part (iii) -/

theorem abs_ker_le (M j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ s t, s ≤ t → 1 ≤ B.len t → B.len s ≤ B.N →
    ∀ x, |B.op (B.symKer s t) x| ≤ B.Ξ ^ C * Real.exp (-(j * (t - s))) * (B.len s ^ 3)⁻¹ * (wt (B.len s) x ^ M)⁻¹ := by
  obtain ⟨C₁, hC₁, h₁⟩ := wsum_ann_gauss_le' (tame_divPow tame_profA j) M
  obtain ⟨K, hK, h₂⟩ := heatPower_le j 0 M
  obtain ⟨C, hC, h₃⟩ := absorb K C₁ hC₁
  refine ⟨C, hC, fun B hB s t hst ht hsN x => ?_⟩
  obtain ⟨hα, _⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hl := B.len_pos hB.r_pos s
  have hts := len_anti hB.r_pos hst
  have hw := wt_pos hl x
  have hΞ : 0 ≤ B.Ξ ^ C₁ := Real.rpow_nonneg (by linarith [hB.two_le]) _
  set c : ℝ := Real.exp (-(B.α * (t - s))) * Real.exp (-(2 * j * (t - s))) with hc
  have he : B.op (B.symKer s t) = fun x => c * B.op (fun X => B.d t * (ann (divPow profA j) B t X * B.symG s X) * heatPow B j s X) x := by
    rw [← op_const_mul]
    refine op_congr B fun X hX => ?_
    rw [LowerBlock.symKer, symFU_eq hB s t hX, hc]
    linear_combination Real.exp (-(B.α * (t - s))) * B.d t * B.symG s X * ann_mul_heat profA B hB.r_pos s t j hX
  have h4 := abs_diffs_op_mul_le B hl M (fun X => B.d t * (ann (divPow profA j) B t X * B.symG s X)) (heatPow B j s) []
    (h₂ B.N (B.len s) (ht.trans hts) hsN [] rfl) x
  rw [diffs_nil, add_zero] at h4
  have hc0 : 0 < c := by positivity
  have hcj : c ≤ Real.exp (-(j * (t - s))) := by
    rw [hc, ← Real.exp_add, Real.exp_le_exp]
    have h5 : 0 ≤ t - s := sub_nonneg.mpr hst
    have h6 : 0 ≤ (j : ℝ) * (t - s) := mul_nonneg (Nat.cast_nonneg j) h5
    nlinarith
  rw [he]
  dsimp only
  rw [abs_mul, abs_of_pos hc0]
  calc _ ≤ Real.exp (-(j * (t - s))) * (B.Ξ ^ C₁ * (K * (B.len s ^ 3)⁻¹) * (wt (B.len s) x ^ M)⁻¹) := by
        refine mul_le_mul hcj (h4.trans ?_) (abs_nonneg _) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₁ B hB s t hst ht hsN _ hts) (by positivity)) (by positivity)
    _ = K * B.Ξ ^ C₁ * (Real.exp (-(j * (t - s))) * (B.len s ^ 3)⁻¹ * (wt (B.len s) x ^ M)⁻¹) := by ring
    _ ≤ B.Ξ ^ C * (Real.exp (-(j * (t - s))) * (B.len s ^ 3)⁻¹ * (wt (B.len s) x ^ M)⁻¹) :=
        mul_le_mul_of_nonneg_right (h₃ _ hB.two_le) (by positivity)
    _ = _ := by ring

theorem symCov_eq (hB : Valid B) (s t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symCov s t X = ann profA B t X * B.symG 0 X * (B.symD s X - B.symD 0 X) := by
  have hd := (d_pos hB.ε_pos hB.ε_le hB.r_pos t).ne'
  rw [LowerBlock.symCov, den_eq hB t hX, symF_eq, ann]
  field_simp

theorem hasDerivAt_symCov (hB : Valid B) (t σ : ℝ) (i : ℕ) {X : ℝ} (hX : 0 ≤ X) : HasDerivAt (fun σ => B.symCov σ t X)
    (B.α * B.d σ * (B.d t)⁻¹ * Real.exp (-(2 * i * (t - σ))) * (B.d t * (ann (divPow profA i) B t X * B.symG 0 X) * heatPow B i σ X)) σ := by
  have h1 : (fun σ => B.symCov σ t X) = fun σ => ann profA B t X * B.symG 0 X * (B.symD σ X - B.symD 0 X) := funext fun σ => symCov_eq hB σ t hX
  rw [h1]
  refine (((hasDerivAt_symD hB.ε_pos hB.ε_le hB.r_pos σ hX).sub_const _).const_mul _).congr_deriv ?_
  have hd := mul_inv_cancel₀ (d_pos hB.ε_pos hB.ε_le hB.r_pos t).ne'
  have h2 := ann_mul_heat profA B hB.r_pos σ t i hX
  linear_combination (B.symG 0 X * B.α * B.d σ) * h2 -
    (B.α * B.d σ * Real.exp (-(2 * i * (t - σ))) * ann (divPow profA i) B t X * B.symG 0 X * heatPow B i σ X) * hd

/-- `d_σ/d_t`. -/
theorem d_mul_inv (hB : Valid B) (σ t : ℝ) : B.d σ * (B.d t)⁻¹ = Real.exp (-(B.α * (t - σ))) := by
  rw [d_eq_mul hB.r_pos σ t, mul_right_comm, mul_inv_cancel₀ (d_pos hB.ε_pos hB.ε_le hB.r_pos t).ne', one_mul]

theorem abs_diffs_cov_le (k M j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ s t, 0 ≤ s → s ≤ t → 1 ≤ B.len t → B.len 0 ≤ B.N →
    ∀ dirs : List (Fin 3), dirs.length = k → ∀ x,
      |diffs dirs (B.op (B.symCov s t)) x| ≤ B.Ξ ^ C * Real.exp (-(j * (t - s))) * (B.len s ^ (3 + k))⁻¹ * (wt (B.len s) x ^ M)⁻¹ := by
  set i : ℕ := M + j + 1 with hi
  obtain ⟨C₁, hC₁, h₁⟩ := wsum_ann_gauss_le' (tame_divPow tame_profA i) M
  obtain ⟨K, hK, h₂⟩ := heatPower_le i k M
  obtain ⟨C, hC, h₃⟩ := absorb (2 * K) C₁ hC₁
  refine ⟨C, hC, fun B hB s t hs hst ht h0N dirs hd x => ?_⟩
  obtain ⟨hα, hα1⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hr := hB.r_pos
  have hl := B.len_pos hr s
  have hw := wt_pos hl x
  have hΞ : 0 ≤ B.Ξ ^ C₁ := Real.rpow_nonneg (by linarith [hB.two_le]) _
  set W : ℝ := (B.len s ^ (3 + k))⁻¹ * (wt (B.len s) x ^ M)⁻¹ with hW
  have hW0 : 0 < W := by positivity
  set L : ℝ := 2 * K * B.Ξ ^ C₁ * Real.exp (-(j * (t - s))) * W with hL
  have hL0 : 0 ≤ L := by positivity
  set T : ℝ → B.Fld := fun σ => B.op fun X => B.d t * (ann (divPow profA i) B t X * B.symG 0 X) * heatPow B i σ X with hT
  set c : ℝ → ℝ := fun σ => B.α * B.d σ * (B.d t)⁻¹ * Real.exp (-(2 * i * (t - σ))) with hc
  have hderiv (σ : ℝ) : HasDerivAt (fun σ => diffs dirs (B.op (B.symCov σ t)) x) (c σ * diffs dirs (T σ) x) σ := by
    have h := hasDerivAt_diffs (f := fun σ => B.op (B.symCov σ t)) (f' := fun x => c σ * T σ x) (t := σ) (fun y => by
      refine (hasDerivAt_torusLaplaceKernel (fun X hX => hasDerivAt_symCov hB t σ i hX) y).congr_deriv ?_
      exact congrFun (op_const_mul B (c σ) _) y) dirs x
    rwa [diffs_const_mul] at h
  have hbound (σ : ℝ) (hσ : σ ∈ Set.Icc 0 s) : |c σ * diffs dirs (T σ) x| ≤ L * Real.exp (-(s - σ)) := by
    have hσt : σ ≤ t := hσ.2.trans hst
    have hσl := B.len_pos hr σ
    have hwσ := wt_pos hσl x
    have hsσ := len_anti hr hσ.2
    have hσN : B.len σ ≤ B.N := (len_anti hr hσ.1).trans h0N
    have h5 := abs_diffs_op_mul_le B hσl M (fun X => B.d t * (ann (divPow profA i) B t X * B.symG 0 X)) (heatPow B i σ) dirs
      (h₂ B.N (B.len σ) (ht.trans (len_anti hr hσt)) hσN dirs hd) x
    have h6 := h₁ B hB 0 t (hs.trans hst) ht h0N _ (len_anti hr hσt)
    have hcσ : c σ = B.α * Real.exp (-(B.α * (t - σ))) * Real.exp (-(2 * i * (t - σ))) := by
      simp only [hc]
      rw [mul_assoc B.α, d_mul_inv hB σ t]
    have hc0 : 0 < c σ := by
      rw [hcσ]
      have : 0 < B.α := by linarith
      positivity
    have h7 : (wt (B.len σ) x ^ M)⁻¹ ≤ Real.exp (M * (s - σ)) * (wt (B.len s) x ^ M)⁻¹ := by
      have h8 := pow_le_pow_left₀ hw.le (wt_le_mul hl hsσ x) M
      have h9 : B.len σ / B.len s = Real.exp (s - σ) := by rw [len_eq_mul B σ s, mul_div_cancel_left₀ _ hl.ne']
      rw [h9, mul_pow, ← Real.exp_nat_mul] at h8
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm]
      exact h8
    have h8 : (B.len σ ^ (3 + k))⁻¹ ≤ (B.len s ^ (3 + k))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hl.le hsσ _)
    have h9 : c σ * Real.exp (M * (s - σ)) ≤ 2 * (Real.exp (-(j * (t - s))) * Real.exp (-(s - σ))) := by
      rw [hcσ, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le zero_le_two
      have a1 : 0 ≤ t - s := sub_nonneg.mpr hst
      have a2 : 0 ≤ s - σ := sub_nonneg.mpr hσ.2
      have a3 : t - σ = (t - s) + (s - σ) := by ring
      have a4 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have a5 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have b1 := mul_nonneg a4 a1
      have b2 := mul_nonneg a4 a2
      have b3 := mul_nonneg a5 a1
      have b4 := mul_nonneg a5 a2
      have b5 : 0 ≤ B.α * (t - σ) := mul_nonneg (by linarith) (by linarith)
      rw [hi]
      push_cast
      rw [a3] at b5 ⊢
      linarith
    rw [abs_mul, abs_of_pos hc0]
    calc _ ≤ c σ * (B.Ξ ^ C₁ * (K * (B.len s ^ (3 + k))⁻¹) * (Real.exp (M * (s - σ)) * (wt (B.len s) x ^ M)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) hc0.le
          gcongr
      _ = K * B.Ξ ^ C₁ * W * (c σ * Real.exp (M * (s - σ))) := by rw [hW]; ring
      _ ≤ K * B.Ξ ^ C₁ * W * (2 * (Real.exp (-(j * (t - s))) * Real.exp (-(s - σ)))) := mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = _ := by rw [hL]; ring
  have hint := abs_sub_le_of_deriv (B := fun σ => L * Real.exp (-(s - σ))) (B' := fun σ => L * Real.exp (-(s - σ))) hs (fun σ _ => hderiv σ) (fun σ _ => by
    have h2 : HasDerivAt (fun σ => -(s - σ)) 1 σ := ((hasDerivAt_id σ).sub_const s).congr_of_eventuallyEq (.of_forall fun x => by simp)
    simpa using h2.exp.const_mul L) hbound
  have hzero : diffs dirs (B.op (B.symCov 0 t)) x = 0 := by
    have h : B.op (B.symCov 0 t) = fun y => 0 * B.op (B.symCov 0 t) y := by
      rw [← op_const_mul]
      exact op_congr B fun X hX => by rw [symCov_eq hB 0 t hX, sub_self, mul_zero, zero_mul]
    rw [h, diffs_const_mul]
    exact zero_mul _
  rw [hzero, sub_zero, sub_self, neg_zero, Real.exp_zero, mul_one] at hint
  refine hint.trans ((sub_le_self _ (by positivity)).trans ?_)
  calc L = 2 * K * B.Ξ ^ C₁ * (Real.exp (-(j * (t - s))) * W) := by rw [hL]; ring
    _ ≤ B.Ξ ^ C * (Real.exp (-(j * (t - s))) * W) := mul_le_mul_of_nonneg_right (h₃ _ hB.two_le) (by positivity)
    _ = _ := by rw [hW]; ring

/-- The kernel of `e^{τΔ}`, `τ ≥ 0`, has the `ℓ¹` norm one. -/
private theorem wsum_heat_zero (B : LowerBlock) {r τ : ℝ} (hτ : 0 ≤ τ) : wsum r 0 (B.op fun X => Real.exp (-(τ * X))) = 1 := by
  have h : B.op (fun X => Real.exp (-(τ * X))) = torusHeatKernel B.N τ := by
    have h1 := torusHeat_eq (N := B.N) (√τ)
    rwa [Real.sq_sqrt hτ] at h1
  rw [h, wsum, ← Kernels.sum_torusHeatKernel B.N τ]
  exact sum_congr rfl fun x _ => by rw [pow_zero, mul_one, abs_of_nonneg (Kernels.torusHeatKernel_nonneg _ hτ x)]

/-- `𝒞_{s,t} = e^{r_s²Δ} q` with `|q|₁ ≤ Ξ^C`. -/
theorem exists_cov_factor : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ s t, 0 ≤ s → s ≤ t → 1 ≤ B.len t → B.len 0 ≤ B.N →
    ∃ Q : ℝ → ℝ, wsum (B.len t) 0 (B.op Q) ≤ B.Ξ ^ C ∧ ∀ X, 0 ≤ X → B.symCov s t X = B.symHeat s X * Q X := by
  obtain ⟨C, hC, h₁⟩ := wsum_ann_gauss_le' tame_profA 0
  refine ⟨C, hC, fun B hB s t hs hst ht h0N => ?_⟩
  obtain ⟨hα, hα1⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hr := hB.r_pos
  have hl := B.len_pos hr t
  have hΞ : 0 ≤ B.Ξ ^ C := Real.rpow_nonneg (by linarith [hB.two_le]) _
  set Q : ℝ → ℝ → ℝ := fun σ X => ann profA B t X * B.symG 0 X * Real.exp (B.len s ^ 2 * X) * (B.symD σ X - B.symD 0 X) with hQ
  refine ⟨Q s, ?_, fun X hX => ?_⟩
  swap
  · have h : Real.exp (-(B.len s ^ 2 * X)) * Real.exp (B.len s ^ 2 * X) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [hQ]
    rw [symCov_eq hB s t hX, LowerBlock.symHeat]
    linear_combination -(ann profA B t X * B.symG 0 X * (B.symD s X - B.symD 0 X)) * h
  set S : ℝ → ℝ := fun X => B.d t * (ann profA B t X * B.symG 0 X) with hS
  have hderiv (σ : ℝ) (x : TorusSite B.N) : HasDerivAt (fun σ => B.op (Q σ) x)
      (B.α * Real.exp (-(B.α * (t - σ))) * B.op (fun X => S X * Real.exp (-((B.len σ ^ 2 - B.len s ^ 2) * X))) x) σ := by
    refine (hasDerivAt_torusLaplaceKernel (fun X hX => ((hasDerivAt_symD hB.ε_pos hB.ε_le hr σ hX).sub_const (B.symD 0 X)).const_mul
      (ann profA B t X * B.symG 0 X * Real.exp (B.len s ^ 2 * X))) x).congr_deriv ?_
    refine Eq.trans ?_ (congrFun (op_const_mul B (B.α * Real.exp (-(B.α * (t - σ)))) _) x)
    refine congrFun (op_congr B fun X _ => ?_) x
    have h2 : Real.exp (-((B.len σ ^ 2 - B.len s ^ 2) * X)) = Real.exp (B.len s ^ 2 * X) * B.symHeat σ X := by
      rw [LowerBlock.symHeat, ← Real.exp_add]
      congr 1
      ring
    have hd := mul_inv_cancel₀ (d_pos hB.ε_pos hB.ε_le hr t).ne'
    simp only [hS]
    rw [h2, ← d_mul_inv hB σ t]
    linear_combination -(ann profA B t X * B.symG 0 X * Real.exp (B.len s ^ 2 * X) * B.α * B.d σ * B.symHeat σ X) * hd
  have hbound (σ : ℝ) (hσ : σ ∈ Set.Icc 0 s) : wsum (B.len t) 0 (fun x => B.α * Real.exp (-(B.α * (t - σ))) *
      B.op (fun X => S X * Real.exp (-((B.len σ ^ 2 - B.len s ^ 2) * X))) x) ≤ B.Ξ ^ C * (Real.exp (-(B.α * (t - σ))) * B.α) := by
    have h3 : 0 ≤ B.len σ ^ 2 - B.len s ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (B.len_pos hr s).le (len_anti hr hσ.2) 2)
    have h4 := (wsum_op_mul_le B hl 0 S fun X => Real.exp (-((B.len σ ^ 2 - B.len s ^ 2) * X))).trans_eq (by rw [wsum_heat_zero B h3, mul_one])
    have hc : 0 < B.α * Real.exp (-(B.α * (t - σ))) := mul_pos (by linarith) (Real.exp_pos _)
    rw [wsum_const_mul, abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left (h4.trans (h₁ B hB 0 t (hs.trans hst) ht h0N _ le_rfl)) hc.le).trans_eq ?_
    ring
  have hint := wsum_sub_le_of_deriv hl 0 (B := fun σ => B.Ξ ^ C * Real.exp (-(B.α * (t - σ)))) (B' := fun σ => B.Ξ ^ C * (Real.exp (-(B.α * (t - σ))) * B.α)) hs
    (fun σ _ x => hderiv σ x) (fun σ _ => by
      have h2 : HasDerivAt (fun σ => -(B.α * (t - σ))) B.α σ :=
        ((((hasDerivAt_id σ).sub_const t).const_mul B.α).congr_deriv (mul_one _)).congr_of_eventuallyEq (.of_forall fun x => by simp only [id]; ring)
      exact h2.exp.const_mul _) hbound
  have hzero : B.op (Q 0) = fun _ => 0 := by
    have h : B.op (Q 0) = B.op fun X => 0 * Q 0 X := op_congr B fun X _ => by simp only [hQ, sub_self, mul_zero]
    rw [h, op_const_mul]
    exact funext fun x => zero_mul _
  simp only [hzero, sub_zero] at hint
  refine hint.trans ((sub_le_self _ (by positivity)).trans ?_)
  refine mul_le_of_le_one_right hΞ (Real.exp_le_one_iff.mpr ?_)
  have : 0 ≤ B.α * (t - s) := mul_nonneg (by linarith) (sub_nonneg.mpr hst)
  linarith

/-! ### The supports -/

/-- `f_t f_s = 0` if `t - s > log(2Ξ)`. -/
theorem symF_mul_eq_zero (hB : Valid B) {s t : ℝ} (h : Real.log (2 * B.Ξ) < t - s) {X : ℝ} (hX : 0 ≤ X) : B.symF t X * B.symF s X = 0 := by
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  rw [symF_eq, symF_eq]
  by_cases h1 : B.Ξ ^ 3 * (B.len t ^ 2 * X) ≤ 1
  · rw [cutSym_eq_zero_of_le h1, zero_mul]
  push Not at h1
  have h2 : 2 * B.Ξ < Real.exp (t - s) := (Real.log_lt_iff_lt_exp (by positivity)).mp h
  have h3 : B.len s ^ 2 * X = Real.exp (t - s) ^ 2 * (B.len t ^ 2 * X) := by
    rw [len_eq_mul B s t]
    ring
  have h4 : (2 * B.Ξ) ^ 2 * (B.len t ^ 2 * X) ≤ B.len s ^ 2 * X := by
    rw [h3]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2.le 2) (by positivity)
  have h5 : 2 ≤ B.Ξ * (B.len s ^ 2 * X) := by
    have h6 := mul_le_mul_of_nonneg_left h4 hΞ.le
    have h7 : B.Ξ * ((2 * B.Ξ) ^ 2 * (B.len t ^ 2 * X)) = 4 * (B.Ξ ^ 3 * (B.len t ^ 2 * X)) := by ring
    linarith
  have h8 : cutSym B.ε B.Ξ (B.len s ^ 2 * X) = 0 := by
    have h9 : bump (B.Ξ ^ 2 * (B.len s ^ 2 * X) / B.Ξ) = 0 := bump_of_two_le (h5.trans_eq (by field_simp))
    rw [cutSym, cubicProfile, h9, mul_zero]
  rw [h8, mul_zero]

end Phi44Eps.Proofs.LowerKernel
