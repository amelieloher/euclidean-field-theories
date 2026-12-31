module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Weight
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The free propagator

The target is `freePropagator` (`paper/phi44eps.tex`, e.lower.U0 and line 8819). The symbol is `𝒰⁰_{s,t} = e^{-α(t-s)} e^{J_t}` with `J_t = log((A+D_t)/(A+D_s))`, and
`∂_t J_t = α P_t`, where `P_t = e^{r_t²Δ} d_t G_t⁰` has a nonnegative kernel with the sum one. So the kernel of `J_t` is nonnegative, and that of its exponential too (`exp_kernel`). At the
length `r_s` the weighted sum of `P_t` is at most `1 + C r_t/r_s = 1 + C e^{-(t-s)}`, since only the part of the weight beyond `1` sees the kernel. So the weighted sum of `J_t` is at most
`α(t-s) + αC`, and that of `𝒰⁰_{s,t}` is at most `e^{αC}`, uniformly in `t - s`.
-/

public section

open Finset

namespace Phi44Eps.Proofs

namespace LowerKernel

private theorem wsum_one {N : ℕ} [NeZero N] (r : ℝ) (M : ℕ) : wsum r M (torusLaplaceKernel N fun _ => 1) = 1 := by
  rw [wsum, sum_eq_single 0 (fun x _ hx => by rw [torusLaplaceKernel_one, ite_eq_right hx, abs_zero, zero_mul]) (fun h => absurd (mem_univ _) h),
    torusLaplaceKernel_one]
  simp [wt, torusNorm_zero]

private theorem pow_kernel (B : LowerBlock) {J : ℝ → ℝ} (h0 : ∀ x, 0 ≤ B.op J x) {r : ℝ} (hr : 0 < r) (M n : ℕ) :
    (∀ x, 0 ≤ B.op (fun X => J X ^ n) x) ∧ wsum r M (B.op fun X => J X ^ n) ≤ wsum r M (B.op J) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun x => ?_, (wsum_one r M).le⟩
    rw [LowerBlock.op, torusLaplaceKernel_one]
    split_ifs <;> simp
  | succ n ih =>
    simp only [pow_succ]
    exact ⟨op_mul_nonneg B ih.1 h0, (wsum_op_mul_le B hr M _ _).trans (mul_le_mul_of_nonneg_right ih.2 (wsum_nonneg hr M _))⟩

/-- The exponential of an operator with a nonnegative kernel. -/
private theorem exp_kernel (B : LowerBlock) {J : ℝ → ℝ} (h0 : ∀ x, 0 ≤ B.op J x) {r : ℝ} (hr : 0 < r) (M : ℕ) :
    (∀ x, 0 ≤ B.op (fun X => Real.exp (J X)) x) ∧ wsum r M (B.op fun X => Real.exp (J X)) ≤ Real.exp (wsum r M (B.op J)) := by
  have hexp (u : ℝ) : HasSum (fun k : ℕ => u ^ k / k.factorial) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have hs (x : TorusSite B.N) : HasSum (fun n : ℕ => B.op (fun X => J X ^ n) x / n.factorial) (B.op (fun X => Real.exp (J X)) x) := by
    have h := (hasSum_sum fun k (_ : k ∈ (univ : Finset (TorusSite B.N))) =>
      (hexp (J (lapSymbol (torusMomentum k)))).mul_right (Real.cos (momentumDot (torusMomentum k) (torusRep x)))).mul_left ((B.N : ℝ)⁻¹ ^ 3)
    refine h.congr_fun fun n => ?_
    simp only [LowerBlock.op, torusLaplaceKernel, mul_div_assoc, sum_div, div_mul_eq_mul_div]
  have hpos (x : TorusSite B.N) : 0 ≤ B.op (fun X => Real.exp (J X)) x :=
    (hs x).nonneg fun n => div_nonneg ((pow_kernel B h0 hr M n).1 x) (Nat.cast_nonneg _)
  refine ⟨hpos, ?_⟩
  have h1 : HasSum (fun n : ℕ => wsum r M (B.op fun X => J X ^ n) / n.factorial) (wsum r M (B.op fun X => Real.exp (J X))) := by
    have h := hasSum_sum fun x (_ : x ∈ (univ : Finset (TorusSite B.N))) => (hs x).mul_right (wt r x ^ M)
    have he : wsum r M (B.op fun X => Real.exp (J X)) = ∑ x, B.op (fun X => Real.exp (J X)) x * wt r x ^ M := by
      simp only [wsum, abs_of_nonneg (hpos _)]
    rw [he]
    refine h.congr_fun fun n => ?_
    simp only [wsum, abs_of_nonneg ((pow_kernel B h0 hr M n).1 _), sum_div, div_mul_eq_mul_div]
  exact hasSum_le (fun n => div_le_div_of_nonneg_right (pow_kernel B h0 hr M n).2 (Nat.cast_nonneg _)) h1 (hexp _)

/-- Only the part of the weight beyond `1` sees a kernel with a shorter length. -/
private theorem pow_wt_le {N : ℕ} {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ ≤ r) (M : ℕ) (x : TorusSite N) : wt r x ^ M ≤ 1 + ρ / r * wt ρ x ^ M := by
  have hr : 0 < r := hρ.trans_le h
  have hδ : 0 ≤ ρ / r := by positivity
  have hδ1 : ρ / r ≤ 1 := (div_le_one hr).mpr h
  have he : wt r x = (1 - ρ / r) • (1 : ℝ) + (ρ / r) • wt ρ x := by
    simp only [wt, smul_eq_mul]
    field_simp
    ring
  have hc := (convexOn_pow M).2 (x := (1 : ℝ)) (y := wt ρ x) zero_le_one (wt_pos hρ x).le (sub_nonneg.mpr hδ1) hδ (sub_add_cancel _ _)
  rw [← he] at hc
  refine hc.trans ?_
  simp only [smul_eq_mul, one_pow, mul_one]
  linarith

private theorem free_bounds (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ s t : ℝ, s ≤ t → 1 ≤ B.len t →
    (∀ x, 0 ≤ B.op (B.symU s t) x) ∧ wsum (B.len s) M (B.op (B.symU s t)) ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := symG_moments M
  obtain ⟨C₂, hC₂, h₂⟩ := symHeat_moments M
  refine ⟨Real.exp (2 * (C₁ * C₂)), Real.exp_pos _, fun B hε hε1 hr s t hst ht => ?_⟩
  obtain ⟨hα, hα1⟩ := alpha_bounds hε hε1
  have hs0 := B.len_pos hr s
  set P : ℝ → ℝ → ℝ := fun τ X => B.symHeat τ X * (B.d τ * B.symG τ X) with hP
  have hlen (τ : ℝ) (hτ : τ ∈ Set.Icc s t) : 1 ≤ B.len τ := ht.trans (len_anti hr hτ.2)
  have hP0 (τ : ℝ) (hτ : τ ∈ Set.Icc s t) (x : TorusSite B.N) : 0 ≤ B.op (P τ) x := by
    refine op_mul_nonneg B (h₂ B τ (hlen τ hτ)).1 (fun x => ?_) x
    rw [op_const_mul]
    exact mul_nonneg (d_pos hε hε1 hr τ).le ((h₁ B hε hε1 τ (hlen τ hτ)).1 x)
  have hP1 (τ : ℝ) (hτ : τ ∈ Set.Icc s t) : wsum (B.len s) M (B.op (P τ)) ≤ 1 + C₁ * C₂ * Real.exp (-(τ - s)) := by
    have hτ0 := B.len_pos hr τ
    have hd := d_pos hε hε1 hr τ
    have h3 : wsum (B.len τ) M (B.op (P τ)) ≤ C₁ * C₂ := by
      refine (wsum_op_mul_le B hτ0 M _ _).trans ?_
      rw [op_const_mul, wsum_const_mul, abs_of_pos hd]
      calc _ ≤ C₂ * (B.d τ * (C₁ * (B.d τ)⁻¹)) :=
            mul_le_mul (h₂ B τ (hlen τ hτ)).2 (mul_le_mul_of_nonneg_left (h₁ B hε hε1 τ (hlen τ hτ)).2 hd.le)
              (mul_nonneg hd.le (wsum_nonneg hτ0 M _)) hC₂.le
        _ = _ := by field_simp
    have h4 : ∑ x, B.op (P τ) x = 1 := by
      rw [LowerBlock.op, sum_torusLaplaceKernel]
      simp only [hP, d_mul_symG_zero hε hε1 hr, mul_one]
      simp [LowerBlock.symHeat]
    have h5 : B.len τ / B.len s = Real.exp (-(τ - s)) := by
      rw [len_eq_mul B τ s, mul_div_cancel_left₀ _ hs0.ne', neg_sub]
    calc _ ≤ ∑ x, |B.op (P τ) x| * (1 + B.len τ / B.len s * wt (B.len τ) x ^ M) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pow_wt_le hτ0 (len_anti hr hτ.1) M x) (abs_nonneg _)
      _ = ∑ x, B.op (P τ) x + B.len τ / B.len s * wsum (B.len τ) M (B.op (P τ)) := by
          rw [wsum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [abs_of_nonneg (hP0 τ hτ x)]
          ring
      _ ≤ _ := by
          rw [h4, h5, mul_comm (C₁ * C₂)]
          gcongr
  set J : ℝ → ℝ → ℝ := fun τ X => Real.log ((B.symA X + B.symD τ X) * B.symG s X) with hJ
  have hG (X : ℝ) (hX : 0 ≤ X) : 0 < B.symG s X := inv_pos.mpr (den_pos hε hε1 hr s hX)
  have hJd (τ : ℝ) (X : ℝ) (hX : 0 ≤ X) : HasDerivAt (fun τ => J τ X) (B.α * P τ X) τ := by
    have h3 := ((hasDerivAt_symD hε hε1 hr τ hX).const_add (B.symA X)).mul_const (B.symG s X)
    have h4 := (den_pos hε hε1 hr τ hX).ne'
    have h5 := (hG X hX).ne'
    refine (h3.log (mul_ne_zero h4 h5)).congr_deriv ?_
    simp only [hP]
    rw [mul_div_mul_right _ _ h5, LowerBlock.symG, div_eq_mul_inv]
    ring
  have hJd' (τ : ℝ) (x : TorusSite B.N) : HasDerivAt (fun τ => B.op (J τ) x) (B.α * B.op (P τ) x) τ := by
    refine (hasDerivAt_torusLaplaceKernel (fun X hX => hJd τ X hX) x).congr_deriv ?_
    exact torusLaplaceKernel_const_mul _ _ _
  have hJs (x : TorusSite B.N) : B.op (J s) x = 0 := by
    have h : B.op (J s) = B.op fun X => 0 * 1 := op_congr B fun X hX => by
      simp only [hJ]
      rw [mul_comm, symG_mul_den hε hε1 hr s hX, Real.log_one, zero_mul]
    rw [h, op_const_mul]
    exact zero_mul _
  have hJ0 (x : TorusSite B.N) : 0 ≤ B.op (J t) x := by
    have hm : MonotoneOn (fun τ => B.op (J τ) x) (Set.Icc s t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s t) (fun τ _ => (hJd' τ x).continuousAt.continuousWithinAt)
        (fun τ _ => (hJd' τ x).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
      rw [(hJd' τ x).deriv]
      exact mul_nonneg (by linarith) (hP0 τ (interior_subset hτ) x)
    have h := hm (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
    simp only [hJs] at h
    exact h
  have hJ1 : wsum (B.len s) M (B.op (J t)) ≤ B.α * (t - s) + 2 * (C₁ * C₂) := by
    have hK : 0 < C₁ * C₂ := by positivity
    have h := wsum_sub_le_of_deriv hs0 M (f := fun τ => B.op (J τ)) (f' := fun τ x => B.α * B.op (P τ) x)
      (B := fun τ => B.α * τ - B.α * (C₁ * C₂) * Real.exp (-(τ - s))) (B' := fun τ => B.α * (1 + C₁ * C₂ * Real.exp (-(τ - s)))) hst
      (fun τ _ x => hJd' τ x) (fun τ _ => by
        have h1 : HasDerivAt (fun τ => Real.exp (-(τ - s))) (Real.exp (-(τ - s)) * -1) τ := (((hasDerivAt_id τ).sub_const s).neg).exp
        refine (((hasDerivAt_id τ).const_mul B.α).sub (h1.const_mul (B.α * (C₁ * C₂)))).congr_deriv ?_
        ring) fun τ hτ => by
        rw [wsum_const_mul, abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left (hP1 τ hτ) (by linarith)
    simp only [hJs, sub_zero, sub_self, neg_zero, Real.exp_zero, mul_one] at h
    refine h.trans ?_
    have h2 : 0 ≤ B.α * (C₁ * C₂) * Real.exp (-(t - s)) := by positivity
    nlinarith
  have hU : B.op (B.symU s t) = fun x => Real.exp (-(B.α * (t - s))) * B.op (fun X => Real.exp (J t X)) x := by
    rw [← op_const_mul]
    refine op_congr B fun X hX => ?_
    simp only [hJ]
    rw [Real.exp_log (mul_pos (den_pos hε hε1 hr t hX) (hG X hX)), LowerBlock.symU, mul_assoc]
  obtain ⟨h6, h7⟩ := exp_kernel B hJ0 hs0 M
  rw [hU]
  refine ⟨fun x => mul_nonneg (Real.exp_pos _).le (h6 x), ?_⟩
  rw [wsum_const_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (h7.trans (Real.exp_le_exp.mpr hJ1)) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end LowerKernel

open LowerKernel

/-- **The free propagator `𝒰⁰_{s,t}`** (`Phi44Eps.FreePropagator.Stmt`, e.lower.U0 and line 8819). -/
theorem freePropagator : Phi44Eps.FreePropagator.Stmt := by
  intro m
  obtain ⟨C, hC, h⟩ := free_bounds m
  obtain ⟨_, _, hG⟩ := symG_moments 0
  obtain ⟨_, _, hK⟩ := symHeat_moments 0
  refine ⟨C, hC, fun B hε hε1 hr s t hst ht => ?_⟩
  obtain ⟨h1, h2⟩ := h B hε hε1 hr s t hst ht
  have hs := B.len_pos hr s
  refine ⟨fun x => hasDerivAt_torusLaplaceKernel (fun X hX => hasDerivAt_symU hε hε1 hr s t hX) x, fun x => ?_,
    fun x => ⟨(hK B t ht).1 x, (hG B hε hε1 t ht).1 x, h1 x⟩, ?_, ?_⟩
  · rw [op_congr B (T := fun _ => 1) fun X hX => symU_self hε hε1 hr s hX]
    exact torusLaplaceKernel_one x
  · rw [LowerBlock.op, sum_torusLaplaceKernel, LowerBlock.symU]
    have h3 := d_mul_symG_zero hε hε1 hr s
    have hα := (alpha_bounds hε hε1).1
    have h4 : B.symA 0 = 0 := Real.zero_rpow (by linarith)
    have h5 : Real.exp (-(B.α * (t - s))) * Real.exp (B.α * (t - s)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h4, zero_add, symD_zero hε hr, d_eq_mul hr t s, show -(B.α * (s - t)) = B.α * (t - s) by ring]
    calc _ = Real.exp (-(B.α * (t - s))) * Real.exp (B.α * (t - s)) * (B.d s * B.symG s 0) := by ring
      _ = 1 := by rw [h3, h5, mul_one]
  · calc _ ≤ ∑ x, B.len s ^ m * (|B.op (B.symU s t) x| * wt (B.len s) x ^ m) := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_of_nonneg (h1 x), mul_left_comm, ← mul_pow, mul_comm (torusNorm x ^ m)]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (torusNorm_nonneg x) ?_ m) (h1 x)
          unfold wt
          rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_one]
          exact le_add_of_nonneg_left hs.le
      _ = B.len s ^ m * wsum (B.len s) m (B.op (B.symU s t)) := by rw [wsum, mul_sum]
      _ ≤ _ := by
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)

end Phi44Eps.Proofs
