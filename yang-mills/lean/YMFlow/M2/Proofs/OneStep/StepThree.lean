module

public import YMFlow.M2.Proofs.OneStep.Floor
public import YMFlow.M2.Proofs.OneStep.PolyForms
public import YMFlow.M2.Proofs.OneStep.Assembly
import YMFlow.Lib.OneStep.XM1

/-!
# p.onestep, Step 3: (e.coefficientchange) is `λ_m` times a function of order `1/2`

09:495-499. With `s = β_m^{-1/2}`: the term with `h = 0` is `-λ_m β_m W_{m+1,0}(exp(sB))`, and by Taylor's formula to the
order three (`actDeriv_taylor`) `β_m W_{m+1,0}(exp(sB)) = ½⟨B, K_{m+1}B⟩ + O(s)`; the term with `h = 1` vanishes; for
`h ≥ 2` the difference of the powers is at most `C |λ_m| β_m^{-1}`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem norm_basis (a : LieIdx N) : ‖lieBasis N a‖ ≤ 1 := ((lieBasis N).orthonormal.1 a).le

/-- `s² = β⁻¹` and `β s³ = s`, for `s = β^{-1/2}`; `0 < s ≤ 1`. -/
theorem s_facts {β : ℝ} (hβ : 1 ≤ β) : 0 < β ^ (-(1 : ℝ) / 2) ∧ β ^ (-(1 : ℝ) / 2) ≤ 1 ∧
    β * (β ^ (-(1 : ℝ) / 2)) ^ 2 = 1 := by
  have h0 : 0 < β := by linarith
  refine ⟨Real.rpow_pos_of_pos h0 _, Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num), ?_⟩
  rw [rpow_neg_half_sq h0, mul_inv_cancel₀ h0.ne']

/-- The conclusion of `actDeriv_taylor`, for given constants. -/
@[expose] def TaylorBd (N n : ℕ) (r C : ℝ) : Prop :=
  ∀ {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj) {s L : ℝ}, 0 ≤ s → 1 ≤ L → s * L < r →
    ∀ {B : Field ℤ (Lie N)}, (∀ e, ‖B e‖ ≤ L) → ∀ {l p : ℕ}, 1 ≤ l → l ≤ p → p ≤ n →
    ∀ (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}, (∀ i, ‖Xs i‖ ≤ 1) →
      |actDeriv W s B es Xs - ∑ d ∈ Finset.range p, s ^ d * TT W.toLocalTerms d B es Xs| ≤
        C * (s ^ p * (L ^ p * kapS W.toLocalTerms n es))

section

variable {r C s L : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {B : Field ℤ (Lie N)} {l : ℕ}

/-- The derivatives of `W(exp(sB))` are of size `L³`. -/
theorem abs_actDeriv_le (hC : 0 ≤ C) (hT : TaylorBd N 3 r C) (W : LocalAction N c Cj) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hL : 1 ≤ L) (hsL : s * L < r) (hB : ∀ e, ‖B e‖ ≤ L) (hl : 1 ≤ l) (hl3 : l ≤ 3) (es : Fin l → Link ℤ)
    {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    |actDeriv W s B es Xs| ≤ (2 + C) * (L ^ 3 * kapS W.toLocalTerms 3 es) := by
  have hact := hT W hs0 hL hsL hB hl hl3 le_rfl es hX
  have h2 := abs_TT_le W.toLocalTerms (d := 2) (n := 3) (by norm_num) hL hB hl es hX
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, TT_zero _ hl, TT_one _ hl hL hB es hX,
    mul_zero, mul_zero, zero_add, zero_add] at hact
  have hk0 : 0 ≤ kapS W.toLocalTerms 3 es := kapS_nonneg _ _ _
  generalize kapS W.toLocalTerms 3 es = κ at *
  generalize TT W.toLocalTerms 2 B es Xs = T2 at *
  have hL0 : 0 ≤ L := by linarith
  have h7 : 0 ≤ L ^ 3 * κ := mul_nonneg (pow_nonneg hL0 _) hk0
  have h6 : L ^ 2 * κ ≤ L ^ 3 * κ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hk0
  have h8 : |s ^ 2 * T2| ≤ 1 * (L ^ 2 * κ) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
    exact mul_le_mul (pow_le_one₀ hs0 hs1) h2 (abs_nonneg _) zero_le_one
  have h1 : C * (s ^ 3 * (L ^ 3 * κ)) ≤ C * (L ^ 3 * κ) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h7 (pow_le_one₀ hs0 hs1)) hC
  have h9 := abs_sub_abs_le_abs_sub (actDeriv W s B es Xs) (s ^ 2 * T2)
  linarith

/-- The term with `h = 0` and the quadratic form. -/
theorem abs_zero_term_le (hT : TaylorBd N 3 r C) (W : LocalAction N c Cj) {Kq : Kern}
    (hK : ∀ e e' X Y, W.hessian e e' X Y = Kq e e' * inner ℝ X Y) {β lam : ℝ} (hβ : 0 < β) (hs0 : 0 ≤ s)
    (hβs : β * s ^ 2 = 1) (hL : 1 ≤ L) (hsL : s * L < r) (hB : ∀ e, ‖B e‖ ≤ L) (hl : 1 ≤ l) (hl3 : l ≤ 3)
    (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    |-lam * β * actDeriv W s B es Xs + lam / 2 * quadDeriv Kq B l es Xs| ≤
      C * |lam| * (s * L ^ 3) * kapS W.toLocalTerms 3 es := by
  have hact := hT W hs0 hL hsL hB hl hl3 le_rfl es hX
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, TT_zero _ hl, TT_one _ hl hL hB es hX,
    mul_zero, mul_zero, zero_add, zero_add, TT_two _ hK hl hL hB es hX] at hact
  generalize quadDeriv Kq B l es Xs = Q at *
  generalize actDeriv W s B es Xs = a0 at *
  generalize kapS W.toLocalTerms 3 es = κ at *
  have e1 : -lam * β * a0 + lam / 2 * Q = -lam * β * (a0 - s ^ 2 * (1 / 2 * Q)) := by
    linear_combination (-lam * (1 / 2 * Q)) * hβs
  rw [e1, abs_mul, abs_mul, abs_neg, abs_of_pos hβ]
  refine (mul_le_mul_of_nonneg_left hact (by positivity)).trans_eq ?_
  linear_combination (|lam| * C * s * (L ^ 3 * κ)) * hβs

end

/-- The difference of the powers is at most `4q |λ| β_m^{-1/2}`, for `h ≥ 1`. -/
theorem abs_pow_diff_le {x y β lam s : ℝ} (hβ : 2 ≤ β) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hβs : β * s ^ 2 = 1)
    (hx : β / 2 ≤ x) (hy : β / 2 ≤ y) (hxy : x - y = -lam * β) {h : ℕ} (hh : 1 ≤ h) (hhq : h ≤ q) :
    |x ^ ((1 : ℝ) - h) - y ^ ((1 : ℝ) - h)| ≤ 4 * q * |lam| * s := by
  have hp := abs_rpow_sub_le hβ hx hy hh
  have hβ0 : 0 < β := by linarith
  rw [hxy, abs_mul, abs_neg, abs_of_pos hβ0] at hp
  refine hp.trans ?_
  have e1 : 4 * (|lam| * β) / β ^ 2 = 4 * |lam| * s ^ 2 := by
    have : s ^ 2 = β⁻¹ := eq_inv_of_mul_eq_one_right hβs
    rw [this]
    field_simp
  have hhq' : (h : ℝ) ≤ q := by exact_mod_cast hhq
  have e2 : s ^ 2 ≤ s := by nlinarith
  rw [e1]
  calc (h : ℝ) * (4 * |lam| * s ^ 2) ≤ q * (4 * |lam| * s) := by gcongr
    _ = _ := by ring

/-- `β' - β_{m+1} = -λ_m β_m`, and `β', β_{m+1} ≥ β_m/2` above the floor. -/
theorem betaP_facts (Fd : PertFlow K q) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ m h, 1 ≤ h → h ≤ q → |Fd.a m h| ≤ A)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (hfl : 2 * (2 * (kappa N * Real.log K.b) + q * A) ≤ F.βs m) :
    betaP (q := q) F Fd.a m - F.βs (m + 1) = -F.lambdaSeq q Fd.a m * F.βs m ∧
      F.βs m / 2 ≤ betaP (q := q) F Fd.a m ∧ F.βs m / 2 ≤ F.βs (m + 1) := by
  have h3β : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hκ := YMFlow.Lib.Laplace.kappa_b_nonneg (K := K)
  have hqA : 0 ≤ (q : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0
  have hb1 := abs_le.1 (abs_betaP_sub_le F hm1.prev (hA m))
  have hb2 := YMFlow.Lib.OneStep.beta_le_succ F hm1
  refine ⟨?_, by linarith, by linarith⟩
  have hne : F.βs m ≠ 0 := by linarith
  rw [lambdaSeq_eq]
  generalize F.βs (m + 1) = y at *
  generalize betaP (q := q) F Fd.a m = x at *
  field_simp
  ring

/-- The pointwise bound of (e.coefficientchange). -/
theorem abs_stepThree_le (Fd : PertFlow K q) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m h, 1 ≤ h → h ≤ q → |Fd.a m h| ≤ A) {r C : ℝ} (hC : 0 ≤ C) (hT : TaylorBd N 3 r C)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (hfl : 2 * (2 * (kappa N * Real.log K.b) + q * A) ≤ F.βs m) {L : ℝ} (hL : 1 ≤ L)
    (hsL : F.βs m ^ (-(1 : ℝ) / 2) * L < r) {B : Field ℤ (Lie N)} (hB : ∀ e, ‖B e‖ ≤ L) {l : ℕ} (hl : 1 ≤ l)
    (hl3 : l ≤ 3) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    |stepThreeDeriv Fd F m B es Xs| ≤ (C + 4 * q * (2 + C)) * |F.lambdaSeq q Fd.a m| *
      (F.βs m ^ (-(1 : ℝ) / 2) * L ^ 3) * ∑ h, kapS (Fd.W (m + 1) h).toLocalTerms 3 es := by
  have h3β : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  obtain ⟨hs0, hs1, hβs⟩ := s_facts (by linarith : 1 ≤ F.βs m)
  obtain ⟨hdiff, hx, hy⟩ := betaP_facts Fd hA0 hA F m hm1 hfl
  have hact := fun h => abs_actDeriv_le hC hT (Fd.W (m + 1) h) hs0.le hs1 hL hsL hB hl hl3 es hX
  have hzero := abs_zero_term_le (lam := F.lambdaSeq q Fd.a m) hT (Fd.W (m + 1) 0)
    (Fd.isFlow.2.2.2.1 (m + 1)).1 (by linarith) hs0.le hβs hL hsL hB hl hl3 es hX
  have hp := fun (h : ℕ) (h1 : 1 ≤ h) (hq : h ≤ q) =>
    abs_pow_diff_le (by linarith : 2 ≤ F.βs m) hs0.le hs1 hβs hx hy hdiff h1 hq
  have hk0 : ∀ h, 0 ≤ kapS (Fd.W (m + 1) h).toLocalTerms 3 es := fun h => kapS_nonneg _ _ _
  unfold stepThreeDeriv
  generalize F.βs m ^ (-(1 : ℝ) / 2) = s at *
  generalize F.lambdaSeq q Fd.a m = lam at *
  generalize betaP (q := q) F Fd.a m = x at *
  generalize F.βs (m + 1) = y at *
  generalize quadDeriv (Kseq K.params (m + 1)) B l es Xs = Q at *
  have hL3 : 0 ≤ L ^ 3 := pow_nonneg (by linarith) _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, sub_zero, Real.rpow_one, Real.rpow_one,
    hdiff]
  have hterm : ∀ i : Fin q, |(x ^ ((1 : ℝ) - (i.succ : ℕ)) - y ^ ((1 : ℝ) - (i.succ : ℕ))) *
      actDeriv (Fd.W (m + 1) i.succ) s B es Xs| ≤
      4 * q * (2 + C) * |lam| * (s * L ^ 3) * kapS (Fd.W (m + 1) i.succ).toLocalTerms 3 es := by
    intro i
    rw [abs_mul]
    refine (mul_le_mul (hp i.succ (by simp) (by simp)) (hact i.succ) (abs_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun i _ => hterm i)
  rw [← Finset.mul_sum] at hsum
  have hS : 0 ≤ ∑ i : Fin q, kapS (Fd.W (m + 1) i.succ).toLocalTerms 3 es := Finset.sum_nonneg fun i _ => hk0 _
  have hκ0 := hk0 0
  generalize ∑ i : Fin q, kapS (Fd.W (m + 1) i.succ).toLocalTerms 3 es = S at *
  generalize kapS (Fd.W (m + 1) 0).toLocalTerms 3 es = κ0 at *
  generalize ∑ i : Fin q, (x ^ ((1 : ℝ) - (i.succ : ℕ)) - y ^ ((1 : ℝ) - (i.succ : ℕ))) *
      actDeriv (Fd.W (m + 1) i.succ) s B es Xs = S1 at *
  have h1 : 0 ≤ 4 * (q : ℝ) * (2 + C) * (|lam| * (s * L ^ 3)) * κ0 := by positivity
  have h2 : 0 ≤ C * (|lam| * (s * L ^ 3)) * S := by positivity
  generalize actDeriv (Fd.W (m + 1) 0) s B es Xs = a0 at *
  rw [add_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add hzero hsum).trans ?_)
  linear_combination h1 + h2

/-- **Step 3** (09:495-499): the norm of (e.coefficientchange) is at most `C |λ_m| β_m^{-1/2+ε}` above a floor. -/
theorem stepThreeBound (Fd : PertFlow K q) : StepThreeBound Fd := by
  intro D hD ε₁ hε₁
  obtain ⟨r, hr, C, hC, hT⟩ := actDeriv_taylor N 3
  obtain ⟨A, hA0, hA⟩ := exists_a_bound Fd
  obtain ⟨β₁, hβ₁⟩ := exists_floor D hr
  obtain ⟨Cl, hCl0, hCl⟩ := log_rpow_le (E := D * 3) (by linarith) hε₁
  have hc : 0 < Fd.c := (Fd.W 0 0).c_pos
  obtain ⟨Cn, hCn0, hCn⟩ := normDOf_le_of_kap (N := N) hc Fd.Cj q 3 (D := D) (by linarith)
  set C1 := C + 4 * q * (2 + C) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨max β₁ (2 * (2 * (kappa N * Real.log K.b) + q * A)), Cn * (C1 * Cl), fun F m hm1 hfl => ?_⟩
  have h3β : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hβ0 : 0 < F.βs m := by linarith
  set L := Real.log (F.βs m) ^ D with hL
  have hL1 : 1 ≤ L := one_le_log_rpow F hm1.prev (by linarith)
  obtain ⟨hs0, hs1, -⟩ := s_facts (by linarith : 1 ≤ F.βs m)
  set s := F.βs m ^ (-(1 : ℝ) / 2) with hs
  have hM : 0 ≤ C1 * |F.lambdaSeq q Fd.a m| * (s * L ^ 3) := by positivity
  refine (hCn (Fd.W (m + 1)) (F.βs m) _ hM (fun _ B es Xs => stepThreeDeriv Fd F m B es Xs)
    fun j hj B hB es as => abs_stepThree_le Fd hA0 hA hC hT F m hm1 ((le_max_right _ _).trans hfl) hL1
      (hβ₁ _ ((le_max_left _ _).trans hfl)) hB (Nat.succ_pos j) (by have := Finset.mem_range.1 hj; omega) es
      fun i => norm_basis _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hL3 : L ^ 3 ≤ Cl * F.βs m ^ ε₁ := by
    have h1 : L ^ 3 = Real.log (F.βs m) ^ (D * 3) := by
      rw [hL, Real.rpow_mul (Real.log_nonneg (by linarith))]
      norm_cast
    rw [h1]
    exact hCl _ (by linarith)
  have h2 : s * L ^ 3 ≤ Cl * F.βs m ^ (-(1 : ℝ) / 2 + ε₁) := by
    rw [Real.rpow_add hβ0]
    calc s * L ^ 3 ≤ s * (Cl * F.βs m ^ ε₁) := mul_le_mul_of_nonneg_left hL3 hs0.le
      _ = _ := by ring
  calc Cn * (C1 * |F.lambdaSeq q Fd.a m| * (s * L ^ 3)) ≤
        Cn * (C1 * |F.lambdaSeq q Fd.a m| * (Cl * F.βs m ^ (-(1 : ℝ) / 2 + ε₁))) := by gcongr
    _ = _ := by ring

end YMFlow.M2.Proofs.OneStep
