module

public import YMFlow.M2.Proofs.OneStep.StepThree
public import YMFlow.M2.Proofs.OneStep.PolySum
public import YMFlow.M2.Proofs.OneStep.Coup

/-!
# p.onestep, Step 1 (09:467-471): the two functions have the same expansion up to the order `q + 1`

With `s = β_m^{-1/2}` and `x = s²`: `s² (β')^{1-h} = s^{2h} (1 + Σ_i a_{m,i} x^i)^{1-h}`, expanded to the order `x^{q+2}`
(`coup_expansion`), and `W_{m+1,h}(exp(sB))` expanded to the order `s^{2q+4}` (`actDeriv_taylor`). The terms of the
weights `2h + 2i + d ≤ 2q + 3` are those of `½⟨B, K_{m+1}B⟩ + Σ_{j ≤ 2q+1} s^j P_j(B)` (`weight_sum`, `PjDerivZ_eq`,
from p.perturbative (iii), l.output and x.jetform); the others are `O(s^{2q+4})`, and the factor `s^{-2}` gives the
order `s^{2q+2} = β_m^{-(q+1)}`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `s² (β')^{1-h} = s^{2h} (1 + Σ a_i s^{2i})^{1-h}`. -/
theorem betaP_pow (F : Flow K) {m : ℕ} (a : ℕ → ℕ → ℝ) {s : ℝ} (hs0 : 0 < s) (hβs : F.βs m * s ^ 2 = 1)
    (h : ℕ) :
    s ^ 2 * betaP (q := q) F a m ^ ((1 : ℝ) - h) =
      s ^ (2 * h) * (1 + ∑ i ∈ Finset.Icc 1 q, a m i * (s ^ 2) ^ i) ^ ((1 : ℤ) - h) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hβ : F.βs m = (s ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hβs
  have e1 : betaP (q := q) F a m = (s ^ 2)⁻¹ * (1 + ∑ i ∈ Finset.Icc 1 q, a m i * (s ^ 2) ^ i) := by
    unfold betaP
    rw [hβ, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((1 : ℝ) - i) = (((1 : ℤ) - i : ℤ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_intCast, zpow_sub₀ (inv_ne_zero hs2.ne'), zpow_one, zpow_natCast, inv_pow, div_inv_eq_mul]
    ring
  have e2 : ((1 : ℝ) - h) = (((1 : ℤ) - h : ℤ) : ℝ) := by push_cast; ring
  rw [e1, e2, Real.rpow_intCast, mul_zpow, zpow_sub₀ (inv_ne_zero hs2.ne'), zpow_one, zpow_natCast, inv_pow,
    div_inv_eq_mul, pow_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs2.ne', one_mul]

/-- The product of two expansions: `|g f - T Σ| ≤ …`, with `g = T + O(s^n)` and `f = Σ + O(s^n)`. -/
private theorem abs_mul_sub_mul_le {g T f S a b c d : ℝ} (h1 : |g - T| ≤ a) (h2 : |f| ≤ b) (h3 : |T| ≤ c)
    (h4 : |f - S| ≤ d) : |g * f - T * S| ≤ a * b + c * d := by
  have e : g * f - T * S = (g - T) * f + T * (f - S) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
    (mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3))

/-- The retained terms of one action. -/
private noncomputable def retained (q : ℕ) (co : ℕ → ℝ) (T : ℕ → ℝ) (s : ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (q + 2), ∑ d ∈ Finset.range (2 * q + 4),
    if 2 * h + 2 * i + d < 2 * q + 4 then s ^ (2 * h + 2 * i + d) * (co i * T d) else 0

/-- **One action**: `s^{2h} g(s²) f(s)` minus its terms of the weights `< 2q + 4`. -/
private theorem abs_one_action_le {q h : ℕ} {co T : ℕ → ℝ} {g f s M C₁ C₂ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hco : ∀ i < q + 2, |co i| ≤ C₁)
    (hg : |g - ∑ i ∈ Finset.range (q + 2), co i * (s ^ 2) ^ i| ≤ C₁ * (s ^ 2) ^ (q + 2))
    (hT : ∀ d < 2 * q + 4, |T d| ≤ M)
    (hf : |f - ∑ d ∈ Finset.range (2 * q + 4), s ^ d * T d| ≤ C₂ * (s ^ (2 * q + 4) * M)) :
    |s ^ (2 * h) * (g * f) - retained q co T s h| ≤
      (C₁ * (((2 * q + 4 : ℕ) : ℝ) + C₂) + ((q + 2 : ℕ) : ℝ) * C₁ * C₂ +
        ((q + 2 : ℕ) : ℝ) * (((2 * q + 4 : ℕ) : ℝ) * C₁)) * (s ^ (2 * q + 4) * M) := by
  set n := 2 * q + 4 with hn
  have hsn : s ^ n ≤ 1 := pow_le_one₀ hs0 hs1
  have hsn0 : 0 ≤ s ^ n := pow_nonneg hs0 _
  have hpow : (s ^ 2) ^ (q + 2) = s ^ n := by rw [← pow_mul, hn]; ring_nf
  rw [hpow] at hg
  set Sf := ∑ d ∈ Finset.range n, s ^ d * T d with hSf
  set Sg := ∑ i ∈ Finset.range (q + 2), co i * (s ^ 2) ^ i with hSg
  have hSf' : |Sf| ≤ n * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => M) fun d hd => ?_).trans_eq
      (by simp))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1)).trans (hT d (Finset.mem_range.1 hd))
  have hSg' : |Sg| ≤ ((q + 2 : ℕ) : ℝ) * C₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C₁) fun i hi => ?_).trans_eq
      (by simp))
    rw [abs_mul, abs_of_nonneg (pow_nonneg (pow_nonneg hs0 _) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (pow_nonneg hs0 _) (pow_le_one₀ hs0 hs1))).trans
      (hco i (Finset.mem_range.1 hi))
  have hf' : |f| ≤ (n + C₂) * M := by
    have h1 := abs_sub_abs_le_abs_sub f Sf
    have h2 : C₂ * (s ^ n * M) ≤ C₂ * M := by
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM hsn) hC₂
    linarith
  have h1 := abs_mul_sub_mul_le hg hf' hSg' hf
  -- the remaining weights
  have hprod : s ^ (2 * h) * (Sg * Sf) = ∑ i ∈ Finset.range (q + 2), ∑ d ∈ Finset.range n,
      s ^ (2 * h + 2 * i + d) * (co i * T d) := by
    rw [hSg, hSf, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pow_add, pow_add, pow_mul s 2 i]
    ring
  have hrest : |s ^ (2 * h) * (Sg * Sf) - retained q co T s h| ≤ ((q + 2 : ℕ) : ℝ) * (n * C₁) * (s ^ n * M) := by
    rw [hprod]
    unfold retained
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm]
    have hin : ∀ i ∈ Finset.range (q + 2), ∀ d ∈ Finset.range n, |s ^ (2 * h + 2 * i + d) * (co i * T d) -
        if 2 * h + 2 * i + d < n then s ^ (2 * h + 2 * i + d) * (co i * T d) else 0| ≤ C₁ * (s ^ n * M) := by
      intro i hi d hd
      split_ifs with hw
      · rw [sub_self, abs_zero]
        positivity
      · rw [sub_zero, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
        have h3 : s ^ (2 * h + 2 * i + d) ≤ s ^ n := pow_le_pow_of_le_one hs0 hs1 (by omega)
        calc s ^ (2 * h + 2 * i + d) * (|co i| * |T d|) ≤ s ^ n * (C₁ * M) :=
              mul_le_mul h3 (mul_le_mul (hco i (Finset.mem_range.1 hi)) (hT d (Finset.mem_range.1 hd))
                (abs_nonneg _) hC₁) (by positivity) hsn0
          _ = _ := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => n * (C₁ * (s ^ n * M)))
      fun i hi => ?_).trans_eq ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hin i hi)).trans_eq ?_)
      simp
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
  have h2 : |s ^ (2 * h) * (g * f) - s ^ (2 * h) * (Sg * Sf)| ≤
      C₁ * s ^ n * ((n + C₂) * M) + ((q + 2 : ℕ) : ℝ) * C₁ * (C₂ * (s ^ n * M)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1)).trans h1
  refine (abs_sub_le _ (s ^ (2 * h) * (Sg * Sf)) _).trans ((add_le_add h2 hrest).trans_eq ?_)
  ring

/-- **The retained terms** are `s² (½⟨B,K_{m+1}B⟩ + Σ_{j ≤ 2q+1} s^j P_j(B))`, derivative by derivative. -/
private theorem sum_retained (hOut : Output.PartSeries N ε K) (hJ : JetForm.PartCoeff N) (Fd : PertFlow K q)
    (m : ℕ) (H : HaarChart N) {l : ℕ} (hl : 1 ≤ l) {B : Field ℤ (Lie N)} {L : ℝ} (hL : 1 ≤ L)
    (hB : ∀ e, ‖B e‖ ≤ L) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) (s : ℝ) :
    s ^ 2 * ((1 / 2) * quadDeriv (Kseq K.params (m + 1)) B l es Xs + ∑ j ∈ Finset.Icc 1 (2 * q + 1),
        s ^ j * PjDerivZ K H q (Fd.W m 0).kernel (actionForms (Fd.W m)) j B es Xs) =
      ∑ h : Fin (q + 1), retained q (coupCoeff q (Fd.a m) h)
        (fun d => TT (Fd.W (m + 1) h).toLocalTerms d B es Xs) s h := by
  have hT0 : ∀ h, TTa (Fd.W (m + 1)) h 0 B es Xs = 0 := fun h => by
    unfold TTa
    split_ifs
    exacts [TT_zero _ hl B es Xs, rfl]
  have hT1 : ∀ h, TTa (Fd.W (m + 1)) h 1 B es Xs = 0 := fun h => by
    unfold TTa
    split_ifs
    exacts [TT_one _ hl hL hB es hX, rfl]
  have hw := weight_sum q (fun h i d => coupCoeff q (Fd.a m) h i * TTa (Fd.W (m + 1)) h d B es Xs)
    (fun h i => by rw [hT0, mul_zero]) (fun h i => by rw [hT1, mul_zero])
    (fun h i d hh => by
      unfold TTa
      rw [dif_neg (by omega), mul_zero]) s
  have h2 : TTa (Fd.W (m + 1)) 0 2 B es Xs = (1 / 2) * quadDeriv (Kseq K.params (m + 1)) B l es Xs := by
    unfold TTa
    rw [dif_pos (Nat.succ_pos q)]
    exact TT_two _ (Fd.isFlow.2.2.2.1 (m + 1)).1 hl hL hB es hX
  beta_reduce at hw
  rw [h2, YMFlow.Lib.Taylor.coupCoeff_zero, one_mul, Finset.sum_range] at hw
  rw [mul_add, Finset.mul_sum]
  refine Eq.trans ?_ (hw.trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [PjDerivZ_eq hOut hJ Fd m H hj.1 hj.2 hl hL hB es hX, ← mul_assoc, ← pow_add, add_comm 2 j]
  · refine Finset.sum_congr rfl fun h _ => ?_
    unfold retained TTa
    simp only [dif_pos h.2]

/-- `β^{-j/2} = s^j`. -/
private theorem rpow_neg_half_pow {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) :
    β ^ (-(j : ℝ) / 2) = (β ^ (-(1 : ℝ) / 2)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
  ring_nf

/-- The pointwise bound of Step 1. -/
private theorem abs_stepOne_le (hOut : Output.PartSeries N ε K) (hJ : JetForm.PartCoeff N) (Fd : PertFlow K q)
    (H : HaarChart N) {r C₁ C₂ x₀ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hT : TaylorBd N (2 * q + 4) r C₂)
    (hco : ∀ h : Fin (q + 1), ∀ m, (∀ i < q + 2, |coupCoeff q (Fd.a m) h i| ≤ C₁) ∧ ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
      |(1 + ∑ i ∈ Finset.Icc 1 q, Fd.a m i * x ^ i) ^ ((1 : ℤ) - (h : ℕ)) -
        ∑ i ∈ Finset.range (q + 2), coupCoeff q (Fd.a m) h i * x ^ i| ≤ C₁ * x ^ (q + 2))
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (hx : (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 ≤ x₀)
    {L : ℝ} (hL : 1 ≤ L)
    (hsL : F.βs m ^ (-(1 : ℝ) / 2) * L < r) {B : Field ℤ (Lie N)} (hB : ∀ e, ‖B e‖ ≤ L) {l : ℕ} (hl : 1 ≤ l)
    (hl3 : l ≤ 3) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    |stepOneDeriv Fd F m H (2 * q + 1) B es Xs| ≤ (C₁ * (((2 * q + 4 : ℕ) : ℝ) + C₂) +
        ((q + 2 : ℕ) : ℝ) * C₁ * C₂ + ((q + 2 : ℕ) : ℝ) * (((2 * q + 4 : ℕ) : ℝ) * C₁)) *
      ((F.βs m ^ (-(1 : ℝ) / 2)) ^ (2 * q + 2) * L ^ (2 * q + 4)) *
        ∑ h, kapS (Fd.W (m + 1) h).toLocalTerms (2 * q + 4) es := by
  have h3β : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  obtain ⟨hs0, hs1, hβs⟩ := s_facts (by linarith : 1 ≤ F.βs m)
  have hret := sum_retained hOut hJ Fd m H hl hL hB es hX (F.βs m ^ (-(1 : ℝ) / 2))
  set A₀ := C₁ * (((2 * q + 4 : ℕ) : ℝ) + C₂) + ((q + 2 : ℕ) : ℝ) * C₁ * C₂ +
    ((q + 2 : ℕ) : ℝ) * (((2 * q + 4 : ℕ) : ℝ) * C₁) with hA₀
  -- the polynomial part in powers of `s`
  have hdef : stepOneDeriv Fd F m H (2 * q + 1) B es Xs =
      ((1 / 2) * quadDeriv (Kseq K.params (m + 1)) B l es Xs + ∑ j ∈ Finset.Icc 1 (2 * q + 1),
        (F.βs m ^ (-(1 : ℝ) / 2)) ^ j * PjDerivZ K H q (Fd.W m 0).kernel (actionForms (Fd.W m)) j B es Xs) -
      ∑ h : Fin (q + 1), betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h) *
        actDeriv (Fd.W (m + 1) h) (F.βs m ^ (-(1 : ℝ) / 2)) B es Xs := by
    unfold stepOneDeriv
    simp only [rpow_neg_half_pow (by linarith : 0 ≤ F.βs m)]
  generalize F.βs m ^ (-(1 : ℝ) / 2) = s at *
  have hone : ∀ h : Fin (q + 1), |s ^ 2 * (betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h) *
      actDeriv (Fd.W (m + 1) h) s B es Xs) - retained q (coupCoeff q (Fd.a m) h)
        (fun d => TT (Fd.W (m + 1) h).toLocalTerms d B es Xs) s h| ≤
      A₀ * (s ^ (2 * q + 4) * (L ^ (2 * q + 4) * kapS (Fd.W (m + 1) h).toLocalTerms (2 * q + 4) es)) := by
    intro h
    have hk0 : 0 ≤ kapS (Fd.W (m + 1) h).toLocalTerms (2 * q + 4) es := kapS_nonneg _ _ _
    rw [← mul_assoc, betaP_pow F Fd.a hs0 hβs, mul_assoc]
    refine abs_one_action_le hs0.le hs1 (by positivity) hC₁ hC₂ (hco h m).1
      ((hco h m).2 (s ^ 2) (by positivity) hx) (fun d hd => ?_)
      (hT (Fd.W (m + 1) h) hs0.le hL hsL hB hl (by omega) le_rfl es hX)
    exact (abs_TT_le (Fd.W (m + 1) h).toLocalTerms hd.le hL hB hl es hX).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hd.le) hk0)
  have hsq : s ^ 2 * stepOneDeriv Fd F m H (2 * q + 1) B es Xs = -∑ h : Fin (q + 1),
      (s ^ 2 * (betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h) * actDeriv (Fd.W (m + 1) h) s B es Xs) -
        retained q (coupCoeff q (Fd.a m) h) (fun d => TT (Fd.W (m + 1) h).toLocalTerms d B es Xs) s h) := by
    rw [hdef, mul_sub, hret, Finset.sum_sub_distrib, Finset.mul_sum, neg_sub]
  have hbd := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun h _ => hone h)
  rw [← abs_neg, ← hsq, abs_mul, abs_of_nonneg (pow_nonneg hs0.le _)] at hbd
  simp only [← Finset.mul_sum] at hbd
  refine le_of_mul_le_mul_left (hbd.trans_eq ?_) (pow_pos hs0 2)
  rw [show 2 * q + 4 = 2 * q + 2 + 2 by ring, pow_add s (2 * q + 2) 2]
  ring

/-- **Step 1** (09:467-471). -/
theorem stepOneBound (hOut : Output.PartSeries N ε K) (hJ : JetForm.PartCoeff N) (Fd : PertFlow K q)
    (H : HaarChart N) : StepOneBound Fd H := by
  intro D hD ε₁ hε₁
  obtain ⟨r, hr, C₂, hC₂, hT⟩ := actDeriv_taylor N (2 * q + 4)
  obtain ⟨A, hA0, hA⟩ := exists_a_bound Fd
  have hexp := fun h : Fin (q + 1) => coup_expansion q h (q + 2) (by omega) hA0
  choose Cc xc hCc hxc hcc using hexp
  obtain ⟨C₁, hC₁, hC₁'⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ h, Cc h ≤ C₁ := ⟨∑ h, Cc h, Finset.sum_nonneg fun h _ => hCc h,
    fun h => Finset.single_le_sum (f := Cc) (fun h _ => hCc h) (Finset.mem_univ h)⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ h, x₀ ≤ xc h := by
    obtain ⟨h₀, -, hh₀⟩ := Finset.exists_min_image Finset.univ xc ⟨0, Finset.mem_univ _⟩
    exact ⟨xc h₀, hxc h₀, fun h => hh₀ h (Finset.mem_univ h)⟩
  have hco : ∀ h : Fin (q + 1), ∀ m, (∀ i < q + 2, |coupCoeff q (Fd.a m) h i| ≤ C₁) ∧ ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
      |(1 + ∑ i ∈ Finset.Icc 1 q, Fd.a m i * x ^ i) ^ ((1 : ℤ) - (h : ℕ)) -
        ∑ i ∈ Finset.range (q + 2), coupCoeff q (Fd.a m) h i * x ^ i| ≤ C₁ * x ^ (q + 2) := fun h m =>
    ⟨fun i hi => ((hcc h (Fd.a m) (hA m)).1 i hi).trans (hC₁' h), fun x hx0 hx =>
      ((hcc h (Fd.a m) (hA m)).2 x hx0 (hx.trans (hx₀' h))).trans
        (mul_le_mul_of_nonneg_right (hC₁' h) (pow_nonneg hx0 _))⟩
  obtain ⟨β₁, hβ₁⟩ := exists_floor D hr
  obtain ⟨Cl, hCl0, hCl⟩ := log_rpow_le (E := D * ((2 * q + 4 : ℕ) : ℝ)) (by positivity) hε₁
  obtain ⟨Cn, hCn0, hCn⟩ := normDOf_le_of_kap (N := N) (Fd.W 0 0).c_pos Fd.Cj q (2 * q + 4) (D := D) (by linarith)
  set A₀ := C₁ * (((2 * q + 4 : ℕ) : ℝ) + C₂) + ((q + 2 : ℕ) : ℝ) * C₁ * C₂ +
    ((q + 2 : ℕ) : ℝ) * (((2 * q + 4 : ℕ) : ℝ) * C₁) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  refine ⟨max β₁ x₀⁻¹, Cn * (A₀ * Cl), fun F m hm1 hfl => ?_⟩
  have h3β : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have hβ0 : 0 < F.βs m := by linarith
  have hfl1 : β₁ ≤ F.βs m := (le_max_left _ _).trans hfl
  have hfl2 : x₀⁻¹ ≤ F.βs m := (le_max_right _ _).trans hfl
  have hxle : (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 ≤ x₀ := by
    rw [rpow_neg_half_sq hβ0]
    exact inv_le_of_inv_le₀ hx₀ hfl2
  obtain ⟨hs0, hs1, -⟩ := s_facts (by linarith : 1 ≤ F.βs m)
  have hL1 : 1 ≤ Real.log (F.βs m) ^ D := one_le_log_rpow F hm1.prev (by linarith)
  have hM : 0 ≤ A₀ * ((F.βs m ^ (-(1 : ℝ) / 2)) ^ (2 * q + 2) * (Real.log (F.βs m) ^ D) ^ (2 * q + 4)) := by
    positivity
  refine (hCn (Fd.W (m + 1)) (F.βs m) _ hM (fun _ B es Xs => stepOneDeriv Fd F m H (2 * q + 1) B es Xs)
    fun j hj B hB es as => abs_stepOne_le hOut hJ Fd H hC₁ hC₂ hT hco F m hm1 hxle hL1 (hβ₁ _ hfl1) hB
      (Nat.succ_pos j) (by have := Finset.mem_range.1 hj; omega) es fun i => norm_basis _).trans
        (ENNReal.ofReal_le_ofReal ?_)
  have e1 : (F.βs m ^ (-(1 : ℝ) / 2)) ^ (2 * q + 2) = F.βs m ^ (-((q : ℝ) + 1)) := by
    rw [← rpow_neg_half_pow hβ0.le]
    congr 1
    push_cast
    ring
  have e2 : (Real.log (F.βs m) ^ D) ^ (2 * q + 4) ≤ Cl * F.βs m ^ ε₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_nonneg (by linarith))]
    exact hCl _ (by linarith)
  rw [e1, Real.rpow_add hβ0]
  have h0 : 0 ≤ F.βs m ^ (-((q : ℝ) + 1)) := Real.rpow_nonneg hβ0.le _
  calc Cn * (A₀ * (F.βs m ^ (-((q : ℝ) + 1)) * (Real.log (F.βs m) ^ D) ^ (2 * q + 4))) ≤
        Cn * (A₀ * (F.βs m ^ (-((q : ℝ) + 1)) * (Cl * F.βs m ^ ε₁))) := by gcongr
    _ = _ := by ring

end YMFlow.M2.Proofs.OneStep
