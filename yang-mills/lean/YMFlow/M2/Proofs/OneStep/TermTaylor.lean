module

public import YMFlow.M2.Proofs.OneStep.Kap
public import YMFlow.M2.Proofs.OneStep.Ray
public import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.Taylor.Taylor28

/-!
# p.onestep, the Taylor expansion of `W(exp(sB))` in the fields of the norm

For a local action `W`, the derivative of order `l` of the term `a_X(θ_x exp(sB))` at the links `e_i` in the directions
`X_i` is `s^l D^lφ(sB)[X_i at e_i]`, with `φ(v) = a_X(θ_x exp(v))` a function of the finitely many variables on the links of
`X + x` (`dirDeriv_term`). Near `0` the derivatives of `φ` are bounded by `‖a_X‖_{C^n}` with a constant and a radius which do
not depend on `X` (library `exists_chart_bound`). So `actDeriv W s B` is `Σ_{d < p} s^d TT W d B` up to
`C s^p L^p kapS W n` at the fields `|B| ≤ L` with `sL` small (`actDeriv_taylor`; 09:471, "by Taylor's formula at fields
with `|B| ≤ (log β_m)^D`"), where `TT W d B` is the derivative of `B ↦ D^dW(1)[B, …, B]/d!`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 Set
open YMFlow.Lib.Series (fT BY_Image)
open YMFlow.Lib.Taylor (atZ sliceZ)
open scoped Nat

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term `(x, X)` at the flat field as a function of the variables on the links of `X + x`. -/
@[expose] noncomputable def phiS (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) :
    (shiftLinks t.1 t.2 → Lie N) → ℝ := chart (fT W t) (shiftLinks t.1 t.2) 1

/-- The slots of the derivatives: `X_i` at `e_i` for `i < l`, then the field `B`, on the links of `X + x`. -/
@[expose] noncomputable def slotsS (t : Pt ℤ × Finset (Link ℤ)) (B : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) (d : ℕ) : Fin d → (shiftLinks t.1 t.2 → Lie N) :=
  raySlots (fun i => atZ (shiftLinks t.1 t.2) (es i) (Xs i)) (BY_Image B (shiftLinks t.1 t.2)) d

/-- The derivative of order `l` of `B ↦ D^dφ(0)[B, …, B]/d!`, for the term `(x, X)`. -/
@[expose] noncomputable def ttm (W : LocalTerms N c Cj) (d : ℕ) (t : Pt ℤ × Finset (Link ℤ)) (B : Field ℤ (Lie N))
    {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  if l ≤ d then ((d - l)! : ℝ)⁻¹ * iteratedFDeriv ℝ d (phiS W t) 0 (slotsS t B es Xs d) else 0

/-- The derivative of order `l` of `B ↦ D^dW(1)[B, …, B]/d!`, summed term by term. -/
@[expose] noncomputable def TT (W : LocalTerms N c Cj) (d : ℕ) (B : Field ℤ (Lie N))
    {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ := ∑' t, ttm W d t B es Xs

theorem norm_atZ_le (Z : Finset (Link ℤ)) (e : Link ℤ) (X : Lie N) : ‖atZ Z e X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simp only [atZ, atLink, Pi.single_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem norm_BY_Image_le (B : Field ℤ (Lie N)) (Z : Finset (Link ℤ)) {L : ℝ} (hL : 0 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) :
    ‖BY_Image B Z‖ ≤ L :=
  (pi_norm_le_iff_of_nonneg hL).2 fun i => hB i.1

/-- **The derivatives of the term `(x, X)` of `W(exp(sB))`**. -/
theorem dirDeriv_term (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) (s : ℝ) (B : Field ℤ (Lie N)) {l : ℕ}
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (hφ : ContDiffAt ℝ l (phiS W t) (s • BY_Image B (shiftLinks t.1 t.2))) :
    dirDeriv (fun A => W.a t.2 (translate t.1 (expField (s • A)))) B es Xs =
      s ^ l * iteratedFDeriv ℝ l (phiS W t) (s • BY_Image B (shiftLinks t.1 t.2))
        fun i => atZ (shiftLinks t.1 t.2) (es i) (Xs i) := by
  set S := shiftLinks t.1 t.2 with hS
  have hfun : (fun τ : Fin l → ℝ => W.a t.2 (translate t.1 (expField (s • (B + ∑ i, τ i • atLink (es i) (Xs i)))))) =
      fun τ => phiS W t (s • BY_Image B S + (s • sliceZ S es Xs) τ) := by
    funext τ
    refine YMFlow.Lib.Torus.dependsOn_shift (W.dep t.2) t.1 _ _ fun e he => ?_
    have he' : e ∈ S := he
    have h1 : (sliceZ S es Xs τ) ⟨e, he'⟩ = (∑ i, τ i • atLink (es i) (Xs i)) e := by
      rw [YMFlow.Lib.Taylor.sliceZ_apply]
      simp [Finset.sum_apply, atZ]
    simp only [expField, expMul, extendZero, ← hS, he', dite_true, Pi.one_apply, mul_one]
    congr 1
    show s • (B e + _) = s • B e + s • (sliceZ S es Xs τ) ⟨e, he'⟩
    rw [h1, smul_add]
  unfold dirDeriv
  rw [hfun, YMFlow.Lib.Taylor.iteratedFDeriv_slice hφ _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h2 : (fun i : Fin l => (s • sliceZ S es Xs) (Pi.single i 1)) = fun i => s • atZ S (es i) (Xs i) := by
    funext i
    rw [_root_.smul_apply, YMFlow.Lib.Taylor.sliceZ_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [h2, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The product of the sizes of the slots, with the size of the term. -/
theorem slots_bound (W : LocalTerms N c Cj) (n : ℕ) (t : Pt ℤ × Finset (Link ℤ)) {B : Field ℤ (Lie N)} {L : ℝ}
    (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) {l : ℕ} (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1)
    {d : ℕ} (hld : l ≤ d) :
    (cNorm (W.a t.2) t.2 n).toReal * ∏ i, ‖slotsS t B es Xs d i‖ ≤ L ^ d * kap W n es t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hld
  have hL0 : 0 ≤ L := by linarith
  unfold slotsS
  rw [prod_norm_raySlots]
  have hcN : 0 ≤ (cNorm (W.a t.2) t.2 n).toReal := ENNReal.toReal_nonneg
  unfold kap
  split_ifs with h
  · have h1 : ∏ i, ‖atZ (shiftLinks t.1 t.2) (es i) (Xs i)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => (norm_atZ_le _ _ _).trans (hX i)
    have h2 : ‖BY_Image B (shiftLinks t.1 t.2)‖ ^ k ≤ L ^ (l + k) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_BY_Image_le B _ hL0 hB) k).trans
        (pow_le_pow_right₀ hL (Nat.le_add_left _ _))
    have h3 := mul_le_mul h1 h2 (by positivity) zero_le_one
    calc _ ≤ (cNorm (W.a t.2) t.2 n).toReal * (1 * L ^ (l + k)) := mul_le_mul_of_nonneg_left h3 hcN
      _ = _ := by ring
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [YMFlow.Lib.Taylor.atZ_notMem _ _ hi, norm_zero])]
    simp

theorem norm_derivX_fT_le (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) (V : Field ℤ (SU N)) {m n : ℕ}
    (hm : m ≤ n) : ‖derivX (fT W t) (shiftLinks t.1 t.2) V m‖ ≤ (cNorm (W.a t.2) t.2 n).toReal := by
  unfold fT
  rw [YMFlow.Lib.Torus.norm_derivX_shift]
  exact YMFlow.Lib.Taylor.norm_derivX_le W t.2 _ hm

/-- The size of the jets of the terms. -/
theorem abs_ttm_le (W : LocalTerms N c Cj) {d n : ℕ} (hd : d ≤ n) (t : Pt ℤ × Finset (Link ℤ)) {B : Field ℤ (Lie N)}
    {L : ℝ} (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) {l : ℕ} (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}
    (hX : ∀ i, ‖Xs i‖ ≤ 1) : |ttm W d t B es Xs| ≤ L ^ d * kap W n es t := by
  have h0 : 0 ≤ L ^ d * kap W n es t := mul_nonneg (pow_nonneg (by linarith) _) (kap_nonneg W n es t)
  unfold ttm
  split_ifs with hld
  swap
  · rwa [abs_zero]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d - l)! : ℝ)⁻¹)]
  have h1 : ((d - l)! : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  have h2 : |iteratedFDeriv ℝ d (phiS W t) 0 (slotsS t B es Xs d)| ≤ L ^ d * kap W n es t := by
    refine ((iteratedFDeriv ℝ d (phiS W t) 0).le_opNorm _).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (norm_derivX_fT_le W t 1 hd)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (slots_bound W n t hL hB es hX hld)
  calc _ ≤ 1 * (L ^ d * kap W n es t) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem summable_ttm (W : LocalTerms N c Cj) (d : ℕ) {B : Field ℤ (Lie N)}
    {L : ℝ} (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) {l : ℕ} (hl : 1 ≤ l) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}
    (hX : ∀ i, ‖Xs i‖ ≤ 1) : Summable fun t => ttm W d t B es Xs :=
  Summable.of_norm_bounded ((summable_kap W d hl es).mul_left (L ^ d)) fun t =>
    abs_ttm_le W le_rfl t hL hB es hX

/-- `|TT W d B| ≤ L^d kapS W n` at the fields `|B| ≤ L`. -/
theorem abs_TT_le (W : LocalTerms N c Cj) {d n : ℕ} (hd : d ≤ n) {B : Field ℤ (Lie N)}
    {L : ℝ} (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L) {l : ℕ} (hl : 1 ≤ l) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}
    (hX : ∀ i, ‖Xs i‖ ≤ 1) : |TT W d B es Xs| ≤ L ^ d * kapS W n es := by
  unfold TT kapS
  rw [← tsum_mul_left, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded ((summable_kap W n hl es).mul_left (L ^ d)).hasSum fun t =>
    abs_ttm_le W hd t hL hB es hX

/-- **Taylor's formula for one term.** -/
theorem term_taylor (N n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (t : Pt ℤ × Finset (Link ℤ)) {s L : ℝ}, 0 ≤ s → 1 ≤ L → s * L < r → ∀ {B : Field ℤ (Lie N)},
    (∀ e, ‖B e‖ ≤ L) → ∀ {l p : ℕ}, l ≤ p → p ≤ n → ∀ (es : Fin l → Link ℤ) {Xs : Fin l → Lie N},
    (∀ i, ‖Xs i‖ ≤ 1) →
    |dirDeriv (fun A => W.a t.2 (translate t.1 (expField (s • A)))) B es Xs -
      ∑ d ∈ Finset.range p, s ^ d * ttm W d t B es Xs| ≤ C * (s ^ p * (L ^ p * kap W n es t)) := by
  obtain ⟨r, hr, C, hC, hb⟩ := YMFlow.Lib.SUChart.exists_chart_bound (N := N) n
  refine ⟨r, hr, C, hC, fun W t s L hs hL hsL B hB l p hlp hpn es Xs hX => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlp
  set S := shiftLinks t.1 t.2 with hS
  set cN := (cNorm (W.a t.2) t.2 n).toReal with hcN
  have hcN0 : 0 ≤ cN := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := by linarith
  have hchart : ∀ σ ∈ Icc (0 : ℝ) s, ContDiffAt ℝ n (phiS W t) (σ • BY_Image B S) ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (phiS W t) (σ • BY_Image B S)‖ ≤ C * cN := fun σ hσ =>
    hb ℤ S (fT W t) (YMFlow.Lib.Torus.dependsOn_shift (W.dep t.2) t.1)
      (YMFlow.Lib.Torus.isCk_shift (W.smooth t.2) t.1) 1 cN (fun V m hm => norm_derivX_fT_le W t V hm) _ (by
        rw [norm_smul, Real.norm_of_nonneg hσ.1]
        exact (mul_le_mul hσ.2 (norm_BY_Image_le B S hL0 hB) (norm_nonneg _) hs).trans_lt hsL)
  rw [dirDeriv_term W t s B es Xs
    ((hchart s ⟨hs, le_rfl⟩).1.of_le (by exact_mod_cast (Nat.le_add_right l k).trans hpn))]
  have hT := taylor_rayD (f := phiS W t) (b := BY_Image B S) (fun i => atZ S (es i) (Xs i)) k l le_rfl
    (s := s) (K := C * (L ^ (l + k) * kap W n es t)) hs
    (fun σ hσ => (hchart σ hσ).1.of_le (by exact_mod_cast hpn)) (fun σ hσ => by
      refine ((iteratedFDeriv ℝ (l + k) (phiS W t) (σ • BY_Image B S)).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_right ((hchart σ hσ).2 _ hpn)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (slots_bound W n t hL hB es hX (Nat.le_add_right l k)) hC)
  rw [raySlots_self] at hT
  have hsum : ∑ d ∈ Finset.range (l + k), s ^ d * ttm W d t B es Xs = s ^ l * ∑ j ∈ Finset.range k,
      s ^ j / j ! * iteratedFDeriv ℝ (l + j) (phiS W t) 0
        (raySlots (fun i => atZ S (es i) (Xs i)) (BY_Image B S) (l + j)) := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ttm, if_pos (Nat.le_add_right l j), Nat.add_sub_cancel_left, pow_add]
      unfold slotsS
      ring
    · intro d hd
      rw [ttm, if_neg (not_le.2 (Finset.mem_range.1 hd)), mul_zero]
  rw [hsum, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hs l)]
  calc _ ≤ s ^ l * (s ^ k * (C * (L ^ (l + k) * kap W n es t))) := mul_le_mul_of_nonneg_left hT (pow_nonneg hs l)
    _ = _ := by rw [pow_add]; ring

/-- **Taylor's formula for `W(exp(sB))`** at the fields `|B| ≤ L` with `sL < r` (09:471, 09:495): the termwise
derivatives converge, and they are `Σ_{d < p} s^d TT W d B` up to `C s^p L^p kapS W n`. -/
theorem actDeriv_taylor (N n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj)
    {s L : ℝ}, 0 ≤ s → 1 ≤ L → s * L < r → ∀ {B : Field ℤ (Lie N)}, (∀ e, ‖B e‖ ≤ L) →
    ∀ {l p : ℕ}, 1 ≤ l → l ≤ p → p ≤ n → ∀ (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}, (∀ i, ‖Xs i‖ ≤ 1) →
    |actDeriv W s B es Xs - ∑ d ∈ Finset.range p, s ^ d * TT W.toLocalTerms d B es Xs| ≤
      C * (s ^ p * (L ^ p * kapS W.toLocalTerms n es)) := by
  obtain ⟨r, hr, C, hC, hb⟩ := term_taylor N n
  refine ⟨r, hr, C, hC, fun W s L hs hL hsL B hB l p hl hlp hpn es Xs hX => ?_⟩
  have hbt := fun t => hb W.toLocalTerms t hs hL hsL hB hlp hpn es hX
  have hk : Summable fun t => C * (s ^ p * (L ^ p * kap W.toLocalTerms n es t)) :=
    (((summable_kap W.toLocalTerms n hl es).mul_left _).mul_left _).mul_left _
  have hP : Summable fun t => ∑ d ∈ Finset.range p, s ^ d * ttm W.toLocalTerms d t B es Xs :=
    summable_sum fun d _ => (summable_ttm W.toLocalTerms d hL hB hl es hX).mul_left _
  have hD := Summable.of_norm_bounded (f := fun t : Pt ℤ × Finset (Link ℤ) =>
    dirDeriv (fun A => W.a t.2 (translate t.1 (expField (s • A)))) B es Xs -
      ∑ d ∈ Finset.range p, s ^ d * ttm W.toLocalTerms d t B es Xs) hk hbt
  have hA : Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dirDeriv (fun A => W.a t.2 (translate t.1 (expField (s • A)))) B es Xs :=
    (hD.add hP).congr fun t => by ring
  have hPs : ∑' t, ∑ d ∈ Finset.range p, s ^ d * ttm W.toLocalTerms d t B es Xs =
      ∑ d ∈ Finset.range p, s ^ d * TT W.toLocalTerms d B es Xs := by
    rw [Summable.tsum_finsetSum fun d _ => (summable_ttm W.toLocalTerms d hL hB hl es hX).mul_left _]
    exact Finset.sum_congr rfl fun d _ => tsum_mul_left
  have h1 : actDeriv W s B es Xs - ∑ d ∈ Finset.range p, s ^ d * TT W.toLocalTerms d B es Xs =
      ∑' t : Pt ℤ × Finset (Link ℤ), (dirDeriv (fun A => W.a t.2 (translate t.1 (expField (s • A)))) B es Xs -
        ∑ d ∈ Finset.range p, s ^ d * ttm W.toLocalTerms d t B es Xs) := by
    rw [hA.tsum_sub hP, hPs]
    rfl
  rw [h1, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hk.hasSum hbt).trans_eq ?_
  rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rfl

end YMFlow.M2.Proofs.OneStep
