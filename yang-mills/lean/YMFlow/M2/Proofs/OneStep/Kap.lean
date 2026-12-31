module

public import YMFlow.M2.Proofs.OneStep.NormBound
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Graphs.Graphs01

/-!
# p.onestep, the weighted sums over the terms of a local action

The derivative of order `l ≥ 1` of a term `a_X(θ_x exp(sB))` at the links `e_1, …, e_l` vanishes unless all the links
lie in `X + x`, and is bounded by a multiple of `‖a_X‖_{C^n}`. `kap W n es (x, X)` is this size and `kapS` its sum over
`(x, X)`. The sum over `e_2, …, e_l` with the weights `(1 + diam)^D` of (e.norm) is bounded by a number which depends
only on `D`, `n`, `l` and the constants of part (i) of d.admissible (`exists_kap_weight`), so a pointwise bound by
`kapS` is a bound of the norm (`normDOf_le_of_kap`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2
open scoped ENNReal NNReal

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The size of the term `(x, X)` at the links `es`: `‖a_X‖_{C^n}` if all the links are in `X + x`. -/
@[expose] noncomputable def kap (W : LocalTerms N c Cj) (n : ℕ) {l : ℕ} (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  open Classical in if ∀ i, es i ∈ shiftLinks t.1 t.2 then (cNorm (W.a t.2) t.2 n).toReal else 0

/-- The sum of the sizes over the terms. -/
@[expose] noncomputable def kapS (W : LocalTerms N c Cj) (n : ℕ) {l : ℕ} (es : Fin l → Link ℤ) : ℝ :=
  ∑' t, kap W n es t

theorem kap_nonneg (W : LocalTerms N c Cj) (n : ℕ) {l : ℕ} (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) : 0 ≤ kap W n es t := by
  unfold kap
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

theorem kapS_nonneg (W : LocalTerms N c Cj) (n : ℕ) {l : ℕ} (es : Fin l → Link ℤ) : 0 ≤ kapS W n es :=
  tsum_nonneg fun t => kap_nonneg W n es t

theorem summable_kap (W : LocalTerms N c Cj) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    Summable (kap W n es) := by
  refine Summable.of_nonneg_of_le (kap_nonneg W n es) (fun t => ?_)
    (YMFlow.Lib.Series.summable_mem_cNorm W (es ⟨0, hl⟩) n)
  unfold kap
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1 _) h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `|X|^j (1 + d(X))^D ≤ C e^{c d(X)}`. -/
theorem card_weight_le (hc : 0 < c) (j : ℕ) (D : ℝ) (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : Finset (Link ℤ), (X.card : ℝ) ^ j * (1 + (dOrigin X : ℝ)) ^ D ≤ C * Real.exp (c * dOrigin X) := by
  obtain ⟨A, hA, hAb⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp (half_pos hc) j
  have hP : ∀ k : ℝ, 0 ≤ k → (1 + 2 * k) ^ D ≤ YMFlow.Lib.Series.polyA c D * Real.exp (c / 2 * k) := by
    intro k hk
    have h := mul_le_mul_of_nonneg_right (YMFlow.Lib.Series.polyexp (D := D) hc hk) (Real.exp_pos (c * k)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add] at h
    refine h.trans_eq ?_
    congr 2
    ring
  have hP0 : 0 ≤ YMFlow.Lib.Series.polyA c D := by
    have := hP 0 le_rfl
    simp only [mul_zero, add_zero, Real.one_rpow, Real.exp_zero, mul_one] at this
    linarith
  refine ⟨A * YMFlow.Lib.Series.polyA c D, mul_nonneg hA.le hP0, fun X => ?_⟩
  have hd : (0 : ℝ) ≤ dOrigin X := Nat.cast_nonneg _
  have h1 : (X.card : ℝ) ^ j ≤ A * Real.exp (c / 2 * dOrigin X) := by
    refine le_trans ?_ (hAb (dOrigin X))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast YMFlow.Lib.Graphs.card_le_dOrigin X) j
  have h2 : (1 + (dOrigin X : ℝ)) ^ D ≤ YMFlow.Lib.Series.polyA c D * Real.exp (c / 2 * dOrigin X) :=
    (Real.rpow_le_rpow (by linarith) (by linarith) hD).trans (hP _ hd)
  calc _ ≤ (A * Real.exp (c / 2 * dOrigin X)) * (YMFlow.Lib.Series.polyA c D * Real.exp (c / 2 * dOrigin X)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = A * YMFlow.Lib.Series.polyA c D * (Real.exp (c / 2 * dOrigin X) * Real.exp (c / 2 * dOrigin X)) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- The weighted sum over `e_2, …, e_{j+1}` of the size of one term. -/
private theorem inner_kap_le (W : LocalTerms N c Cj) (n j : ℕ) {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) :
    ∑' es : Fin j → Link ℤ, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
        ENNReal.ofReal (kap W n (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) t) ≤
      if t.1 ∈ t.2.image (fun y => e₁.1 - y.1) then
        (t.2.card : ℝ≥0∞) ^ j * (ENNReal.ofReal ((1 + (dOrigin t.2 : ℝ)) ^ D) * cNorm (W.a t.2) t.2 n) else 0 := by
  classical
  obtain ⟨x, X⟩ := t
  set A : ℝ≥0∞ := ENNReal.ofReal ((1 + (dOrigin X : ℝ)) ^ D) * cNorm (W.a X) X n with hA
  split_ifs with hmem
  · set S : Finset (Fin j → Link ℤ) := Fintype.piFinset fun _ => shiftLinks x X with hS
    have hpt : ∀ es : Fin j → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          ENNReal.ofReal (kap W n (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) (x, X)) ≤ if es ∈ S then A else 0 := by
      intro es
      unfold kap
      split_ifs with h1 h2
      · refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hD))
          ENNReal.ofReal_toReal_le
        have := YMFlow.Lib.Resolvent.tupleDiam_le x X _ h1
        have : (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ) ≤ dOrigin X := by exact_mod_cast this
        linarith
      · exact absurd (Fintype.mem_piFinset.2 fun i => by simpa using h1 i.succ) h2
      · simp
      · simp
    refine (ENNReal.tsum_le_tsum hpt).trans ?_
    rw [tsum_eq_sum (s := S) fun es h => if_neg h, Finset.sum_congr rfl fun es h => if_pos h, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_left (YMFlow.Lib.Resolvent.DN.card_pi_shiftLinks_le j x X) _
  · refine le_of_eq (ENNReal.tsum_eq_zero.2 fun es => ?_)
    have h0 : ¬ ∀ i, (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) i ∈ shiftLinks x X := by
      intro h
      have h1 : e₁ ∈ shiftLinks x X := by simpa using h 0
      refine hmem (Finset.mem_image.2 ⟨(e₁.1 - x, e₁.2), (YMFlow.Lib.Torus.mem_shiftLinks x X e₁).1 h1, ?_⟩)
      simp
    simp [kap, h0]

/-- **The weighted sum of the sizes**: `Σ_{e_2,…,e_{j+1}} (1 + diam)^D kapS ≤ C`, with `C` depending only on the
constants `c`, `C_j` of part (i) of d.admissible, `n`, `j` and `D`. -/
theorem exists_kap_weight (hc : 0 < c) (Cj : ℕ → ℝ) (n j : ℕ) {D : ℝ} (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (W : LocalTerms N c Cj) (e₁ : Link ℤ), ∑' es : Fin j → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
        ENNReal.ofReal (kapS W n (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)) ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨C₀, hC₀, hb⟩ := card_weight_le hc (j + 1) D hD
  refine ⟨C₀ * max (Cj n) 0, mul_nonneg hC₀ (le_max_right _ _), fun W e₁ => ?_⟩
  have h1 : ∀ es : Fin j → Link ℤ, ENNReal.ofReal (kapS W n (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)) =
      ∑' t, ENNReal.ofReal (kap W n (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) t) := fun es =>
    ENNReal.ofReal_tsum_of_nonneg (kap_nonneg W n _) (summable_kap W n (Nat.succ_pos j) _)
  simp only [h1, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine (ENNReal.tsum_le_tsum fun t => inner_kap_le W n j hD e₁ t).trans ?_
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  have h2 : ∀ X : Finset (Link ℤ), (∑' x : Pt ℤ, if x ∈ X.image (fun y => e₁.1 - y.1) then
      (X.card : ℝ≥0∞) ^ j * (ENNReal.ofReal ((1 + (dOrigin X : ℝ)) ^ D) * cNorm (W.a X) X n) else 0) ≤
      ENNReal.ofReal C₀ * (ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X n) := by
    intro X
    rw [tsum_eq_sum (s := X.image fun y => e₁.1 - y.1) fun x h => if_neg h,
      Finset.sum_congr rfl fun x h => if_pos h, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hcard : ((X.image fun y => e₁.1 - y.1).card : ℝ≥0∞) ≤ X.card := by
      exact_mod_cast Finset.card_image_le
    refine (mul_le_mul_left (mul_le_mul_left hcard _) _).trans ?_
    rw [← pow_succ', ← ENNReal.ofReal_mul hC₀]
    have h3 : (X.card : ℝ≥0∞) ^ (j + 1) = ENNReal.ofReal ((X.card : ℝ) ^ (j + 1)) := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [h3, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hb X)
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC₀]
  refine mul_le_mul_right ((W.summable n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _

/-- **A pointwise bound by the sizes is a bound of the norm (e.norm)**, for the functions of a finite family of local
actions with the same constants. -/
theorem normDOf_le_of_kap (hc : 0 < c) (Cj : ℕ → ℝ) (q n : ℕ) {D : ℝ} (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (W : Fin (q + 1) → LocalAction N c Cj) (β M : ℝ), 0 ≤ M →
      ∀ d : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → (Fin j → Lie N) → ℝ,
      (∀ j ∈ Finset.range 3, ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log β ^ D) →
        ∀ (es : Fin (j + 1) → Link ℤ) (as : Fin (j + 1) → LieIdx N),
          |d (j + 1) B es fun i => lieBasis N (as i)| ≤ M * ∑ h, kapS (W h).toLocalTerms n es) →
      normDOf (fun j B es => coordDerivMax fun Xs => d j B es Xs) β D ≤ ENNReal.ofReal (C * M) := by
  choose C hC0 hC using fun j => exists_kap_weight (N := N) hc Cj n j hD
  refine ⟨∑ j ∈ Finset.range 3, (q + 1) * C j,
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hC0 j), fun W β M hM d hd => ?_⟩
  unfold normDOf
  refine iSup₂_le fun j hj => iSup₂_le fun B hB => iSup_le fun e₁ => ?_
  have h1 : ∀ es : Fin j → Link ℤ, coordDerivMax (fun Xs => d (j + 1) B (Fin.cons e₁ es) Xs) ≤
      ENNReal.ofReal M * ∑ h, ENNReal.ofReal (kapS (W h).toLocalTerms n (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)) := by
    intro es
    rw [← ENNReal.ofReal_sum_of_nonneg fun h _ => kapS_nonneg _ _ _, ← ENNReal.ofReal_mul hM,
      YMFlow.Lib.Gaussian.coordDerivMax_eq]
    refine iSup_le fun as => ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hd j hj B hB _ as)
  have h2 : (∑' es : Fin j → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => d (j + 1) B (Fin.cons e₁ es) Xs)) ≤
      ENNReal.ofReal M * ∑ h : Fin (q + 1), ENNReal.ofReal (C j) := by
    refine (ENNReal.tsum_le_tsum fun es => mul_le_mul_right (h1 es) _).trans ?_
    have h3 : ∀ es : Fin j → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          (ENNReal.ofReal M * ∑ h, ENNReal.ofReal (kapS (W h).toLocalTerms n (Fin.cons e₁ es))) =
        ENNReal.ofReal M * ∑ h,
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
            ENNReal.ofReal (kapS (W h).toLocalTerms n (Fin.cons e₁ es)) := fun es => by
      rw [mul_left_comm, Finset.mul_sum]
    rw [tsum_congr h3, ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact mul_le_mul_right (Finset.sum_le_sum fun h _ => hC j (W h).toLocalTerms e₁) _
  refine h2.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm M]
  refine mul_le_mul_of_nonneg_right ?_ hM
  push_cast
  exact Finset.single_le_sum (f := fun j => ((q : ℝ) + 1) * C j)
    (fun j _ => mul_nonneg (by positivity) (hC0 j)) hj

end YMFlow.M2.Proofs.OneStep
