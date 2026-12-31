module

public import YMFlow.M2.Proofs.Start.Fam
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Graphs.Graphs07

/-!
# l.start: the third derivatives of a block of local terms

For a family of local terms `W` (Core `LocalTerms`), a coefficient `κ` and a scale `0 < s ≤ 1`, the terms
`A ↦ κ a_Y(θ_x exp(sA))`: the third derivative of a term in directions of size `R` is at most
`B_t R³` with `B_t = 18 |κ| (3 C_m s)³ ‖a_Y‖_{C³}` (`loc_third`), and the weighted sum of the `B_t` over the
terms which contain a link is at most `|κ| s³` times a constant of `c`, `C_3`, `C_m`, `D` (`loc_SB`;
Step 1 of the proof of l.start for the actions).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term `(x, Y)` of a block of local terms with the coefficient `κ` at the scale `s`. -/
def locTerm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (κ s : ℝ) (t : Pt ℤ × Finset (Link ℤ)) :
    Field ℤ (Lie N) → ℝ :=
  fun A => κ * a t.2 (translate t.1 (expField (s • A)))

theorem locTerm_eq (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (κ s : ℝ) (t : Pt ℤ × Finset (Link ℤ)) :
    locTerm a κ s t = fun A => κ * a t.2 (translate t.1 (expField (s • A))) := by
  unfold locTerm; rfl

/-- The bound `B_t` of the third derivative of the term `t`. -/
def locB (W : LocalTerms N c Cj) (κ s Cm : ℝ) (t : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  |κ| * 18 * (3 * Cm * s) ^ 3 * (cNorm (W.a t.2) t.2 3).toReal

/-- The constant of the weighted sum of the `B_t`. -/
def locC (c Cj3 Cm D : ℝ) : ℝ :=
  18 * (3 * Cm) ^ 3 * 64 ^ 2 * 64 * ((2 * (D + 8 + 4) / c) ^ (D + 8 + 4) * Real.exp (c / 2)) * Cj3

theorem locB_nonneg (W : LocalTerms N c Cj) (κ s Cm : ℝ) (hs : 0 ≤ s) (hCm : 0 ≤ Cm)
    (t : Pt ℤ × Finset (Link ℤ)) : 0 ≤ locB W κ s Cm t := by
  unfold locB; positivity

theorem locTerm_dep (W : LocalTerms N c Cj) (κ s : ℝ) (t : Pt ℤ × Finset (Link ℤ)) :
    DependsOn (locTerm W.a κ s t) (shiftLinks t.1 t.2 : Set (Link ℤ)) :=
  dependsOn_expTerm κ (YMFlow.Lib.Torus.dependsOn_shift (W.dep t.2) t.1) s

theorem isCk_shift6 (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) :
    IsCk 6 (fun V => W.a t.2 (translate t.1 V)) (shiftLinks t.1 t.2) :=
  YMFlow.Lib.Torus.isCk_shift (fun U => (W.smooth t.2 U).of_le (WithTop.coe_le_coe.2 le_top)) t.1

/-- **The third derivative of a term**: `|D³(κ a_Y(θ_x exp(sA)))[X]| ≤ B_t R³` if `|X_i| ≤ R`. -/
theorem loc_third (W : LocalTerms N c Cj) (κ : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {Cm : ℝ}
    (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N)
    {R : ℝ} (hR : 0 ≤ R) (hXs : ∀ k, ‖Xs k‖ ≤ R) :
    |dirDeriv (locTerm W.a κ s t) A es Xs| ≤ locB W κ s Cm t * R ^ 3 := by
  have h := enorm_dirDeriv_expTerm_le κ (fun V => W.a t.2 (translate t.1 V)) (shiftLinks t.1 t.2)
    (YMFlow.Lib.Torus.dependsOn_shift (W.dep t.2) t.1) (isCk_shift6 W t) (j := 3) (by norm_num)
    (by norm_num) hCm1 hCm hs0 hs1 A es Xs hR hXs
  have h2 : ∑ l ∈ Finset.Icc 1 3, supDeriv (fun V => W.a t.2 (translate t.1 V)) (shiftLinks t.1 t.2) l ≤
      (3 : ℝ≥0∞) * cNorm (W.a t.2) t.2 3 := by
    have := YMFlow.Lib.OneStep.Dsum_shift_le W t.1 t.2 3
    exact_mod_cast this
  have hfin := YMFlow.Lib.OneStep.cNorm_ne_top W t.2 3
  have hpos : 0 ≤ |κ| * (Nat.factorial 3 : ℝ) * (Cm * ((3 : ℕ) * R) * s) ^ 3 := by
    have : 0 ≤ Cm := by linarith
    positivity
  have h3 : ENNReal.ofReal |dirDeriv (locTerm W.a κ s t) A es Xs| ≤
      ENNReal.ofReal (locB W κ s Cm t * R ^ 3) := by
    rw [← Real.enorm_eq_ofReal_abs]
    refine (h.trans (mul_le_mul' le_rfl h2)).trans (le_of_eq ?_)
    have e3 : (3 : ℝ≥0∞) * cNorm (W.a t.2) t.2 3 =
        ENNReal.ofReal (3 * (cNorm (W.a t.2) t.2 3).toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin]; norm_num
    rw [e3, ← ENNReal.ofReal_mul hpos]
    congr 1
    unfold locB
    simp only [Nat.factorial, Nat.cast_ofNat]
    push_cast
    ring
  have hB : 0 ≤ locB W κ s Cm t * R ^ 3 :=
    mul_nonneg (locB_nonneg W κ s Cm hs0.le (by linarith) t) (by positivity)
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h3

theorem card_shiftLinks_le (x : Pt ℤ) (Y : Finset (Link ℤ)) : (shiftLinks x Y).card ≤ Y.card :=
  Finset.card_image_le

/-- **The weighted sum of the bounds** over the terms which contain `e₁`. -/
theorem loc_SB (W : LocalTerms N c Cj) (κ : ℝ) {s : ℝ} (hs0 : 0 ≤ s) {Cm : ℝ} (hCm : 0 ≤ Cm)
    {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ) :
    ∑' t : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks t.1 t.2 then
        ENNReal.ofReal (locB W κ s Cm t) * ENNReal.ofReal ((1 + (sdiam (shiftLinks t.1 t.2) : ℝ)) ^ D) *
          ((shiftLinks t.1 t.2).card : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal (|κ| * s ^ 3 * locC c (Cj 3) Cm D) := by
  classical
  set K0 : ℝ := |κ| * 18 * (3 * Cm * s) ^ 3 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set Ψ : Finset (Link ℤ) → ℝ≥0∞ := fun Y => ENNReal.ofReal K0 * cNorm (W.a Y) Y 3 *
    ENNReal.ofReal ((1 + (sdiam Y : ℝ)) ^ D) * (Y.card : ℝ≥0∞) ^ 2 with hΨ
  have h1 : ∀ t : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks t.1 t.2 then
        ENNReal.ofReal (locB W κ s Cm t) * ENNReal.ofReal ((1 + (sdiam (shiftLinks t.1 t.2) : ℝ)) ^ D) *
          ((shiftLinks t.1 t.2).card : ℝ≥0∞) ^ 2 else 0) ≤
      if e₁ ∈ shiftLinks t.1 t.2 then Ψ t.2 else 0 := by
    intro t
    split_ifs
    · have e1 : ENNReal.ofReal (locB W κ s Cm t) = ENNReal.ofReal K0 * cNorm (W.a t.2) t.2 3 := by
        rw [locB, ENNReal.ofReal_mul hK00, ENNReal.ofReal_toReal (YMFlow.Lib.OneStep.cNorm_ne_top W t.2 3)]
      rw [e1]
      simp only [hΨ]
      have hd : ENNReal.ofReal ((1 + (sdiam (shiftLinks t.1 t.2) : ℝ)) ^ D) ≤
          ENNReal.ofReal ((1 + (sdiam t.2 : ℝ)) ^ D) := by
        gcongr; exact_mod_cast YMFlow.Lib.Graphs.sdiam_shiftLinks_le t.1 t.2
      have hc : ((shiftLinks t.1 t.2).card : ℝ≥0∞) ^ 2 ≤ (t.2.card : ℝ≥0∞) ^ 2 :=
        pow_le_pow_left₀ bot_le (by exact_mod_cast card_shiftLinks_le t.1 t.2) 2
      exact mul_le_mul' (mul_le_mul' le_rfl hd) hc
    · exact le_rfl
  set Mx : ℝ := K0 * 64 ^ 2 with hMx
  have h2 : ∀ Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y ≤
      (if (0 : ℝ) ≤ (sdiam Y : ℝ) then (Y.card : ℝ≥0∞) *
        (ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ (D + 8)) * cNorm (W.a Y) Y 3) else 0) := by
    intro Y
    rw [if_pos (by positivity)]
    refine mul_le_mul' le_rfl ?_
    have hc := YMFlow.Lib.OneStep.card_le_mul (T := Y) (sdiam Y)
      (YMFlow.Lib.Graphs.card_le_sdiam_int Y)
    have hu : (0 : ℝ) ≤ 1 + (sdiam Y : ℝ) := by positivity
    have hsq : ((Y.card : ℝ≥0∞)) ^ 2 = ENNReal.ofReal ((Y.card : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp only [hΨ]
    rw [hsq, mul_comm (ENNReal.ofReal K0) (cNorm (W.a Y) Y 3), mul_assoc, mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK00, mul_comm _ (cNorm _ _ _)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hp : (1 + (sdiam Y : ℝ)) ^ (D + 8) = (1 + (sdiam Y : ℝ)) ^ D * ((1 + (sdiam Y : ℝ)) ^ 4) ^ 2 := by
      rw [Real.rpow_add (by positivity), ← pow_mul]
      norm_num
    rw [hp, hMx]
    have hc2 : (Y.card : ℝ) ^ 2 ≤ (64 * (1 + (sdiam Y : ℝ)) ^ 4) ^ 2 := by gcongr
    have hD0 : 0 ≤ (1 + (sdiam Y : ℝ)) ^ D := by positivity
    calc K0 * ((1 + (sdiam Y : ℝ)) ^ D * (Y.card : ℝ) ^ 2)
        ≤ K0 * ((1 + (sdiam Y : ℝ)) ^ D * (64 * (1 + (sdiam Y : ℝ)) ^ 4) ^ 2) := by gcongr
      _ = _ := by ring
  have hY := YMFlow.Lib.OneStep.Ysum_le W.a (c0 := c) (Cjk := Cj 3) (Mx := Mx) (p := D + 8)
    (R' := 0) 3 W.c_pos (by positivity) (by linarith) le_rfl (W.summable 3)
  calc _ ≤ ∑' t : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks t.1 t.2 then Ψ t.2 else 0) :=
        ENNReal.tsum_le_tsum h1
    _ = ∑' x : Pt ℤ, ∑' Y : Finset (Link ℤ), (if e₁ ∈ shiftLinks x Y then Ψ Y else 0) :=
        ENNReal.tsum_prod'
    _ ≤ ∑' Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y := YMFlow.Lib.OneStep.swap_shift e₁ Ψ
    _ ≤ _ := ENNReal.tsum_le_tsum h2
    _ ≤ _ := hY
    _ = _ := by
        congr 1
        rw [hMx, hK0, locC]
        simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
        ring

end YMFlow.M2.Proofs.Start
