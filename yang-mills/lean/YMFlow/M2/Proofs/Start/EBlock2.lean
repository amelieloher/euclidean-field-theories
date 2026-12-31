module

public import YMFlow.M2.Proofs.Start.EBlock

/-!
# l.start: `EBlockBounds K 1` from `EReading K`

The weighted sums of the bounds of the terms of the `E`-block (`wsum_le`): the bound of order `j` of a term
is at most `j! (Cm j a)^j κ_i Σ_{l≤j} τ^l ‖D^lE_{X_i}‖_∞` (`s^j ≤ a^j τ^l`, `a = max(1, 2/c)`), the weight
`(1 + diam T_i)^D |T_i|²` is at most `pP β D` (retained sets), and the count of `EReading` with part (iii)
gives `4 j β^{-1-c}`. The weighted sums of the second derivatives at `0` (`caseJ_le`, `j = 1`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

section Generic

variable {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- `(1 + diam T)^D |T|² ≤ pP α D` when `diam T ≤ (log α)^5 + 1`. -/
theorem weight_le {T : Finset (Link ℤ)} (hT : (sdiam T : ℝ) ≤ Real.log α ^ 5 + 1) (hα : 3 ≤ α)
    {D : ℝ} (hD : 0 ≤ D) :
    ENNReal.ofReal ((1 + (sdiam T : ℝ)) ^ D) * (T.card : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (pP α D) := by
  have hL0 : 0 ≤ Real.log α := Real.log_nonneg (by linarith)
  have hL5 : 0 ≤ Real.log α ^ 5 := pow_nonneg hL0 5
  have hb : 0 ≤ 2 + Real.log α ^ 5 := by linarith
  have hs : (0 : ℝ) ≤ sdiam T := Nat.cast_nonneg _
  have h1 : (1 + (sdiam T : ℝ)) ^ D ≤ (2 + Real.log α ^ 5) ^ D :=
    Real.rpow_le_rpow (by linarith) (by linarith) hD
  have h2 : (T.card : ℝ) ≤ 4 * (2 * (Real.log α ^ 5 + 1) + 1) ^ 4 := by
    have h' : (T.card : ℝ) ≤ 4 * (2 * (sdiam T : ℝ) + 1) ^ 4 := by
      exact_mod_cast YMFlow.Lib.Graphs.card_le_sdiam_int T
    refine h'.trans ?_
    gcongr
  unfold pP
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hb D)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal h1) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)

/-- **The weighted sum of the bounds of order `j` of the `E`-terms.** -/
theorem wsum_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hτ : c * s ≤ 2 * d.τ) {ι : Type} (κ : ι → ℝ)
    (T : ι → Finset (Link ℤ)) (Xo : ι → Finset (Link (Torus L))) (e₁ : Link ℤ)
    (hT : ∀ i, (sdiam (T i) : ℝ) ≤ Real.log α ^ 5 + 1)
    (hcount : ∀ (w : Finset (Link (Torus L)) → ℝ≥0∞) (B : ℝ≥0∞),
      (∀ e', ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X), w X ≤ B) →
      ∑' i, ENNReal.ofReal (κ i) * (if e₁ ∈ T i then w (Xo i) else 0) ≤ 4 * B)
    (hfin : ∀ i (l : ℕ), l ≤ 6 → ENNReal.ofReal (κ i) * supDeriv (d.E (Xo i)) (Xo i) l ≠ ⊤)
    {Cm D : ℝ} (hCm : 0 ≤ Cm) (hD : 0 ≤ D) {j : ℕ} (hj : j ≤ 6) :
    ∑' i, (if e₁ ∈ T i then ENNReal.ofReal (tB (κ i) (fun l => supDeriv (d.E (Xo i)) (Xo i) l) Cm s j) *
        ENNReal.ofReal ((1 + (sdiam (T i) : ℝ)) ^ D) * ((T i).card : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal (j.factorial * (Cm * j * max 1 (2 / c)) ^ j * pP α D * (4 * j * α ^ (-1 - c))) := by
  have hc := d.W.c_pos
  have hτ0 := tau_pos d hs0 hτ
  set a := max 1 (2 / c) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 ≤ a := by linarith
  have hsa : s ≤ a * d.τ := by
    have : s ≤ 2 / c * d.τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0.le)
  set K0 : ℝ := j.factorial * (Cm * j * a) ^ j with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  set w : Finset (Link (Torus L)) → ℝ≥0∞ := fun X =>
    ∑ l ∈ Finset.Icc 1 j, ENNReal.ofReal (d.τ ^ l) * supDeriv (d.E X) X l with hw
  have hpow : ∀ l ∈ Finset.Icc 1 j, (j.factorial : ℝ) * (Cm * j * s) ^ j ≤ K0 * d.τ ^ l := by
    intro l hl
    have hlj := (Finset.mem_Icc.1 hl).2
    have h4 : s ^ j ≤ a ^ j * d.τ ^ l :=
      calc s ^ j ≤ s ^ l := pow_le_pow_of_le_one hs0.le hs1 hlj
        _ ≤ (a * d.τ) ^ l := pow_le_pow_left₀ hs0.le hsa l
        _ = a ^ l * d.τ ^ l := mul_pow _ _ _
        _ ≤ a ^ j * d.τ ^ l := by gcongr
    have h5 : 0 ≤ (j.factorial : ℝ) * (Cm * j) ^ j := by positivity
    calc (j.factorial : ℝ) * (Cm * j * s) ^ j = (j.factorial * (Cm * j) ^ j) * s ^ j := by ring
      _ ≤ (j.factorial * (Cm * j) ^ j) * (a ^ j * d.τ ^ l) := mul_le_mul_of_nonneg_left h4 h5
      _ = K0 * d.τ ^ l := by rw [hK0def]; ring
  have hterm : ∀ i, ENNReal.ofReal (tB (κ i) (fun l => supDeriv (d.E (Xo i)) (Xo i) l) Cm s j) ≤
      ENNReal.ofReal K0 * (ENNReal.ofReal (κ i) * w (Xo i)) := by
    intro i
    unfold tB
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum, hw]
    simp only
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl6 : l ≤ 6 := (Finset.mem_Icc.1 hl).2.trans hj
    rw [ENNReal.ofReal_toReal (hfin i l hl6)]
    calc ENNReal.ofReal (j.factorial * (Cm * j * s) ^ j) *
          (ENNReal.ofReal (κ i) * supDeriv (d.E (Xo i)) (Xo i) l)
        ≤ ENNReal.ofReal (K0 * d.τ ^ l) * (ENNReal.ofReal (κ i) * supDeriv (d.E (Xo i)) (Xo i) l) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hpow l hl)) le_rfl
      _ = _ := by rw [ENNReal.ofReal_mul hK0]; ring
  have hB := hcount w _ (eSum_le d hj hτ0.le)
  have hP0 : 0 ≤ pP α D := by
    have hL0 : 0 ≤ Real.log α := Real.log_nonneg (by linarith [d.three_le])
    have hb : 0 ≤ 2 + Real.log α ^ 5 := by linarith [pow_nonneg hL0 5]
    unfold pP
    exact mul_nonneg (Real.rpow_nonneg hb D) (sq_nonneg _)
  calc ∑' i, (if e₁ ∈ T i then ENNReal.ofReal (tB (κ i) (fun l => supDeriv (d.E (Xo i)) (Xo i) l) Cm s j) *
        ENNReal.ofReal ((1 + (sdiam (T i) : ℝ)) ^ D) * ((T i).card : ℝ≥0∞) ^ 2 else 0)
      ≤ ∑' i, ENNReal.ofReal (K0 * pP α D) *
          (ENNReal.ofReal (κ i) * (if e₁ ∈ T i then w (Xo i) else 0)) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        split_ifs with he
        · rw [ENNReal.ofReal_mul hK0, mul_assoc]
          calc _ ≤ (ENNReal.ofReal K0 * (ENNReal.ofReal (κ i) * w (Xo i))) * ENNReal.ofReal (pP α D) :=
                mul_le_mul' (hterm i) (weight_le (hT i) d.three_le hD)
            _ = _ := by ring
        · simp
    _ = ENNReal.ofReal (K0 * pP α D) *
          ∑' i, ENNReal.ofReal (κ i) * (if e₁ ∈ T i then w (Xo i) else 0) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (K0 * pP α D) * (4 * ((j : ℝ≥0∞) * ENNReal.ofReal (α ^ (-1 - c)))) := by
        gcongr
    _ = _ := by
        have hx : 0 ≤ α ^ (-1 - c) := Real.rpow_nonneg (by linarith [d.three_le]) _
        have e4 : ENNReal.ofReal (4 * j * α ^ (-1 - c)) = 4 * ((j : ℝ≥0∞) * ENNReal.ofReal (α ^ (-1 - c))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_natCast, mul_assoc]
        rw [ENNReal.ofReal_mul (mul_nonneg hK0 hP0), e4]

end Generic

/-- The weighted sum of a family at `e₁` from bounds of its derivatives of order `j + 1` in basis directions. -/
theorem caseJ_le {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {Y : ι → Finset (Link ℤ)}
    (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ))) {j : ℕ} {B : ι → ℝ} (A : Field ℤ (Lie N))
    (hB : ∀ i (es : Fin (j + 1) → Link ℤ) (as : Fin (j + 1) → LieIdx N),
      |dirDeriv (r i) A es (fun k => lieBasis N (as k))| ≤ B i)
    {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ) :
    ∑' es : Fin j → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤
      ∑' i, if e₁ ∈ Y i then ENNReal.ofReal (B i) *
        ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ j else 0 := by
  classical
  set b : ι → (Fin (j + 1) → Link ℤ) → ℝ≥0∞ := fun i fs =>
    if ∀ k, fs k ∈ Y i then ENNReal.ofReal (B i) else 0
  have hb1 : ∀ i (fs : Fin (j + 1) → Link ℤ) (as : Fin (j + 1) → LieIdx N),
      ‖dirDeriv (r i) A fs (fun k => lieBasis N (as k))‖ₑ ≤ b i fs := by
    intro i fs as
    simp only [b]
    split_ifs with h
    · rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hB i fs as)
    · obtain ⟨k, hk⟩ := not_forall.1 h
      rw [dirDeriv_eq_zero_of_dep (hdep i) A fs _ k hk]
      simp
  have h : ∀ es : Fin j → Link ℤ, coordDerivMax (fun Xs =>
      ∑' i, dirDeriv (r i) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤
        ∑' i, b i (Fin.cons e₁ es) := fun es =>
    coordDerivMax_le fun as => enorm_tsum_le_tsum_enorm.trans
      (ENNReal.tsum_le_tsum fun i => hb1 i _ as)
  refine le_trans (ENNReal.tsum_le_tsum fun es => by gcongr; exact h es)
    (famSum_le Y b (fun i => ENNReal.ofReal (B i)) (fun i fs => ?_) (fun i fs hfs => ?_) hD e₁)
  · simp only [b]; split_ifs <;> simp
  · obtain ⟨l, hl⟩ := hfs
    simp only [b]
    exact if_neg fun h => hl (h l)

/-- `K P (n β^{-1-c}) ≤ K n C β^{-1+η}` from `P ≤ C β^η`. -/
theorem final_E {β c η CP Kj P n : ℝ} (hβ : 1 ≤ β) (hc : 0 < c) (hKj : 0 ≤ Kj) (hn : 0 ≤ n)
    (hCP : 0 ≤ CP) (hP : P ≤ CP * β ^ η) : Kj * P * (n * β ^ (-1 - c)) ≤ Kj * n * CP * β ^ (-1 + η) := by
  have hβ0 : 0 < β := by linarith
  have h1 : β ^ (-1 - c) ≤ β ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have h2 : β ^ η * β ^ (-1 : ℝ) = β ^ (-1 + η) := by rw [← Real.rpow_add hβ0]; ring_nf
  have hx : 0 ≤ β ^ (-1 - c) := Real.rpow_nonneg hβ0.le _
  have hKn : 0 ≤ Kj * n := mul_nonneg hKj hn
  have hPb : P * β ^ (-1 - c) ≤ CP * β ^ η * β ^ (-1 : ℝ) :=
    (mul_le_mul_of_nonneg_right hP hx).trans
      (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCP (Real.rpow_nonneg hβ0.le η)))
  calc Kj * P * (n * β ^ (-1 - c)) = (Kj * n) * (P * β ^ (-1 - c)) := by ring
    _ ≤ (Kj * n) * (CP * β ^ η * β ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left hPb hKn
    _ = _ := by rw [mul_assoc CP, h2]; ring

end YMFlow.M2.Proofs.Start
