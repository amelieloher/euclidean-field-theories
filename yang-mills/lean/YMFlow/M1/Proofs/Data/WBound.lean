module

public import YMFlow.M1.Proofs.Data.ESum
public import YMFlow.Lib.OneStep.XU1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs07
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep12

/-!
# Bounds for the decompositions of a family of local terms

`W_sum_le` (torus) and `cover_sum_le` (`ℤ⁴`): the sums of 6.4(d), the last clause of 6.4(d) and
(e.everyfield) for the terms `κ a_Y ∘ θ_x`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ}

theorem W_sum_le {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) {L : ℕ+} (κ s : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 1) {j : ℕ}
    (hj : j + 1 ≤ 6) (D : ℝ) (hD : 0 ≤ D) (A : Field (Torus L) (Lie N)) (e₁ : Link (Torus L))
    (R' : ℝ) (hR : 0 ≤ R') (Q : Pt (Torus L) × Finset (Link ℤ) → Prop) [DecidablePred Q]
    (hQ : ∀ i, Q i → R' ≤ sdiam i.2) :
    ∑' es : Fin j → Link (Torus L),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) : ℝ)) ^ D) *
          ∑' i, (if Q i then dirDerivSup ((torusDecompOf L W.a κ s).term i) A
            (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) else 0) ≤
      ENNReal.ofReal (|κ| * s ^ (j + 1) * Lib.OneStep.CW c0 Cm D j R' (Cj (j + 1))) := by
  classical
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  have hp : 0 ≤ D + 4 * (j : ℝ) := by positivity
  have h := Lib.OneStep.coverTerms_torus L W.a κ s W.dep (fun Y V => Lib.OneStep.contDiffAt_of_isCk W Y V 6)
  refine ((Lib.OneStep.CoverTerms.sum_le h) hS hC hs0 (hs1.trans one_le_two) hj D hD A e₁ Q (fun i => sdiam i.2)
    (fun i => Lib.Graphs.sdiam_torusImage_le i.1 i.2)
    (fun i => Finset.card_image_le.trans (Lib.Graphs.card_le_sdiam_int i.2))).trans ?_
  set Mx : ℝ := |κ| * s ^ (j + 1) * Lib.OneStep.Mconst 1 Cm j * ((j + 1 : ℕ) : ℝ) with hMx_def
  have hMx : 0 ≤ Mx := by
    have := Lib.OneStep.Mconst_nonneg (κ := 1) hCm j
    positivity
  set Ψ : Finset (Link ℤ) → ℝ≥0∞ := fun Y => if R' ≤ (sdiam Y : ℝ) then
    ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ (D + 4 * (j : ℝ))) * cNorm (W.a Y) Y (j + 1) else 0
    with hΨ
  have hA : ∀ i : Pt (Torus L) × Finset (Link ℤ),
      (if (Q i ∧ e₁ ∈ torusImage i.1 i.2) then
        ENNReal.ofReal (Lib.OneStep.Mconst κ Cm j * (1 + ((sdiam i.2 : ℕ) : ℝ)) ^ (D + 4 * (j : ℝ)) * s ^ (j + 1)) *
          Lib.OneStep.Dsum (torusTerm (W.a i.2) i.1) (torusImage i.1 i.2) (j + 1) else 0) ≤
      if e₁ ∈ torusImage i.1 i.2 then Ψ i.2 else 0 := by
    intro i
    by_cases hq : Q i ∧ e₁ ∈ torusImage i.1 i.2
    · rw [if_pos hq, if_pos hq.2, hΨ]
      simp only
      rw [if_pos (hQ i hq.1)]
      refine (mul_le_mul' le_rfl (Lib.OneStep.Dsum_torus_le W i.1 i.2 (j + 1))).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        have := Lib.OneStep.Mconst_nonneg (κ := κ) hCm j
        positivity)]
      congr 2
      rw [hMx_def, Lib.OneStep.Mconst_abs]
      ring
    · rw [if_neg hq]; exact bot_le
  have hc0 := W.c_pos
  calc _ ≤ ∑' i : Pt (Torus L) × Finset (Link ℤ), (if e₁ ∈ torusImage i.1 i.2 then Ψ i.2 else 0) :=
        ENNReal.tsum_le_tsum hA
    _ = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), (if e₁ ∈ torusImage x Y then Ψ Y else 0) :=
        Lib.OneStep.tsum_pt_prod (fun i => if e₁ ∈ torusImage i.1 i.2 then Ψ i.2 else 0)
    _ ≤ ∑' Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y := Lib.OneStep.swap_torus e₁ Ψ
    _ = ∑' Y : Finset (Link ℤ), (if R' ≤ (sdiam Y : ℝ) then (Y.card : ℝ≥0∞) *
        (ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ (D + 4 * (j : ℝ))) * cNorm (W.a Y) Y (j + 1))
          else 0) := by
        refine tsum_congr fun Y => ?_
        simp only [hΨ]
        split_ifs <;> simp
    _ ≤ _ := by
        refine (Lib.OneStep.Ysum_le W.a (j + 1) hc0 hMx hp hR (W.summable (j + 1))).trans (le_of_eq ?_)
        congr 1
        unfold Lib.OneStep.CW
        rw [hMx_def]
        ring

theorem cover_core {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) (lam : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (hs0 : 0 < lam) (hs1 : lam ≤ 1) {j : ℕ}
    (hj : j + 1 ≤ 6) (D : ℝ) (hD : 0 ≤ D) (A : Field ℤ (Lie N)) (e₁ : Link ℤ) :
    ∑' es : Fin j → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
          ∑' i, dirDerivSup ((W.coverDecomp lam).term i) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) ≤
      ENNReal.ofReal (lam ^ (j + 1) * Lib.OneStep.CW c0 Cm D j 0 (Cj (j + 1))) := by
  classical
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  have hp : 0 ≤ D + 4 * (j : ℝ) := by positivity
  have h := Lib.OneStep.coverTerms_cover W lam
  have hb := (Lib.OneStep.CoverTerms.sum_le h) hS hC hs0 (hs1.trans one_le_two) hj D hD A e₁ (fun _ => True) (fun i => sdiam i.2)
    (fun i => Lib.Graphs.sdiam_shiftLinks_le i.1 i.2)
    (fun i => Finset.card_image_le.trans (Lib.Graphs.card_le_sdiam_int i.2))
  simp only [if_true, true_and] at hb
  refine hb.trans ?_
  set Mx : ℝ := |(1 : ℝ)| * lam ^ (j + 1) * Lib.OneStep.Mconst 1 Cm j * ((j + 1 : ℕ) : ℝ) with hMx_def
  have hMx : 0 ≤ Mx := by
    have := Lib.OneStep.Mconst_nonneg (κ := 1) hCm j
    positivity
  set Ψ : Finset (Link ℤ) → ℝ≥0∞ := fun Y => if (0 : ℝ) ≤ (sdiam Y : ℝ) then
    ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ (D + 4 * (j : ℝ))) * cNorm (W.a Y) Y (j + 1) else 0
    with hΨ
  have hA : ∀ i : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks i.1 i.2 then
        ENNReal.ofReal (Lib.OneStep.Mconst 1 Cm j * (1 + ((sdiam i.2 : ℕ) : ℝ)) ^ (D + 4 * (j : ℝ)) * lam ^ (j + 1)) *
          Lib.OneStep.Dsum (fun V : Field ℤ (SU N) => W.a i.2 (fun y => V (Lib.Misc.tl i.1 y)))
            (shiftLinks i.1 i.2) (j + 1) else 0) ≤
      if e₁ ∈ shiftLinks i.1 i.2 then Ψ i.2 else 0 := by
    intro i
    by_cases hq : e₁ ∈ shiftLinks i.1 i.2
    · rw [if_pos hq, if_pos hq, hΨ]
      simp only
      rw [if_pos (Nat.cast_nonneg _)]
      refine (mul_le_mul' le_rfl (Lib.OneStep.Dsum_shift_le W i.1 i.2 (j + 1))).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        have := Lib.OneStep.Mconst_nonneg (κ := 1) hCm j
        positivity)]
      congr 2
      rw [hMx_def]
      simp only [abs_one]
      ring
    · rw [if_neg hq]; exact bot_le
  have hc0 := W.c_pos
  calc _ ≤ ∑' i : Pt ℤ × Finset (Link ℤ), (if e₁ ∈ shiftLinks i.1 i.2 then Ψ i.2 else 0) :=
        ENNReal.tsum_le_tsum hA
    _ = ∑' x : Pt ℤ, ∑' Y : Finset (Link ℤ), (if e₁ ∈ shiftLinks x Y then Ψ Y else 0) :=
        ENNReal.tsum_prod' (f := fun i : Pt ℤ × Finset (Link ℤ) => if e₁ ∈ shiftLinks i.1 i.2 then Ψ i.2 else 0)
    _ ≤ ∑' Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y := Lib.OneStep.swap_shift e₁ Ψ
    _ = ∑' Y : Finset (Link ℤ), (if (0 : ℝ) ≤ (sdiam Y : ℝ) then (Y.card : ℝ≥0∞) *
        (ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ (D + 4 * (j : ℝ))) * cNorm (W.a Y) Y (j + 1))
          else 0) := by
        refine tsum_congr fun Y => ?_
        simp only [hΨ]
        split_ifs <;> simp
    _ ≤ _ := by
        refine (Lib.OneStep.Ysum_le W.a (j + 1) hc0 hMx hp le_rfl (W.summable (j + 1))).trans (le_of_eq ?_)
        congr 1
        unfold Lib.OneStep.CW
        rw [hMx_def]
        simp only [abs_one]
        ring

end YMFlow.M1.Data
