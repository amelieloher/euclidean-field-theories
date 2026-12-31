module

public import SigmaModel.Proofs.Loc.PinLower.BoxIntegral
public import SigmaModel.Proofs.Loc.PinLower.Scales
import all SigmaModel.Proofs.Loc.PinLower.Scales
public import SigmaModel.Proofs.Loc.PinLower.Density
public import SigmaModel.Proofs.Spin.ActionExpansion.FoldedKinetic

/-! The pinned lower bound on a single rectangle with a short-field density estimate,
LocPinLower, L3159–L3177. -/

public section

open MeasureTheory Finset
open scoped Matrix

namespace SigmaModel.LocPin

open DriftTorus Bg Bg.TorusGreenLemmas

private theorem folded_row_abs {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (x : G) :
    ∑ y, |foldKernel T.lift T.proj (convKer κ) x y| ≤ F.upper := by
  obtain ⟨hs, hsum⟩ := SpinRough.form_weight hκ
  have hl (z : Lattice) : |κ z| ≤ Real.exp (F.rate * euclNorm z) * |κ z| :=
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  have ha := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hl
  exact (SpinActionExpansion.fold_conv_row_abs T κ ha x).trans
    ((ha.tsum_le_tsum hl hs).trans hsum)

theorem rectangle_lower {n : ℕ} (hn : 3 ≤ n) {t w : ℕ} [NeZero t] [NeZero w]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {Kcov b Cerror vol : ℝ} (hCov : 0 < Kcov) (hb : 2 ≤ b) (hl : 1 ≤ Real.log b)
    (hw : 3 ≤ w) (hsmall : 4 * (n : ℝ) * boxRadius b ≤ 1 / 2)
    (hpd : (locPinnedMatrix κ t w).PosDef)
    (hdet : (locPinnedMatrix κ t w).det = Real.exp (locReducedLog κ t w) / ((t : ℝ) * w))
    (hdiag : ∀ x, ((locPinnedMatrix κ t w)⁻¹) x x ≤ Kcov * Real.log (2 * w))
    (htail : 2 * (Fintype.card (GaussianCoordinates.TangentIndex
        (FreeSites (0 : Site t w)) n) : ℝ) *
      Real.exp (-(boxRadius b ^ 2) / (2 * (b⁻¹ * (Kcov * Real.log (2 * w))))) ≤ b⁻¹)
    (f : Config (Site t w) n → ℝ) (hf : Continuous f) (hf0 : ∀ q, 0 ≤ f q)
    (hrot : ∀ g q, f (rotConfig g q) = f q)
    (hlow : ∀ q, (∀ x, ‖(q x : Amb n) - q 0‖ ≤ 2 * ((n : ℝ) * boxRadius b)) →
      Real.exp (vol * t * w -
        b * kineticGram (foldKernel (Periods.square t w).lift (Periods.square t w).proj
          (convKer κ)) (spinGram q) - Cerror * t * w * b⁻¹ * Real.log b ^ 8) ≤ f q) :
    (t : ℝ) * w * vol + locPinnedLog n b κ t w -
        (Cerror + F.upper * (n : ℝ) ^ 4 / 2 + 2) * t * w * b⁻¹ * Real.log b ^ 8 ≤
      Real.log (∫ q, f q ∂productUnif (Site t w) n) := by
  let T := Periods.square t w
  let M : Matrix (Site t w) (Site t w) ℝ := foldKernel T.lift T.proj (convKer κ)
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  have hb' : 0 < b := by linarith
  have hV : 0 < Kcov * Real.log (2 * (w : ℝ)) :=
    mul_pos hCov (Real.log_pos (by exact_mod_cast show 1 < 2 * w by omega))
  have hR : (n : ℝ) * boxRadius b < 1 := by linarith
  have hprops := LocScore.foldedForm_properties T hκ
  have hcol (y : Site t w) : ∑ x, M x y = 0 := by
    simp only [M, hprops.1 _ y]
    exact hprops.2 y
  have hlow' := pinned_log_lower (by omega : 0 < n) 0 e M hb' hV
    (show 0 ≤ boxRadius b by unfold boxRadius; positivity) hR hpd hdiag
    hprops.2 hcol (folded_row_abs T hκ) (inv_nonneg.mpr hb'.le)
    (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hb)
    htail f hf hf0 hrot hlow
  have htn : 0 < (t : ℝ) := by exact_mod_cast NeZero.pos t
  have hwn : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  have hdetlog : Real.log (pinnedMatrix M 0).det =
      locReducedLog κ t w - Real.log ((t : ℝ) * w) := by
    change Real.log (locPinnedMatrix κ t w).det = _
    rw [hdet, Real.log_div (Real.exp_ne_zero _) (mul_pos htn hwn).ne', Real.log_exp]
  rw [hdetlog, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨(0 : Site t w)⟩), Nat.cast_one,
    site_card, mul_pow, boxRadius_fourth hb'] at hlow'
  have ha : 1 ≤ (t : ℝ) * w := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne t) (NeZero.ne w)))
  have htailE : 2 * b⁻¹ ≤ 2 * t * w * b⁻¹ * Real.log b ^ 8 := by
    have h := mul_le_mul (show (1 : ℝ) ≤ t * w from ha) (one_le_pow₀ hl (n := 8))
      (by norm_num) (by positivity)
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * b⁻¹ by positivity)
    nlinarith
  unfold locPinnedLog
  dsimp only
  have hlong :
      b * (F.upper * ((t : ℝ) * w) * ((n : ℝ) ^ 4 * (Real.log b ^ 8 / b ^ 2)) / 2) =
        F.upper * (n : ℝ) ^ 4 / 2 * t * w * b⁻¹ * Real.log b ^ 8 := by field_simp
  rw [hlong] at hlow'
  linarith

end SigmaModel.LocPin
