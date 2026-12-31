module

public import YMFlow.M1.Proofs.Sbar.Bound2
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.OneStep.OneStep04

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- The weighted term of the pair `p`. -/
def gp (j : ℕ) (p : PointSym × Finset (Link (Torus L))) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * sdiam p.2 / Real.log α ^ 2) * d.τ ^ j) * supDeriv (d.E p.2) p.2 j

theorem idx_sum_le (j : ℕ) (hj : j ≤ 6) :
    ∑ p ∈ idx L α, ((key p).card : ℝ≥0∞) * gp d j p ≤
      (384 : ℝ≥0∞) * ((Fintype.card (Link (Torus L)) : ℝ≥0∞) * ENNReal.ofReal (α ^ (-1 - c))) := by
  calc ∑ p ∈ idx L α, ((key p).card : ℝ≥0∞) * gp d j p
      ≤ ∑ p ∈ idx L α, (p.2.card : ℝ≥0∞) * gp d j p := by
        gcongr with p hp
        have h1 : (key p).card = (liftSet p.2).card := Lib.LatticeSym.card_imageSet p.1 _
        have h2 := card_liftSet_le p.2
        exact_mod_cast h1 ▸ h2
    _ ≤ ∑ p : PointSym × Finset (Link (Torus L)), (p.2.card : ℝ≥0∞) * gp d j p :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ _σ : PointSym, ∑ X : Finset (Link (Torus L)), (X.card : ℝ≥0∞) * gp d j (Lib.LatticeSym.idPS, X) := by
        rw [Fintype.sum_prod_type]
        rfl
    _ = (384 : ℝ≥0∞) * ∑ X : Finset (Link (Torus L)), (X.card : ℝ≥0∞) * gp d j (Lib.LatticeSym.idPS, X) := by
        rw [Finset.sum_const, Finset.card_univ, card_pointSym]
        simp only [nsmul_eq_mul]
        norm_num
    _ ≤ _ := by
        gcongr
        exact sum_card_le d j hj

theorem total_le (j : ℕ) (hj : j ≤ 6) {ι : Type} (P : ι → Finset (Link ℤ) → Prop) [∀ x Y, Decidable (P x Y)]
    (T : ι → Finset (Link ℤ) → ℝ≥0∞)
    (H1 : ∀ x Y, P x Y → T x Y ≤ (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Lib.OneStep.fac L)) *
      ∑ p ∈ (idx L α).filter (fun p => key p = Y), gp d j p)
    (H2 : ∀ Y (a : ℝ≥0∞), ∑' x, (if P x Y then a else 0) ≤ (Y.card : ℝ≥0∞) * a) :
    ∑' x, ∑' Y, (if P x Y then T x Y else 0) ≤ ENNReal.ofReal (4 * Real.exp c * α ^ (-1 - c)) := by
  refine (tsum_fiber_le P (idx L α) (gp d j) _ T H1 H2).trans ?_
  refine (mul_le_mul_right (idx_sum_le d j hj) _).trans ?_
  have hc := d.W.c_pos
  have hfac : ENNReal.ofReal (Lib.OneStep.fac L) * ((384 : ℝ≥0∞) * (Fintype.card (Link (Torus L)) : ℝ≥0∞)) = 4 := by
    have h1 : ((384 : ℝ≥0∞)) = ENNReal.ofReal 384 := by norm_num
    rw [h1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul Lib.OneStep.fac_nonneg, card_link]
    have : Lib.OneStep.fac L * (384 * (((L : ℕ) ^ 4 * 4 : ℕ) : ℝ)) = 4 := by
      unfold Lib.OneStep.fac
      rw [card_pointSym]
      have : ((L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast L.ne_zero
      push_cast
      field_simp
    rw [this]
    simp
  have hrw : ENNReal.ofReal (4 * Real.exp c * α ^ (-1 - c)) =
      ENNReal.ofReal (Real.exp c) * (4 * ENNReal.ofReal (α ^ (-1 - c))) := by
    have hα : 0 ≤ α ^ (-1 - c) := Real.rpow_nonneg (by linarith [d.three_le]) _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_ofNat]
    ring
  rw [hrw]
  refine le_of_eq ?_
  calc ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Lib.OneStep.fac L) *
        ((384 : ℝ≥0∞) * ((Fintype.card (Link (Torus L)) : ℝ≥0∞) * ENNReal.ofReal (α ^ (-1 - c))))
      = ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal (Lib.OneStep.fac L) *
        ((384 : ℝ≥0∞) * (Fintype.card (Link (Torus L)) : ℝ≥0∞))) * ENNReal.ofReal (α ^ (-1 - c)) := by ring
    _ = _ := by rw [hfac]; ring

end

end YMFlow.M1.Sbar
