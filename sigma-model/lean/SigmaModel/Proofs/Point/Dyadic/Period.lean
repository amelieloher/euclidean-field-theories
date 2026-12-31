module

public import SigmaModel.Proofs.Point.Dyadic.Setup
public import SigmaModel.Proofs.Point.Dyadic.LocalErrors
public import SigmaModel.Proofs.Point.Patch.Prediction
public import SigmaModel.Proofs.Point.Patch.Prefix
public import SigmaModel.Proofs.Spin.ErrorFields.Closed.SpinErrorFields

/-! Period-independent tests and their adjacent fields on the longer comparison tower,
L7611–L7616 and L7636. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.PointDyadic

theorem shorter_admitted {n L t J j : ℕ} [NeZero L] [NeZero t] {φ : ℝ → ℝ}
    {s : StepScales n} {A : ℝ} (hj : j ≤ J)
    (h : (rectChain (towerSide L t J) (towerSide L t J)).IsAdmitted
      (fun _ => ordinaryGrid φ L) s A J) :
    (rectChain (towerSide L (towerSide L t J j) j)
      (towerSide L (towerSide L t J j) j)).IsAdmitted
      (fun _ => ordinaryGrid φ L) s A j := by
  refine ⟨hj.trans h.le, rectChain_isCompatible φ L _ _ j
    (fun _ hi => towerSide_eq_mul L _ hi) (fun _ hi => towerSide_eq_mul L _ hi), ?_⟩
  intro i hi
  have he := MassMeanChord.tower_short (L := L) (r := t) hj i hi
  have h' := h.long i (hi.trans hj)
  change (Periods.square (towerSide L (towerSide L t J j) j i)
    (towerSide L (towerSide L t J j) j i)).Long (A * s.M i)
  rw [he]
  exact h'

/-- Prefix side equality transports the local fields furnished by SpinErrorFields. -/
theorem longer_fields {n l L t J j : ℕ} [NeZero L] [NeZero t] {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β M C : ℝ} {p : ℝ≥0} {D : SpinPredictionData n l g b 0}
    (hj : j ≤ J)
    (h : ∀ i < j, ∀ x, SpinLocalErrors D β
      (rectChain (towerSide L (towerSide L t J j) j)
        (towerSide L (towerSide L t J j) j)) i x p M C) :
    ∀ i < j, ∀ x, DefectField g b β D
      (rectChain (towerSide L t J) (towerSide L t J)) i x p M C := by
  intro i hi x
  apply (defect_prefix g b β _ _ D i x p M C
    (fun k hk => MassMeanChord.tower_short hj k (by omega))).mp
  exact DefectField.of_local g b β (h i hi x)

/-- Coerce the ordinary-grid patch construction along an equality of grids. -/
theorem patch_grid {n l L j : ℕ} [NeZero L] {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {φ : ℝ → ℝ} {β B Pper : ℝ} (hg : g = fun _ => ordinaryGrid φ L)
    (D : SpinPredictionData n l g b 0)
    (hpatch : ∀ D : SpinPredictionData n l (fun _ => ordinaryGrid φ L) b 0,
      (∀ x, Continuous (fun q : Config (spinPredWindow (fun _ => ordinaryGrid φ L)
        b 0 j x) n => D.test j x (Bg.ambientConfig q))) →
      ∃ P : pointMiddle (0 : Site 0 0) (L ^ pointTop L j Pper B) →
        Config (square (0 : Site 0 0) (L ^ pointTop L j Pper B)) n → Tensor n l,
        (∀ x, Measurable (P x) ∧ ∃ C : ℝ, ∀ q, ‖P x q‖ ≤ C) ∧
        ∀ (t : ℕ) [NeZero t],
          let T := towerSide L t (pointTop L j Pper B)
          let X := rectChain T T
          ∀ q : Config (X.Grp 0) n, ∀ x,
            P x (fun y => q (toTorus (T 0) y)) = pointPred X D β B j (Bg.centeredSite x.1) q)
    (hc : ∀ x, Continuous (fun q : Config (spinPredWindow g b 0 j x) n =>
      D.test j x (Bg.ambientConfig q))) :
    ∃ P : pointMiddle (0 : Site 0 0) (L ^ pointTop L j Pper B) →
      Config (square (0 : Site 0 0) (L ^ pointTop L j Pper B)) n → Tensor n l,
      (∀ x, Measurable (P x) ∧ ∃ C : ℝ, ∀ q, ‖P x q‖ ≤ C) ∧
      ∀ (t : ℕ) [NeZero t],
        let T := towerSide L t (pointTop L j Pper B)
        let X := rectChain T T
        ∀ q : Config (X.Grp 0) n, ∀ x,
          P x (fun y => q (toTorus (T 0) y)) = pointPred X D β B j (Bg.centeredSite x.1) q := by
  subst g
  exact hpatch D hc

end SigmaModel.PointDyadic
