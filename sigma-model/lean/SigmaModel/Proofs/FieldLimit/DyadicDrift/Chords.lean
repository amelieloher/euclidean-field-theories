module

public import SigmaModel.Proofs.Spin.Prediction.Paths
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Form

/-! Path moments in the stopped observation law (L7991, L8077). -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldDyadicDrift

theorem observed_chords {n k : ℕ} {X : TorusChain} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (hc : X.IsCompatible g k) (hr : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (p : ℝ≥0) (hp : 1 ≤ p) (o : Lattice) (D : ℝ) (hD : 0 ≤ D)
    (hch : ∀ z d, eLpNorm (fun q : Config (X.Grp k) n =>
      (q ((X.per k).proj (z + unitStep d)) : Amb n) - q ((X.per k).proj z))
        (p : ℝ≥0∞) (X.locMarginal g b β k) ≤ ENNReal.ofReal D) :
    let V := X.fieldObserved (J := k) (Fin.last k) o
    let ν := X.locHistoryLaw (n := n) g b β k
    ∀ z a, eLpNorm (fun q => V q (z+a) - V q z) (p : ℝ≥0∞) ν ≤
      ENNReal.ofReal (2 * D * Bg.latticeRadius a) := by
  intro V ν z a
  let F (z : Lattice) (q : X.LocHistory k n) : Amb n :=
    q (Fin.last k) ((X.per k).proj (o+z))
  have hF (z : Lattice) : Continuous (F z) := continuous_subtype_val.comp
    ((continuous_apply _).comp (continuous_apply _))
  have hstep (z : Lattice) (d : Fin 2) :
      eLpNorm (F (z+unitStep d) - F z) (p : ℝ≥0∞) ν ≤ ENNReal.ofReal D := by
    let f := fun q : Config (X.Grp k) n =>
      (q ((X.per k).proj (o+z+unitStep d)) : Amb n) - q ((X.per k).proj (o+z))
    have hf : Continuous f := by dsimp [f]; fun_prop
    rw [show F (z + unitStep d) - F z = fun q => f (q (Fin.last k)) by
      funext q; simp [F, f, add_assoc]]
    rw [Tools.history_level_eLpNorm hn hc hr (Fin.last k) (p : ℝ≥0∞) f
      hf.aestronglyMeasurable]
    exact hch (o+z) d
  have h := SpinPredictionBounds.spatial_path_moment ν p hp F
    (fun z => (hF z).stronglyMeasurable) D hD hstep z (z+a)
  change eLpNorm (F (z+a) - F z) (p : ℝ≥0∞) ν ≤ _
  simpa only [add_sub_cancel_left, radius_eq] using h

end SigmaModel.FieldDyadicDrift
