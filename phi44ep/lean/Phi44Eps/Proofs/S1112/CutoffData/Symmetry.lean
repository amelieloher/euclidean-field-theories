module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.CutoffData.Limits

/-!
# The measures `𝒫_r` and `𝒱_{n,r}` are symmetric

`cutoffFixedPointDataSymmetry_of` proves `CutoffFixedPointData.partSymmetry.Stmt` (paper `paper/phi44eps.tex`, lines 4286–4301 and 4499, used there without comment): the symmetries of the lattice measures pass to the limit, and
dilations commute with them.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open CutoffData

/-- An invariance under a map that commutes with the dilation holds for the rescaled measure. -/
private theorem map_scaled {E : Type*} [MeasurableSpace E] {ν : Measure E} {T D : E → E} (hT : Measurable T) (hD : Measurable D) (hc : ∀ z, T (D z) = D (T z)) (h : ν.map T = ν) (c : ℝ≥0∞) :
    (c • ν.map D).map T = c • ν.map D := by
  rw [Measure.map_smul _ hT.aemeasurable, Measure.map_map hT hD, show T ∘ D = D ∘ T from funext hc, ← Measure.map_map hD hT, h]

private theorem measurable_dilateConfig {m : ℕ} (r : ℝ) : Measurable fun (z : Fin m → Space) i => r • z i := by fun_prop

/-- **The symmetries of the fixed point with a cutoff**, from the statements of Section 10. -/
theorem cutoffFixedPointDataSymmetry_of (h1 : Phi44Eps.FixedPointData.Stmt) (h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt)
    (_h3 : Phi44Eps.FixedPointLimits.partStationary.Stmt) (_h4 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt := by
  obtain ⟨ε₁, _C, hε₁, H1⟩ := h1
  obtain ⟨Cw, ε₂, -, hε₂, H2⟩ := exists_criticalLimits h2
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt r hr => ?_⟩
  obtain ⟨-, -, -, -, -, -, hz, -, -⟩ := H1 ε h0 (hlt.trans_le (min_le_left _ _))
  have H := H2 ε h0 (hlt.trans_le (min_le_right _ _))
  refine ⟨map_scaled measurable_neg (by fun_prop) (fun x => (smul_neg r x).symm) H.profile_even _, fun n _ hn => ⟨?_, ?_, fun σ => ?_⟩⟩
  · refine map_scaled measurable_neg (by fun_prop) (fun z => ?_) (H.shape_even hn) _
    funext i
    simp
  · have h3 : MeasurableSet {z : Fin (2 * n) → Space | z 0 = 0} := measurableSet_eq_fun (by fun_prop) measurable_const
    refine Measure.ae_smul_measure ((ae_map_iff (measurable_dilateConfig r).aemeasurable h3).2 ?_) _
    filter_upwards [hz n (by omega)] with z hz
    have h4 : z 0 = 0 := hz
    simp [h4]
  · refine map_scaled (by unfold pinConfig; fun_prop) (by fun_prop) (fun z => ?_) (H.shape_perm hn σ) _
    funext i
    simp [pinConfig, smul_sub]

end Phi44Eps.Proofs
