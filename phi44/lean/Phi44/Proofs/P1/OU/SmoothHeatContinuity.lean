module

public import Phi44.Proofs.P1.OU.SlowHeatGenerator
import Phi44.Proofs.S12.OneForm.Smooth

/-!
# Continuity of the drift and bracket integrands

Smooth mode representatives and the finite harmonic sum give joint
continuity in observation time and field.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem ou_generator_continuous (H : TorusField L → ℝ)
    (hH : ContDiff ℝ ∞ H) (F : TorusField L → ℂ) (hF : ContDiff ℝ ∞ F) :
    Continuous (generator H F) := by
  unfold generator sitePartial
  refine continuous_finsetSum _ fun i _ => ?_
  have h₁ := OneForm.smoothPartial hF i
  have h₂ := (OneForm.smoothPartial h₁ i).continuous
  have hH' : Continuous (fun z => fderiv ℝ H z (Pi.single i (1 : ℝ))) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  exact h₂.sub ((Complex.continuous_ofReal.comp hH').mul h₁.continuous)

/-- The scaled drift of a heat piece is jointly continuous. -/
public theorem ou_heat_drift_continuous
    (H : TorusField L → ℝ) (hH : ContDiff ℝ ∞ H) (J : Finset (TorusSite L))
    (K : ℕ) (t : ℕ → ℝ) (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F : TorusSite L → TorusField L → ℂ) (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j))
    (k : ℕ) (A : ℝ) :
    let S := ouTorusHeatObservable J K t d c F k
    Continuous (fun p : ℝ × TorusField L =>
      (deriv (fun u => S (u, p.2)) p.1 + (A : ℂ) * generator H (fun z => S (p.1, z)) p.2).re) := by
  intro S
  have he (p : ℝ × TorusField L) : deriv (fun u => S (u, p.2)) p.1 =
      ∑ j ∈ J, (d j : ℂ) * ouHeatPiece t K (d j) (fun l => c l j) k p.1 * F j p.2 :=
    ou_torus_heat_observable_time_deriv J K t d c F k p.1 p.2
  have hg (p : ℝ × TorusField L) : generator H (fun z => S (p.1, z)) p.2 =
      ∑ j ∈ J, ouHeatPiece t K (d j) (fun l => c l j) k p.1 * generator H (F j) p.2 :=
    ou_torus_heat_generator_sum J K t d c F hF H k p.1 p.2
  simp_rw [he, hg]
  refine Complex.continuous_re.comp (Continuous.add ?_ (continuous_const.mul ?_))
  · exact continuous_finsetSum _ fun j hj => (continuous_const.mul
      ((ou_heat_piece_smooth t K (d j) (fun l => c l j) k).continuous.comp continuous_fst)).mul
        ((hF j hj).continuous.comp continuous_snd)
  · exact continuous_finsetSum _ fun j hj =>
      ((ou_heat_piece_smooth t K (d j) (fun l => c l j) k).continuous.comp continuous_fst).mul
        ((ou_generator_continuous H hH (F j) (hF j hj)).comp continuous_snd)

/-- The spatial gradient energy of the real heat observable is jointly
continuous. -/
public theorem ou_heat_bracket_continuous
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) (d : TorusSite L → ℝ)
    (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j)) (k : ℕ) :
    let S := ouTorusHeatObservable J K t d c F k
    Continuous (fun p : ℝ × TorusField L => ∑ i, (partialAt (fun z => S (p.1, z)) i p.2).re ^ 2) := by
  intro S
  have he (p : ℝ × TorusField L) (i : TorusSite L) :
      partialAt (fun z => S (p.1, z)) i p.2 =
        ∑ j ∈ J, ouHeatPiece t K (d j) (fun l => c l j) k p.1 * partialAt (F j) i p.2 :=
    ou_torus_heat_partial_sum J K t d c F (fun j hj => (hF j hj).differentiable (by simp)) k p.1 i p.2
  simp_rw [he]
  refine continuous_finsetSum _ fun i _ => (Complex.continuous_re.comp
    (continuous_finsetSum _ fun j hj =>
      ((ou_heat_piece_smooth t K (d j) (fun l => c l j) k).continuous.comp continuous_fst).mul
        ((OneForm.smoothPartial (hF j hj) i).continuous.comp continuous_snd))).pow 2

end Phi44.Proofs
