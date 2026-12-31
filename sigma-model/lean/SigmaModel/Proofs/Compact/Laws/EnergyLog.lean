module

public import SigmaModel.Statements.Compact.Laws
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # CompactEnergyLog (P2:L918–925, L1878)
The initial energy and the negative logarithm of an observation factor
are smooth on the ambient chart. -/

public section

open SigmaModel.Compact

namespace SigmaModel

private theorem smooth_torusEnergy {R n : ℕ} [NeZero R] (b τ : ℝ) :
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
      (normalizedExtension (torusEnergy (n := n) (t := R) (w := R) b))
      (ambientChart (chart τ)) := by
  classical
  have hh (x : Site R R) :
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun v : Site R R → Amb n => hat (v x))
        (ambientChart (chart τ)) := by
    intro v hv
    obtain ⟨hv, _⟩ := hv
    have he := (contDiff_apply ℝ (Amb n) (n := ((⊤ : ENat) : WithTop ENat)) x).contDiffAt (x := v)
    exact (((contDiffAt_norm ℝ (hv x)).comp v he).inv
      (norm_ne_zero_iff.mpr (hv x)) |>.smul he).contDiffWithinAt
  have hs (x y : Site R R) :
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
        (fun v : Site R R → Amb n => b / 2 * ‖hat (v x) - hat (v y)‖ ^ 2)
        (ambientChart (chart τ)) :=
    contDiffOn_const.mul ((contDiff_norm_sq ℝ).comp_contDiffOn ((hh x).sub (hh y)))
  have hsum : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun v : Site R R → Amb n =>
      ∑ i : Fin 2, ∑ x ∈ bondsMeeting (Finset.univ : Finset (Site R R)) i,
        b / 2 * ‖hat (v x) - hat (v (x + step R R i))‖ ^ 2)
      (ambientChart (chart τ)) := by
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun x _ => hs x _
  apply hsum.congr
  intro v hv
  obtain ⟨hv, _⟩ := hv
  simp only [normalizedExtension, dite_eq_left hv, torusEnergy, energyOn, bondEnergy, unitSpin]

theorem CompactEnergyLog.proof : CompactEnergyLog.Stmt := by
  intro n R _ _ _ τ b _ _ Z hpos hs
  have hz : ∀ v ∈ ambientChart (chart τ), normalizedExtension Z v ≠ 0 := by
    intro v hv
    obtain ⟨hv, hchart⟩ := hv
    rw [normalizedExtension, dite_eq_left hv]
    exact (hpos _ hchart).ne'
  have hl := hs.log hz
  constructor
  · apply (((smooth_torusEnergy (n := n) (R := R) b τ).sub hl).div_const b).congr
    intro v hv
    obtain ⟨hv, _⟩ := hv
    simp only [normalizedExtension, dite_eq_left hv, initialEnergy]
  · apply (hl.neg.div_const b).congr
    intro v hv
    obtain ⟨hv, _⟩ := hv
    simp only [normalizedExtension, dite_eq_left hv]

end SigmaModel

