module

public import SigmaModel.Defs.Join.Lattice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# L1–L2 (P2:L4158–4171)
Logarithmic double taper and time weights, on a box with a full adjacent layer.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

def joinRadius {p : ℕ} (o x : Site p p) : ℕ :=
  max (x.1 - o.1).valMinAbs.natAbs (x.2 - o.2).valMinAbs.natAbs

/-- Outer support bound, integral and strictly beyond r²/a for a ≥ 2. -/
def joinCutoffOuter (r : ℕ) : ℕ := r * r + 2

def joinCutoff {p : ℕ} (o : Site p p) (a r : ℕ) (x : Site p p) : ℝ :=
  let ρ := joinRadius o x
  let Λ := Real.log ((r : ℝ) / a)
  if ρ ≤ a then 0 else if ρ ≤ r then Real.log ((ρ : ℝ) / a) / Λ
  else max 0 (Real.log ((r : ℝ) ^ 2 / (a * (ρ : ℝ))) / Λ)

def joinCutoffCost {p : ℕ} (χ : Site p p → ℝ) (x : Site p p) : ℝ :=
  6 * Real.sqrt 2 * ∑ i : Fin 2,
    ((χ x - χ (x + step p p i)) ^ 2 + (χ x - χ (x - step p p i)) ^ 2)

/-- The integral of exp(-χ²s) from 0 to T, expressed without a singularity at χ=0. -/
def joinTimeWeight (χ T : ℝ) : ℝ :=
  if χ = 0 then T else (1 - Real.exp (-χ ^ 2 * T)) / χ ^ 2

end
end SigmaModel
