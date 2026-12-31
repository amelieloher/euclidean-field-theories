module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Defs.Compact.Law

/-!
# x.del.diskCost (P2:L3685–3690, L6292–6297)
Disk costs on the actual finite level, with the supremum over omissions
inside the sum. Extended integrals retain the finiteness obligation.
-/

@[expose] public section

namespace SigmaModel.Del

open MeasureTheory Compact
open scoped ENNReal

noncomputable section

variable {R n : ℕ} [NeZero R]

abbrev Spins (R n : ℕ) := Config (Site R R) n

def agreesOff (P : Finset (Site R R)) (q q' : Spins R n) : Prop :=
  ∀ x ∉ P, q x = q' x

def pairCost (f : Spins R n → ℂ) (pair : Measure (Spins R n × Spins R n)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖f z.1 - f z.2‖^2) ∂pair

def DiskPair (μ : Finset (Site R R) → Measure (Spins R n))
    (r : ℕ) (y : Site R R) (pair : Measure (Spins R n × Spins R n)) : Prop :=
  (∀ᵐ z ∂pair, agreesOff (neighbourhood {y} r) z.1 z.2) ∧
  ∃ D D', pair.map Prod.fst ≤ μ D ∧ pair.map Prod.snd ≤ μ D'

def diskCostAt (μ : Finset (Site R R) → Measure (Spins R n))
    (f : Spins R n → ℂ) (r : ℕ) (y : Site R R) : ℝ≥0∞ :=
  ⨆ (pair : Measure (Spins R n × Spins R n)) (_ : DiskPair μ r y pair), pairCost f pair

def diskCost (μ : Finset (Site R R) → Measure (Spins R n))
    (f : Spins R n → ℂ) (r : ℕ) : ℝ≥0∞ :=
  ∑ y, diskCostAt μ f r y

def levelOmission {s : Schedule} {h : s.Valid}
    (F : LawData s h false) (d : Tests) (b : ℤ → ℝ) (i : Fin (s.J+1))
    (D : Finset (s.LevelSite false i)) : Measure (Config (s.LevelSite false i) s.n) :=
  letI := s.levelNeZero h false i
  if D = ∅ then F.LevelLaw d b i else omittedLaw d (b i.val) (F.U i) D


end
end SigmaModel.Del


