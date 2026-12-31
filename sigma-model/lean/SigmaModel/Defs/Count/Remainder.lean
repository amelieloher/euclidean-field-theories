module

public import SigmaModel.Defs.Step.Prefix

/-!
# x.s16.remainders (L6949–L6963, L6976–L6982, L7060–L7062)

The coefficient lists use the keys of `TermFamily` and `WeightFamily` on the plane and on the
period. The regular density class supplies their locality, support, smoothness and measurability.
The extended nonnegative norm is also defined for differences and for arbitrary complex inputs.
-/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- The paper separates folded terms and discrepancies (L6957); here the distance for the
runs is the maximum of the bulk norm and the norm of the whole torus list, with folded lists zero.
The linear contraction is used for the whole torus list, since `Contract` holds on the
plane and on all tori. -/
structure CountRemainder (n : ℕ) (G : Type) where
  bulkSmooth : TermFamily ℂ n Lattice
  bulkCover : WeightFamily ℂ n Lattice
  foldedSmooth : TermFamily ℂ n G
  foldedCover : WeightFamily ℂ n G
  periodSmooth : TermFamily ℂ n G
  periodCover : WeightFamily ℂ n G

namespace CountRemainder

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The smooth family in the density after adding the discrepancies. -/
def smooth (e : CountRemainder n G) : TermFamily ℂ n G := e.foldedSmooth + e.periodSmooth

/-- The signed family in the density after adding the discrepancies. -/
def cover (e : CountRemainder n G) : WeightFamily ℂ n G := e.foldedCover + e.periodCover

instance : Sub (CountRemainder n G) :=
  ⟨fun a b => ⟨a.bulkSmooth - b.bulkSmooth, a.bulkCover - b.bulkCover,
    a.foldedSmooth - b.foldedSmooth, a.foldedCover - b.foldedCover,
    a.periodSmooth - b.periodSmooth, a.periodCover - b.periodCover⟩⟩

/-- The coefficient ray used in the Cauchy estimate. -/
def line (a v : CountRemainder n G) (z : ℂ) : CountRemainder n G :=
  ⟨a.bulkSmooth + z • v.bulkSmooth, a.bulkCover + z • v.bulkCover,
    a.foldedSmooth + z • v.foldedSmooth, a.foldedCover + z • v.foldedCover,
    a.periodSmooth + z • v.periodSmooth, a.periodCover + z • v.periodCover⟩

/-- The sum of the derivative suprema from `Periods.JetLe`. Unbounded jets give infinity. -/
noncomputable def jet {𝕜 : Type} [RCLike 𝕜] (T : Periods G) (r : ℕ)
    (u : ℝ) (o : G) (X : Finset (EdgeOf G)) (f : Config G n → 𝕜) : ℝ≥0∞ :=
  ⨅ N : {N : ℝ // T.JetLe r u o X f N}, ENNReal.ofReal N.val

/-- The anchored weighted norm of the smooth list. -/
noncomputable def smoothNorm {𝕜 : Type} [RCLike 𝕜] {J : Type} [AddCommGroup J] (T : Periods J)
    (r M : ℕ) (u s : ℝ) (F : TermFamily 𝕜 n J) : ℝ≥0∞ :=
  ⨆ o, ∑' p : Finset J × Finset (EdgeOf J),
    ENNReal.ofReal (Real.exp (s * T.load M p.1)) * jet T r u o p.2 (F o p.1 p.2)

open Classical in
/-- The site weighted norm of the cover list. -/
noncomputable def coverNorm {J : Type} [AddCommGroup J] (T : Periods J)
    (M : ℕ) (s : ℝ) (K : WeightFamily ℂ n J) : ℝ≥0∞ :=
  ⨆ x, ∑' p : Finset J × Finset (EdgeOf J),
    if x ∈ p.1 then
      ENNReal.ofReal (Real.exp (s * T.load M p.1)) * (⨆ q, ‖K p.1 p.2 q‖ₑ)
    else 0

/-- L6953–L6957, with amplitudes of the level `i = N - k`. The norms are used with positive
amplitudes. The difference norm is the same formula evaluated at the difference of the lists. -/
noncomputable def norm (T : Periods G) (r M : ℕ) (u s δ ω : ℝ)
    (e : CountRemainder n G) : ℝ≥0∞ :=
  max (max (smoothNorm Periods.plane r M u s e.bulkSmooth)
      (max (smoothNorm T r M u s e.foldedSmooth) (smoothNorm T r M u s e.periodSmooth)) /
      ENNReal.ofReal δ)
    (max (coverNorm Periods.plane M s e.bulkCover)
      (max (coverNorm T M s e.foldedCover) (coverNorm T M s e.periodCover)) / ENNReal.ofReal ω)

/-- Real coefficients inside the complex remainder space. Restoration preserves real
coefficients when all sampling data are real. -/
def IsReal (e : CountRemainder n G) : Prop :=
  (∀ o P E q, (e.bulkSmooth o P E q).im = 0) ∧
  (∀ P J q, (e.bulkCover P J q).im = 0) ∧
  (∀ o P E q, (e.foldedSmooth o P E q).im = 0 ∧ (e.periodSmooth o P E q).im = 0) ∧
  (∀ P J q, (e.foldedCover P J q).im = 0 ∧ (e.periodCover P J q).im = 0)

/-- The zero-volume bulk of a remainder. -/
def bulk (e : CountRemainder n G) : BulkPart ℂ n := ⟨0, e.bulkSmooth, e.bulkCover⟩

/-- The linear conditions of L6976, with the quantitative bounds at the requested order and
exponent. The coefficients themselves are complex, and the observation strength is real. -/
def IsAdmissible (T : Periods G) (sym : Finset (Bool × Bool × Bool)) (r M : ℕ)
    (u s δ ω w : ℝ) (e : CountRemainder n G) : Prop :=
  e.bulk.IsRegular sym r M u s δ ω ∧
    e.foldedSmooth.IsRegular T r M u s δ ∧ e.periodSmooth.IsRegular T r M u s δ ∧
    e.foldedCover.IsRegular T M u s ω ∧ e.periodCover.IsRegular T M u s ω ∧
    e.bulk.Agrees T w e.smooth e.cover

/-- The real data and complex remainder in L6963, with the volume term factored out. -/
noncomputable def density [Fintype G] (T : Periods G) (K : StepRules) (i : ℕ) (b u : ℝ)
    (e : CountRemainder n G) : Config G n → ℂ :=
  T.densityForm K.geom i K.sym b u (K.poly i) 0 e.smooth e.cover

end CountRemainder

/-- The scaled norm at level `i` expressed with the existing scale functions. -/
noncomputable def CountRemainder.atLevel {n : ℕ} {G : Type} [AddCommGroup G]
    (e : CountRemainder n G) (T : Periods G) (s : StepScales n) (i r : ℕ) (p : ℝ) : ℝ≥0∞ :=
  e.norm T r (s.M i) (s.u i) p (s.δ i) (s.ω i)

/-- The domain of the step, with the same geometry, symmetry, affine and period agreement
conditions over the entire complex disk (L6976). -/
def CountRemainder.Admitted {n : ℕ} {G : Type} [AddCommGroup G]
    (e : CountRemainder n G) (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    (s : StepScales n) (i r : ℕ) (p B w : ℝ) : Prop :=
  e.IsAdmissible T sym r (s.M i) (s.u i) p (B * s.δ i) (B * s.ω i) w

end SigmaModel
