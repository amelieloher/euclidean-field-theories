module

public import SigmaModel.Defs.Tilt.Reference
public import SigmaModel.Defs.Entropy.Polynomial
public import SigmaModel.Defs.Spin.Amplitude
public import SigmaModel.Statements.Entropy.Moments

/-!
# x.tilt.profile, u.tilt.trace, u.tilt.pathsum (P2:L5225–5229,L5400–5405,L5622,L5739)
Occurrence indices are the offsets on the plane, even when their images on
a small period coincide. The target is the Euclidean product space.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

def placed {R R' : ℕ} (L j : ℕ) (x : Site R R) (a : Site 0 0) : Site R' R' :=
  (((L^j * x.1.val : ℕ) : ZMod R') + (a.1.valMinAbs : ZMod R'),
   ((L^j * x.2.val : ℕ) : ZMod R') + (a.2.valMinAbs : ZMod R'))

def profile {Ω : Type*} {R R' n : ℕ} (L j : ℕ) (A : Finset (Site 0 0))
    (X : Ω → Site R' R' → Amb n) (x : Site R R) (ω : Ω) :
    EuclideanSpace ℝ (A × Fin n) :=
  WithLp.toLp 2 fun a => X ω (placed L j x a.1) a.2

def test {Ω : Type*} {R R' n : ℕ} (L j : ℕ) (A : Finset (Site 0 0))
    (X : Ω → Site R' R' → Amb n) (u : A × Fin n → ℝ)
    (x : Site R R) (ω : Ω) : ℝ :=
  ∑ a : A × Fin n, u a * profile L j A X x ω a

def complexTest {Ω : Type*} {R R' n : ℕ} (L j : ℕ) (A : Finset (Site 0 0))
    (X : Ω → Site R' R' → Amb n) (u : A × Fin n → ℂ)
    (x : Site R R) (ω : Ω) : ℂ :=
  ∑ a : A × Fin n, u a * (profile L j A X x ω a : ℂ)

/-- Average over the sites of `D` of the absolute difference of the expectations of `f x` under `T`
and under `P`. P2:L5291–5293. -/
def meanGap {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P T : Measure Ω) (D : Finset (Site R R)) (f : Site R R → Ω → ℝ) : ℝ :=
  (∑ x ∈ D, |(∫ z, f x z ∂T) - (∫ z, f x z ∂P)|) / D.card

/-- Average over the sites of `D` of the positive part of the expectation of `f x` under `T` minus
that under `P`. P2:L5355, L5376–5379. -/
def positiveGap {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P T : Measure Ω) (D : Finset (Site R R)) (f : Site R R → Ω → ℝ) : ℝ :=
  (∑ x ∈ D, max ((∫ z, f x z ∂T) - (∫ z, f x z ∂P)) 0) / D.card

/-- Evaluation of the paper's actual microscopic profile in the Cal run. -/
def runProfile {s : Compact.Schedule} (hs : s.Valid) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (x : s.LevelSite true (Fin.last s.J))
    (z : Cal.Run s true) : EuclideanSpace ℝ (A × Fin s.n) :=
  profile s.L j A (fun r => r.X hs (Cal.levelAt s j hj)) x z

def runTest {s : Compact.Schedule} (hs : s.Valid) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    (x : s.LevelSite true (Fin.last s.J)) (z : Cal.Run s true) : ℝ :=
  ∑ a, u a * runProfile hs j hj A x z a

/-- Coefficientwise moment discrepancy of a homogeneous power. The sum over
occurrences retains multiplicities even for repeated coordinates. -/
def momentPolynomial {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [Fintype D]
    (P T : Measure Ω) (f : Ω → EuclideanSpace ℝ D) (m : ℕ) :
    MvPolynomial D ℝ :=
  ∑ a : Fin m → D,
    MvPolynomial.C ((∫ z, ∏ i, f z (a i) ∂T) - (∫ z, ∏ i, f z (a i) ∂P)) *
      ∏ i, MvPolynomial.X (a i)

/-- The spins of the run at level `j` on the window of offsets `A` placed at the anchor `x`
(`V_x`). P2:L5739. -/
def spinWindow {s : Compact.Schedule} (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (x : s.LevelSite true (Fin.last s.J))
    (z : Cal.Run s true) : Config A s.n :=
  fun a => z.v (Cal.levelAt s j hj) (placed s.L j x a)

theorem measurable_runProfile {s : Compact.Schedule} (hs : s.Valid) (j : ℕ)
    (hj : j ≤ s.J) (A : Finset (Site 0 0)) (x : s.LevelSite true (Fin.last s.J)) :
    Measurable (runProfile hs j hj A x) := by
  unfold runProfile profile Cal.Run.X Cal.average Cal.Run.q
  fun_prop

theorem measurable_runTest {s : Compact.Schedule} (hs : s.Valid) (j : ℕ)
    (hj : j ≤ s.J) (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    (x : s.LevelSite true (Fin.last s.J)) :
    Measurable (runTest hs j hj A u x) := by
  unfold runTest runProfile profile Cal.Run.X Cal.average Cal.Run.q
  fun_prop

end
end SigmaModel.Tilt
