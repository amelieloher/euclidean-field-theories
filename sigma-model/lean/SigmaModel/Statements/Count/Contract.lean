module

public import SigmaModel.Defs.Count.Update
public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Statements.Bg.Complex.CauchyDisc
public import SigmaModel.Statements.Obs.Scales

/-!
# l.count.contract (L6965–L6971, L6973–L7041)

The old coefficients and the new coefficients have fixed geometric keys. Scalar tests of the
output jets allow use of `Bg.CauchyDisc` without a Banach-space-valued Cauchy formula.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Holomorphy of the tested smooth jets and signed coefficients on a disk, L7030–L7032.
The only smooth jets tested are on the open domain of their graph. -/
def CountRemainder.Holomorphic {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    (u : ℝ) (r : ℕ) (f : ℂ → CountRemainder n G) (D : Set ℂ) : Prop :=
  (∀ (choose : Bool) o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
    ∀ m ≤ r, ∀ A : Fin m → G → Skew n,
      DiffContOnCl ℂ (fun z => iteratedFDeriv ℝ m
        (fun v => (if choose then (f z).foldedSmooth else (f z).periodSmooth) o P E
          (rotateSpins A v q)) 0 (fun j => Pi.single j 1)) D) ∧
  (∀ o P E q, (∀ e ∈ E, ‖Periods.plane.diff q e‖ < 4 * u) →
    ∀ m ≤ r, ∀ A : Fin m → Lattice → Skew n,
      DiffContOnCl ℂ (fun z => iteratedFDeriv ℝ m
        (fun v => (f z).bulkSmooth o P E (rotateSpins A v q)) 0 (fun j => Pi.single j 1)) D) ∧
  (∀ P J q, DiffContOnCl ℂ (fun z => (f z).foldedCover P J q) D ∧
    DiffContOnCl ℂ (fun z => (f z).periodCover P J q) D) ∧
  (∀ P J q, DiffContOnCl ℂ (fun z => (f z).bulkCover P J q) D)

/-- The differentiability which the norm presupposes (the field `smooth` of
`TermFamily.IsRegular`), for the three smooth lists. -/
def CountRemainder.IsSmooth {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G) (r : ℕ) (u : ℝ)
    (e : CountRemainder n G) : Prop :=
  (∀ o P E q, (∀ f ∈ E, ‖T.diff q f‖ < 4 * u) → ∀ (m : ℕ) (A : Fin m → G → Skew n),
    ContDiffAt ℝ r (fun z : Fin m → ℝ => e.foldedSmooth o P E (rotateSpins A z q)) 0 ∧
    ContDiffAt ℝ r (fun z : Fin m → ℝ => e.periodSmooth o P E (rotateSpins A z q)) 0) ∧
  ∀ o P E q, (∀ f ∈ E, ‖Periods.plane.diff q f‖ < 4 * u) →
    ∀ (m : ℕ) (A : Fin m → Lattice → Skew n),
    ContDiffAt ℝ r (fun z : Fin m → ℝ => e.bulkSmooth o P E (rotateSpins A z q)) 0

/-- Admitted lists have it, so the hypothesis costs nothing. -/
theorem CountRemainder.Admitted.isSmooth {n : ℕ} {G : Type} [AddCommGroup G]
    {e : CountRemainder n G} {T : Periods G} {sym : Finset (Bool × Bool × Bool)}
    {s : StepScales n} {i r : ℕ} {p B w : ℝ} (h : e.Admitted T sym s i r p B w) :
    e.IsSmooth T r (s.u i) :=
  ⟨fun o P E q hq m A => ⟨h.2.1.smooth o P E q hq m A, h.2.2.1.smooth o P E q hq m A⟩,
    fun o P E q hq m A => h.1.smooth.smooth o P E q hq m A⟩

/-- l.count.contract (L6965-L6971, L7030-L7040), repaired: the two outputs are differentiable. -/
def CountContract.Stmt : Prop :=
  ∀ {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (U : Periods G) (U' : Periods G') (s : StepScales n) (i : ℕ),
    (∀ j ∈ ({i, i + 1} : Set ℕ), 0 < s.δ j ∧ 0 < s.ω j) →
    ∀ (a b : CountRemainder n G) (F : CountRemainder n G → CountRemainder n G'),
      let dist := (b - a).atLevel U s i 7 32
      let f := fun z : ℂ => F (a.line (b - a) z)
      dist < ∞ → (F a).IsSmooth U' 7 (s.u (i + 1)) → (F b).IsSmooth U' 7 (s.u (i + 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ R : ℝ, 0 < R → ENNReal.ofReal R * dist ≤ 1 →
        CountRemainder.Holomorphic U' (s.u (i + 1)) 7 f (Metric.ball (t : ℂ) R) ∧
        ∀ z ∈ Metric.sphere (t : ℂ) R,
          (f z).atLevel U' s (i + 1) 7 64 ≤ ENNReal.ofReal (1 / 2)) →
      (F b - F a).atLevel U' s (i + 1) 7 64 ≤ ENNReal.ofReal (1 / 2) * dist

end SigmaModel
