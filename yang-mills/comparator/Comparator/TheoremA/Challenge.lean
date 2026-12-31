import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.PNat.Defs
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Comparator Challenge `TheoremA`

This module states `YMFlowChallenge.theoremA` using Mathlib alone. Its vocabulary is the closure of the declarations
of the project that the statement reaches (56 declarations of 8 files), copied verbatim from the project's sources
by `Comparator/tools/gen_challenge.py`, with the namespace `YMFlow` renamed `YMFlowChallenge` in code (comments are
unchanged, so names in comments are the project's). Each file's declarations sit in their own section, with the
file's `namespace`, `section`, `variable` and `open` commands. Do not edit: regenerate.

The proof is left open here; `Comparator.TheoremA.Solution` supplies it from the project's closed theorem
`YMFlowBridge.theoremA`.
-/

/-! ### From `lean/YMFlow/Defs/Lattice.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

/-- The four coordinate directions (sections/01-results.tex:4, "a four-dimensional discrete torus"); the paper's
`x₁, …, x₄` are `x 0, …, x 3`. -/
abbrev Dir := Fin 4

/-- Points of the lattice with coordinate ring `R` (sections/01-results.tex:4, "four-dimensional discrete
torus"; `R = ℤ` for `ℤ⁴`). -/
abbrev Pt (R : Type) := Dir → R

/-- The link `(x,i)`. sections/02-construction.tex:8: "We write $(x,i)$ for the link from $x$ to $x+e_i$". -/
abbrev Link (R : Type) := Pt R × Dir

/-- Plaquettes `(x,i,j)` with `i < j`: the square `x → x+e_i → x+e_i+e_j → x+e_j → x`
(sections/01-results.tex:9, "the matrix $U(p)$ is the ordered product of $U$ around~$p$"). -/
abbrev Plaq (R : Type) := Pt R × {ij : Dir × Dir // ij.1 < ij.2}

/-- The torus of side `L` (sections/01-results.tex:4, "a four-dimensional discrete torus of side~$L$"). -/
abbrev Torus (L : ℕ+) := ZMod (L : ℕ)

variable {R : Type} [CommRing R]

/-- The unit vector `e_i` (sections/02-construction.tex:8). -/
def unit (i : Dir) : Pt R := Pi.single i 1

/-- The end point `x + e_i` of the link `(x,i)` (sections/02-construction.tex:8). -/
def Link.tgt (e : Link R) : Pt R := e.1 + unit e.2

/-- A coordinate ring together with the absolute value of a coordinate, a natural number: the usual
absolute value on `ℤ`, and on `ZMod L` the absolute value of the representative of least absolute
value. -/
class CoordAbs (R : Type) where
  /-- The absolute value of a coordinate. -/
  cabs : R → ℕ

variable [CoordAbs R]

/-- The projection of `ℤ⁴` onto the torus of side `L`; used for the periodic extension
(sections/02-construction.tex:48). -/
def proj (L : ℕ+) (x : Pt ℤ) : Pt (Torus L) := fun i => (x i : Torus L)

/-- The projection of links, the direction kept (sections/02-construction.tex:48). -/
def projLink (L : ℕ+) (e : Link ℤ) : Link (Torus L) := (proj L e.1, e.2)

/-- The periodic extension to `ℤ⁴` of a field on the torus of side `L` (sections/02-construction.tex:48,
"regarded as a periodic field on~$\Z^4$"; :24, "the periodic extension of~$U$"). -/
def periodic {G : Type} (L : ℕ+) (U : Link (Torus L) → G) : Link ℤ → G :=
  fun e => U (projLink L e)

/-- The translate `θ_x U` with `(θ_x U)_(y,i) = U_(y+x,i)` (sections/02-construction.tex:48, "$\theta_xU$ is
the field translated by~$x$"). A function of the links `X` of `θ_x U` reads the links `X + x` of `U`,
as in sections/05-proofs.tex:99 ("depends on the links $e+x$ if $F$ depends on the links~$e$"). -/
def translate {G : Type} (x : Pt R) (U : Link R → G) : Link R → G :=
  fun e => U (e.1 + x, e.2)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Symmetry.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {R : Type} [CommRing R]

/-- A symmetry `x ↦ σ x + shift` of the lattice (sections/07-large.tex:8). -/
structure Sym (R : Type) where
  /-- The permutation of the coordinates: coordinate `i` of `x` becomes coordinate `perm i`. -/
  perm : Equiv.Perm Dir
  /-- `true` means that coordinate `k` of the image is reflected. -/
  flip : Dir → Bool
  /-- The translation. -/
  shift : Pt R

/-- The sign `±1` of the image coordinate `k` (sections/07-large.tex:8). -/
def Sym.sgn (Θ : Sym R) (k : Dir) : R := if Θ.flip k then -1 else 1

/-- The action on points: `(Θ x)_k = ± x_{perm⁻¹ k} + shift_k` (sections/07-large.tex:8). -/
def Sym.apply (Θ : Sym R) (x : Pt R) : Pt R :=
  fun k => Θ.sgn k * x (Θ.perm.symm k) + Θ.shift k

/-- The image of the link `(x,i)`, as a positively oriented link together with `true` if the
orientation is kept. The link from `x` to `x+e_i` goes to the link from `Θx` to `Θx ± e_j`,
`j = perm i`; if the sign is `-1`, this is the link `(Θx - e_j, j)` traversed backwards (sections/07-large.tex:6-8). -/
def Sym.applyLink (Θ : Sym R) (e : Link R) : Link R × Bool :=
  let j := Θ.perm e.2
  if Θ.flip j then ((Θ.apply e.1 - unit j, j), false) else ((Θ.apply e.1, j), true)

/-- The field `U^Θ` with `U^Θ(x → x') = U(Θx → Θx')` (sections/07-large.tex:8), with
`U(x' → x) = U(x → x')⁻¹` (sections/07-large.tex:6). -/
def Sym.pull {G : Type} [Group G] (Θ : Sym R) (U : Link R → G) : Link R → G :=
  fun e => if (Θ.applyLink e).2 then U (Θ.applyLink e).1 else (U (Θ.applyLink e).1)⁻¹

/-- The reflection `x₄ ↦ -x₄` of `ℤ⁴` (sections/05-proofs.tex:143, "the reflection $x_4\mapsto-x_4$"). -/
def reflect4 : Sym ℤ := ⟨1, fun k => decide (k = 3), 0⟩

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Group.lean` -/

section

section

noncomputable section

open Matrix

namespace YMFlowChallenge

/-- `SU(N)`, the group of unitary `N × N` complex matrices of determinant one (the paper's macro `\SU`,
`macros.tex:8`). -/
abbrev SU (N : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin N) ℂ)

variable {N : ℕ}

/-- `ρ(V) = 1 - N⁻¹ Re tr V` (sections/01-results.tex:7). -/
def rho (V : SU N) : ℝ := 1 - ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N

/-- The Borel sets of `SU(N)`, on which the Haar measure lives (sections/01-results.tex:9). -/
instance : MeasurableSpace (SU N) := borel _

/-- The measurable sets of `SU(N)` are its Borel sets. -/
instance : BorelSpace (SU N) := ⟨rfl⟩

/-- `SU(N)` is compact: every entry of a unitary matrix has absolute value at most one, and
`SU(N)` is the intersection of the closed sets `unitary` and `{det = 1}`. -/
theorem isCompact_specialUnitaryGroup (N : ℕ) :
    IsCompact (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hS : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
      (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ)) ∩
        {A : Matrix (Fin N) (Fin N) ℂ | A.det = 1} :=
    Set.ext fun _ => Matrix.mem_specialUnitaryGroup_iff
  have hdet : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => A.det := continuous_id.matrix_det
  refine hK.of_isClosed_subset ?_ fun A hA => ?_
  · rw [hS]
    exact (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)).inter
      (isClosed_eq hdet continuous_const)
  · have hU := (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
    exact fun i _ j _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)

/-- The conjugate transpose is continuous on `SU(N)`. -/
instance : ContinuousStar (SU N) where
  continuous_star := continuous_induced_rng.mpr continuous_subtype_val.star

/-- The inverse, the conjugate transpose, is continuous on `SU(N)`. -/
instance : ContinuousInv (SU N) where
  continuous_inv := continuous_star

/-- `SU(N)` is a topological group. -/
instance instTopGroupSU : IsTopologicalGroup (SU N) where

/-- `SU(N)` is a compact space. -/
instance instCompactSU : CompactSpace (SU N) :=
  isCompact_iff_compactSpace.mp (isCompact_specialUnitaryGroup N)

/-- `SU(N)` is second countable (a subspace of `Fin N → Fin N → ℂ`). Needed for the Borel sets of
products of copies of `SU(N)`. -/
instance instSecondCountableSU : SecondCountableTopology (SU N) := by
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology
    (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ))

/-- The Haar probability measure of `SU(N)` (sections/01-results.tex:9): Mathlib's Haar measure normalised
by giving the whole group, the compact set `⊤`, mass one. -/
def haarSU (N : ℕ) : MeasureTheory.Measure (SU N) := MeasureTheory.Measure.haarMeasure ⊤

section Det

open NormedSpace Finset

open scoped Matrix.Norms.Frobenius

end Det

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Field.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

variable {R : Type} [CommRing R] {N : ℕ}

/-- A field with values in `G` on the lattice with coordinate ring `R` (sections/01-results.tex:4). -/
abbrev Field (R G : Type) := Link R → G

/-- A gauge transformation, a function from the points to `SU(N)` (sections/01-results.tex:11). -/
abbrev Gauge (R : Type) (N : ℕ) := Pt R → SU N

/-- The gauge action `(gU)(x,i) = g(x) U(x,i) g(x+e_i)⁻¹` (sections/01-results.tex:11). -/
def gaugeAct (g : Gauge R N) (U : Field R (SU N)) : Field R (SU N) :=
  fun e => g e.1 * U e * (g e.tgt)⁻¹

/-- The holonomy `U(p)`, the ordered product around the plaquette `(x,i,j)`:
`U(x,i) U(x+e_i,j) U(x+e_j,i)⁻¹ U(x,j)⁻¹` (sections/01-results.tex:9). -/
def hol (U : Field R (SU N)) (p : Plaq R) : SU N :=
  U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) * (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ *
    (U (p.1, p.2.1.2))⁻¹

/-- A function of the field depends only on the links in `X`: fields which agree on `X` give the
same value (sections/02-construction.tex:48, "a function of the links in~$X$"). -/
def DependsOn {α β : Type} (f : (Link R → α) → β) (X : Set (Link R)) : Prop :=
  ∀ U U', (∀ e ∈ X, U e = U' e) → f U = f U'

/-- Invariance under gauge transformations (sections/02-construction.tex:42, "invariant under gauge
transformations"). -/
def GaugeInv (f : Field R (SU N) → ℝ) : Prop := ∀ g U, f (gaugeAct g U) = f U

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Measure.lean` -/

section

section

noncomputable section

open MeasureTheory

namespace YMFlowChallenge

variable {N : ℕ}

/-- The product of the Haar probability measures over the links of the torus of side `L`
(sections/01-results.tex:9, "$\prod_e\dd U_e$"). -/
def haarField (L : ℕ+) : Measure (Field (Torus L) (SU N)) :=
  Measure.pi fun _ => haarSU N

/-- Wilson's action `∑_p ρ(U(p))`, every plaquette once (sections/01-results.tex:7). -/
def wilsonAction {L : ℕ+} (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p : Plaq (Torus L), rho (hol U p)

/-- Wilson's law (e.wilson) with coupling `β` on the torus of side `L` (sections/01-results.tex:5-9): the
Haar product tilted by `-β ∑_p ρ(U(p))`, i.e. with density
`exp(-β ∑_p ρ(U(p))) / ∫ exp(-β ∑_p ρ)`. The integral is positive and finite for every real `β`
(`integrable_wilsonWeight` below), so Mathlib's convention for a non-integrable density is not used. -/
def wilsonLaw (L : ℕ+) (β : ℝ) : Measure (Field (Torus L) (SU N)) :=
  (haarField L).tilted fun U => -(β * wilsonAction U)

/-- `haarSU N` is a probability measure. -/
theorem isProbabilityMeasure_haarSU (N : ℕ) : IsProbabilityMeasure (haarSU N) := by
  refine ⟨?_⟩
  have h := Measure.haarMeasure_self (G := SU N)
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (SU N)))
  simpa [haarSU] using h

/-- The product of the Haar measures is a probability measure. -/
theorem isProbabilityMeasure_haarField (N : ℕ) (L : ℕ+) :
    IsProbabilityMeasure (haarField (N := N) L) := by
  haveI := isProbabilityMeasure_haarSU N
  unfold haarField
  infer_instance

/-- `ρ` is continuous on `SU(N)`. -/
theorem continuous_rho (N : ℕ) : Continuous (rho : SU N → ℝ) := by
  unfold rho
  exact continuous_const.sub
    ((Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)).div_const _)

/-- Wilson's action is a continuous function of the field on a torus. -/
theorem continuous_wilsonAction (N : ℕ) (L : ℕ+) :
    Continuous (wilsonAction : Field (Torus L) (SU N) → ℝ) := by
  unfold wilsonAction hol
  refine continuous_finsetSum _ fun p _ => (continuous_rho N).comp ?_
  fun_prop

/-- The weight `exp(-β ∑_p ρ(U(p)))` is integrable for the product of Haar measures. -/
theorem integrable_wilsonWeight (N : ℕ) (L : ℕ+) (β : ℝ) :
    Integrable (fun U : Field (Torus L) (SU N) => Real.exp (-(β * wilsonAction U)))
      (haarField L) := by
  haveI := isProbabilityMeasure_haarField N L
  exact (Real.continuous_exp.comp (continuous_neg.comp
    (continuous_const.mul (continuous_wilsonAction N L)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Wilson's law is a probability measure, for every real `β` (the weight is integrable, so
Mathlib's convention for a non-integrable tilt is not used). -/
theorem isProbabilityMeasure_wilsonLaw (N : ℕ) (L : ℕ+) (β : ℝ) :
    IsProbabilityMeasure (wilsonLaw (N := N) L β) := by
  haveI := isProbabilityMeasure_haarField N L
  exact isProbabilityMeasure_tilted (integrable_wilsonWeight N L β)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Correlation.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

open MeasureTheory Filter Topology

open scoped ENNReal

variable {N : ℕ}

/-- The periodic extension of fields on the torus of side `L` to fields on `ℤ⁴` is measurable. -/
theorem measurable_periodic (L : ℕ+) :
    Measurable fun U : Field (Torus L) (SU N) => periodic L U :=
  measurable_pi_lambda _ fun e => measurable_pi_apply (projLink L e)

/-- The image of Wilson's law at `β` on the torus of side `L` under the periodic extension, a
probability measure on the fields of `ℤ⁴` (sections/01-results.tex:20, "a weak limit of the laws
(e.wilson)"; the periodic extension as in sections/02-construction.tex:48). -/
def periodicWilson (N : ℕ) (β : ℝ) (L : ℕ+) : ProbabilityMeasure (Field ℤ (SU N)) :=
  ⟨(wilsonLaw L β).map fun U => periodic L U, by
    haveI := isProbabilityMeasure_wilsonLaw N L β
    exact Measure.isProbabilityMeasure_map (measurable_periodic L).aemeasurable⟩

/-- `μ` is an infinite-volume limit of Wilson's laws at `β` along tori whose sides are multiples of
`L₂` (sections/01-results.tex:20): along some sequence of such sides tending to infinity, the images of
Wilson's laws under the periodic extension converge to `μ` in the topology of `ProbabilityMeasure`
(weak convergence). -/
def IsInfiniteVolumeLimit (N : ℕ) (β : ℝ) (L₂ : ℕ+) (μ : ProbabilityMeasure (Field ℤ (SU N))) :
    Prop :=
  ∃ L : ℕ → ℕ+, (∀ k, (L₂ : ℕ) ∣ (L k : ℕ)) ∧ Tendsto (fun k => (L k : ℕ)) atTop atTop ∧
    Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ)

/-- The continuous part of the paper's `𝒜₊` (sections/05-proofs.tex:143): continuous gauge invariant real
functions of finitely many links whose endpoints satisfy `x₄ ≥ 0`. For the link `(x, i)` this is
`0 ≤ x₄`, because the other endpoint `x + e_i` has the same or a larger fourth coordinate. The
paper's `x₄` is the coordinate `3`. -/
def positiveAlgebra (N : ℕ) : Set (Field ℤ (SU N) → ℝ) :=
  {Ψ | Continuous Ψ ∧ GaugeInv Ψ ∧
    ∃ Y : Finset (Link ℤ), (∀ e ∈ Y, 0 ≤ e.1 3) ∧ DependsOn Ψ ↑Y}

/-- The reflection form `⟨Ψ, Ψ⟩_Θ = E_μ[(ΘΨ) Ψ]` (sections/05-proofs.tex:147), with `(ΘΨ)(U) = Ψ(U^Θ)`
and `U^Θ` the field reflected by `x₄ ↦ -x₄` (`reflect4.pull`, sections/07-large.tex:8). It is used
only on continuous functions (the elements of `positiveAlgebra N`); a continuous function of the field
is bounded, the space of fields being compact, so the integrand is integrable. For other functions
the formula is defined but the integral may take Mathlib's value `0` of a non-integrable function. -/
def reflectionForm (μ : ProbabilityMeasure (Field ℤ (SU N))) (Ψ : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, Ψ (reflect4.pull U) * Ψ U ∂(μ : Measure (Field ℤ (SU N)))

/-- The transfer form `⟨Ψ, TΨ⟩_Θ = E_μ[(ΘΨ) θ_{e₄}Ψ]` (sections/05-proofs.tex:145), `T` the transfer
operator; `θ_{e₄}Ψ` reads the links `e + e₄` (sections/05-proofs.tex:99), which is
`Ψ ∘ translate (unit 3)`. It is used only on continuous functions (the elements of
`positiveAlgebra N`), where the integrand is bounded and continuous, hence integrable. -/
def transferForm (μ : ProbabilityMeasure (Field ℤ (SU N))) (Ψ : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, Ψ (reflect4.pull U) * Ψ (translate (unit 3) U) ∂(μ : Measure (Field ℤ (SU N)))

/-- The statement `ξ(μ) ≥ X`. For `X ≤ 0` it holds. For `X > 0` it says: the supremum of
`E[(ΘΨ) θ_{e₄}Ψ] / E[(ΘΨ) Ψ]` over `Ψ ∈ positiveAlgebra N` with mean zero and positive denominator
is at least `exp(-1/X)`; every `a < exp(-1/X)` is beaten by some such `Ψ`. If there is no such `Ψ`
the statement fails for every `X > 0` (`ξ = 0`); if the supremum is at least `1` it holds for every
`X` (`ξ = ∞`). The only division is by `X > 0`; the quotients are written as products with the
positive denominator, and no logarithm occurs (sections/01-results.tex:20;
sections/05-proofs.tex:147-153). -/
def CorrelationLengthAtLeast (μ : ProbabilityMeasure (Field ℤ (SU N))) (X : ℝ) : Prop :=
  0 < X → ∀ a : ℝ, a < Real.exp (-1 / X) → ∃ Ψ ∈ positiveAlgebra N,
    ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0 ∧ 0 < reflectionForm μ Ψ ∧
      a * reflectionForm μ Ψ < transferForm μ Ψ

/-- The correlation length `ξ(μ) ∈ [0, ∞]`: the supremum of the `X > 0` with `ξ(μ) ≥ X`, and `0` if
there is none. It is `∞` exactly when the supremum of the quotients is at least `1`. For the
infinite-volume limits of Wilson's laws along even sides at `β ≥ 0` this is the number of
sections/01-results.tex:20 defined by the spectrum of the transfer operator, by the argument in the
header of this file; the library proves this in the theorem `XiSpectral`. -/
def correlationLength (μ : ProbabilityMeasure (Field ℤ (SU N))) : ℝ≥0∞ :=
  ⨆ (X : ℝ) (_ : 0 < X ∧ CorrelationLengthAtLeast μ X), ENNReal.ofReal X

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Defs/Scales.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

/-- The exponent `12π²β/(11N²) = β/κ` of (e.Re), with `κ = 11N²/(12π²)` (sections/01-results.tex:16, 41). -/
def oneLoopExponent (N : ℕ) (β : ℝ) : ℝ := 12 * Real.pi ^ 2 * β / (11 * (N : ℝ) ^ 2)

/-- The exit radius `R_e = δ β^{-51/121} exp(12π²β/(11N²))` (sections/01-results.tex:16, "R_e\coloneqq\delta\,
\beta^{-\nf{51}{121}}\exp\Big(\frac{12\pi^2}{11N^2}\,\beta\Big)"). Used only for `δ > 0` and
`β ≥ β̄ > 0`. -/
def exitRadius (N : ℕ) (δ β : ℝ) : ℝ :=
  δ * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)

end YMFlowChallenge

end
end
end

/-! ### From `lean/YMFlow/Statements/TheoremA.lean` -/

section

section

noncomputable section

namespace YMFlowChallenge

open MeasureTheory

open scoped ENNReal

/-- Theorem A for one `N` (sections/01-results.tex:24-26): "There are $c>0$ and $\bar\beta<\infty$,
depending only on~$N$, such that for every $\beta\ge\bar\beta$ and every infinite-volume
limit~$\mu_\beta$, $\xi(\beta)\ge c\,\beta^{-51/121}\exp(\frac{12\pi^2}{11N^2}\beta)$." The limits are
taken along the sides of Theorem t.flow (sections/01-results.tex:20, 32, 45): the multiples of
`L₁ bᴹ`, where `M` is the natural number with `bᴹ ≤ R_e < bᴹ⁺¹`. Here the odd `b ≥ 3`, the multiple
`L₁` of four and `δ` are existential; in the proof they are the block factor of the construction,
`L₀ b^j` and the `δ` of `CoreTheoremA`. -/
def TheoremAFor (N : ℕ) : Prop :=
  ∃ b L₁ : ℕ+, 3 ≤ (b : ℕ) ∧ Odd (b : ℕ) ∧ 4 ∣ (L₁ : ℕ) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ c : ℝ, 0 < c ∧ ∃ βbar : ℝ, 0 < βbar ∧ ∀ β : ℝ, βbar ≤ β → ∃ M : ℕ,
      ((b : ℕ) : ℝ) ^ M ≤ exitRadius N δ β ∧ exitRadius N δ β < ((b : ℕ) : ℝ) ^ (M + 1) ∧
      ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (L₁ * b ^ M) μ →
        ENNReal.ofReal (c * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)) ≤
          correlationLength μ

/-- **Theorem A** (t.xi, sections/01-results.tex:22-28), for every `N ≥ 2`. -/
def TheoremA : Prop := ∀ N : ℕ, 2 ≤ N → TheoremAFor N

end YMFlowChallenge

end
end
end

/-! ## The theorem -/

namespace YMFlowChallenge

/-- **Theorem A** (t.xi, the paper, 01-results.tex:25-31), for every `N ≥ 2`: the statement `YMFlow.TheoremA`
(`lean/YMFlow/Statements/TheoremA.lean`). -/
theorem theoremA :
    TheoremA := by
  sorry

end YMFlowChallenge
