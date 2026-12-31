module

public import YMFlow.M1.Defs.Common

/-!
# Statements 2.14, 2.15 and 2.16 of the working note for M1

`Joint.Stmt` is 2.14 (s:joint), `Hinv.Stmt` 2.15 (s:hinv), `Normal.Stmt` 2.16 (s:normal). Constants in
a fixed order. These are statements; the proofs are in other files.

The individual coordinates of the product space of 2.14 (`Flow.ChainIdx`, `Flow.ChainVal`,
`Flow.chainBase`, `Flow.levelVars`, `Flow.chainCoord`) and the product law with a fixed initial field
(`Flow.chainFrom`), which gives the "explicit kernels" of note:418, were defined here by M1SA and are
now in Defs/Common.lean (M1INT).

The Lean product space differs from the note's in one point: the note takes one space for the last
defined level `m₀`; the library has one space `F.chainSpace j` for every defined level `j`, and
`Joint.Given` says that they are consistent (`chainDrop`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Statement 2.14 (s:joint) -/

namespace Joint

variable {K : Construction N ε}

/-- Statement 2.14(a) for a measure `P` on `F.chainSpace j` whose coordinate `U_0` has the law `μ₀`:
the coordinates `U_0`, `ζ^{(i)}_e`, `ω^{(i)}_z` are mutually independent, `U_0` has the law `μ₀`, each
`ζ^{(i+1)}_e` has the law `noiseLaw` with parameter `β_i`, and each `ω^{(i+1)}_z` is uniform on
`[0,1]`. (`Measure.map` of a non-measurable map is `0`, which is not a probability measure; so the
equalities also say that the coordinates are measurable.) -/
def Indep (F : Flow K) (j : ℕ) (P : Measure (F.chainSpace j))
    (μ₀ : Measure (Field (Torus (F.side 0)) (SU N))) : Prop :=
  iIndepFun (F.chainCoord j) P ∧
  P.map (F.chainCoord j none) = μ₀ ∧
  (∀ (i : Fin j) (e : Link (Torus (F.side (i.1 + 1)))),
    P.map (F.chainCoord j (some ⟨i, Sum.inl e⟩)) = noiseLaw N (F.βs i.1)) ∧
  ∀ (i : Fin j) (z : Site (F.side (i.1 + 1))),
    P.map (F.chainCoord j (some ⟨i, Sum.inr z⟩)) = (volume : Measure unitInterval)

/-- Statement 2.14, `c_j ∈ (0,∞)` and the density of the noise: for every real `γ` the number
`c = ∫ exp(-γ ρ(V)) dV` (Haar probability) is positive, and `noiseLaw N γ` has the density
`c⁻¹ exp(-γ ρ)` with respect to Haar probability. (A Bochner integral of a non-integrable function
is `0`; the claim `0 < c` excludes this.) -/
def NoiseDensity (N : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < ∫ V, Real.exp (-γ * rho V) ∂haarSU N ∧
    noiseLaw N γ = (haarSU N).withDensity fun V =>
      ENNReal.ofReal ((∫ W, Real.exp (-γ * rho W) ∂haarSU N)⁻¹ * Real.exp (-γ * rho V))

/-- The explicit kernels of note:418 for the space of the first `j` levels: (1) the law of `U_j` given
`U_0 = U` (`kernelFrom0`, the composition of the step kernels) is the image of `chainFrom j U` under
`U_j`; (2) under `chainFrom j U` the coordinates are independent with the laws of 2.14(a) and
`U_0 = U` almost surely; (3) the product law is the mixture of the laws `chainFrom j U` over Wilson's
law of `U_0` (in the form of iterated lower integrals); (4) the spaces of the levels are consistent:
the variables of the first `j` levels of the space of `j + k` levels have the product law of the first
`j` levels; (5) the kernel is Borel: `U ↦ chainFrom j U` is measurable and every `κ_{0,j}(U, ·)` is a
probability measure; (6) `E[G(U_j) | U_0] = ∫ G dκ_{0,j}(U_0, ·)` almost surely for every bounded Borel
`G` (the conditional expectation of the note, 2.14(d)).
-/
def Given (F : Flow K) (j : ℕ) (h : F.Def j) : Prop :=
  (∀ U, F.kernelFrom0 j h U = (F.chainFrom j U).map (F.chainU j h)) ∧
  (∀ U, Indep F j (F.chainFrom j U) (Measure.dirac U)) ∧
  (∀ f : F.chainSpace j → ℝ≥0∞, Measurable f →
    ∫⁻ x, f x ∂(F.chainLaw j h) =
      ∫⁻ U, (∫⁻ x, f x ∂(F.chainFrom j U)) ∂(wilsonLaw (F.side 0) (F.βs 0))) ∧
  (∀ (k : ℕ) (hk : F.Def (j + k)), (F.chainLaw (j + k) hk).map (F.chainDrop j k) = F.chainLaw j h) ∧
  Measurable (F.chainFrom j) ∧ (∀ U, IsProbabilityMeasure (F.kernelFrom0 j h U)) ∧
  ∀ G : Field (Torus (F.side j)) (SU N) → ℝ, IsBoundedBorel G →
    condExp (MeasurableSpace.comap (F.chainBase j) inferInstance) (F.chainLaw j h)
        (G ∘ F.chainU j h) =ᵐ[F.chainLaw j h]
      fun x => ∫ V, G V ∂(F.kernelFrom0 j h (F.chainBase j x))

/-- The one-step kernel `κ_m` of Statement 2.15(a) is the law of `U_{m+1}` given `U_m` (Statement 2.14,
note:394): the law of `U_{m+1}` is the mixture of `κ_m(U, ·)` over the law of `U_m`, the joint law of
`(U_m, U_{m+1})` is the law of `U_m` composed with `κ_m`, and it is the law of the pair on the
product space. -/
def Step (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) : Prop :=
  F.law (m + 1) hm1 = (F.law m hm1.prev).bind (F.stepKernel m hm1) ∧
  (∀ f : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) → ℝ≥0∞,
    Measurable f →
      ∫⁻ p, f p ∂(F.jointLaw m hm1) =
        ∫⁻ U, (∫⁻ V, f (U, V) ∂(F.stepKernel m hm1 U)) ∂(F.law m hm1.prev)) ∧
  (F.chainLaw (m + 1) hm1).map (fun x => (F.chainU m hm1.prev x.1, F.chainU (m + 1) hm1 x)) =
    F.jointLaw m hm1

/-- Statement 2.14 (s:joint, note:368-389, with the sentence at note:418): `NoiseDensity` (the numbers
`c_j` and the densities); for every flow and every defined level `j`, on the product space of the
first `j` levels: (a) `Indep` for the product law, with Wilson's law `ν_{β_0, L}` for `U_0`; (b) `U_j`
is a Borel function of the coordinates; (c) the law of `U_j` is `flowLaw` at the level `j`; and the
explicit kernels `Given`; for every step, `Step`. Differences from the note: one space per level `j`
instead of one space for the last level `m₀`, with their consistency in `Given`; `Given` and `Step`
are added because the consumers (2.15, 5.1, 5.4, 6.7, 9.1) use "given `U_0`" and "given `U_m`" in this
sense (note:418); (b) and (c) are the proved lemmas `measurable_chainU`, `chainLaw_map_chainU`, and
the last clause of `Step` is `chainLaw_map_pair`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  NoiseDensity N ∧
  ∀ F : Flow K,
    (∀ (j : ℕ) (h : F.Def j),
      Indep F j (F.chainLaw j h) (wilsonLaw (F.side 0) (F.βs 0)) ∧
      Measurable (F.chainU j h) ∧
      (F.chainLaw j h).map (F.chainU j h) = F.law j h ∧
      Given F j h) ∧
    ∀ (m : ℕ) (hm1 : F.Def (m + 1)), Step F m hm1

end Joint

/-! ## Statement 2.15 (s:hinv) -/

namespace Hinv

/-- Statement 2.15(a): if `U_{m+1}` is defined, then for every gauge transformation `g` of `Λ_m` and
every field `U`, `κ_m(gU, ·)` is the image of `κ_m(U, ·)` under `V ↦ g'V`, `g'(y) = g(by)`. -/
def PartA (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (g : Gauge (Torus (F.side m)) N)
    (U : Field (Torus (F.side m)) (SU N)),
    F.stepKernel m hm1 (gaugeAct g U) =
      (F.stepKernel m hm1 U).map (gaugeAct fun y => g (coarsePt (F.side_succ hm1) y))

/-- Statement 2.15(b): for every defined level `m`, the law of `U_m` is invariant under every gauge
transformation and every symmetry of `Λ_m`, and `H_m(gU) = H_m(U)`, `H_m(U^Θ) = H_m(U)` for every
field `U`. -/
def PartB (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    (∀ g : Gauge (Torus (F.side m)) N, (F.law m hm).map (gaugeAct g) = F.law m hm) ∧
    (∀ Θ : Sym (Torus (F.side m)),
      (F.law m hm).map (fun U : Field (Torus (F.side m)) (SU N) => Θ.pull U) = F.law m hm) ∧
    GaugeInv (F.energyAt m hm) ∧ SymInv (F.energyAt m hm)

/-- Statement 2.15 (s:hinv, note:391-416): `PartA ∧ PartB`. No difference from the note. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartA N ε K ∧ PartB N ε K

end Hinv

/-! ## Statement 2.16 (s:normal) -/

namespace Normal

/-- Statement 2.16 (s:normal, note:422-446, with the paragraph note:448). The constants of the note are
`c = K.c`, `C' = K.C` (the proof keeps them; stronger than "some `c`, `C'`") and `C'_j`. For every flow
and defined level `m` (the last included) there are admissible data `d` for `H_m` with coefficient
`β_m` and the constants `K.c`, `K.C`, `C'_j` whose family is the normalized family `a'_Y`
(`F.Wterm m hm`) and whose `E` and `τ` are those fixed for the flow, and:
the torus sum of `a'_Y` is `W̃_m = F.Wt m hm`; `K̃_m = F.Kt m hm` is the kernel of `d`; the coefficient of
the form `D²W'(1)` (`coverForm`) at `(e, e')` is the second derivative `d.W.hessian e e'` used by the
kernel (two encodings of `D²W'(1)` in the library); (a) `a'_Y(1) = 0`; (b) for every `j ≥ 1`
the coefficients of `D^jW'(1)` converge absolutely and the form is invariant under translations and
the 384 point symmetries; (c) for `m = 0`: `E = 0`, the torus sum is Wilson's action, and
`D²W'(1)[A, A] = ‖curl A‖²`; and `c ≤ 1 ≤ C` (proved in the note inside (c); it says that the canonical
family satisfies part (ii) with `K = K_0`). Differences from the note: the three bridges
(`F.Wt`, `F.Kt`, `hessian`) are added because the library defines `W̃_m`, `K̃_m` and the two forms
separately; the absolute convergence in (b) is stated (the note says it in parentheses) so that the
invariance is not that of the default value `0`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.c ≤ 1 ∧ 1 ≤ K.C ∧
  ∃ C'j : ℕ → ℝ, (∀ j, 0 < C'j j) ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    ∃ d : AdmissibleData N K.c K.C C'j (F.side m) (F.βs m) (F.energyAt m hm),
      d.W.a = F.Wterm m hm ∧ d.E = (F.adm m hm).E ∧ d.τ = (F.adm m hm).τ ∧
      (∀ U, F.Wt m hm U = torusSum (F.Wterm m hm) U) ∧
      F.Kt m hm = d.W.kernel ∧
      (∀ (e e' : Link ℤ) (X Y : Lie N),
        coverForm (F.Wterm m hm) 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y) ∧
      (∀ Y, F.Wterm m hm Y 1 = 0) ∧
      (∀ (j : ℕ) (hj : 1 ≤ j), (∀ es, CoverFormSummable (F.Wterm m hm) j es) ∧
        (coverForm (F.Wterm m hm) j hj).TransInv ∧ (coverForm (F.Wterm m hm) j hj).SymInv) ∧
      (m = 0 → (∀ X, d.E X = 0) ∧
        (∀ U : Field (Torus (F.side m)) (SU N), torusSum (F.Wterm m hm) U = wilsonAction U) ∧
        ∀ A : Link ℤ →₀ Lie N, (coverForm (F.Wterm m hm) 2 one_le_two).evalFin ![A, A] =
          ∑ p ∈ plaqAround A.support, ‖curl (⇑A) p‖ ^ 2)

end Normal

end YMFlow
