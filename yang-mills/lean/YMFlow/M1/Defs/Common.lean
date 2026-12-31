module

public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Family
public import Mathlib.Probability.Independence.Basic

/-!
# Objects shared by several statements of Theorem M1

The four authors of the statements (jobs M1SA-M1SD) defined these objects in their own files; two of
them were defined twice (`chainFrom` by M1SA and M1SC; the plaquette `p + j e_4` and `F_j` by M1SA and
M1SD), and the others are used by statements of several sections. They are defined here once, and
every statement uses these definitions.

* `adSU` (Statement 2.10; M1SA, proposal 3): conjugation `X ↦ V X V⁻¹` on `𝔰𝔲(N)`.
* The coordinates of the product space of Statement 2.14 (`Flow.ChainIdx`, `Flow.ChainVal`,
  `Flow.chainBase`, `Flow.levelVars`, `Flow.chainCoord`) and the product law started at a fixed field
  `Flow.chainFrom` (M1SA, proposal 2; the same object as M1SC's `Flow.chainFrom`, without its unused
  argument `F.Def j`). Used by 2.14, 5.1, 9.1.
* `IsBoundedBorel`, `linksWithin`, `PlaqWithin` (M1SC): bounded Borel functions, the links and the
  plaquettes with all end points in a set of points. Used by 5.2, 5.3, 5.11, 5.13, 8.4.
* The plaquette observables (M1SA 9.1, M1SB 4.18, M1SD 8.8, 8.9; M1SD, proposal 3): `plaqJ`
  (`p + j e_4`), `plane12`, `plaqFn` (`F_j`), `plaqSign`, `curlTest` (`curl* 1_p`), `curlCov` (the covariance of
  `curl a` at two plaquettes), `gammaM` (`γ_m(j)`), `expM` (`E_M`), `covM` (`cov_M`).
* The decompositions of 6.4 (M1SD, proposal 1): `Decomp.append`, `torusDecompOf`,
  `LocalTerms.coverDecomp`. Used by 6.4 and through it by 6.5, 6.10, 6.16, 8.7. The terms
  of `torusDecompOf` are never replaced; a term whose function is not local in `Y` is declared to depend
`LocalTerms.coverDecomp`. Used by 6.4 and through it by 6.5, 6.10, 6.16, 8.7. The terms
* `LocalVar.val`, `localEval` (6.13, 6.14, 8.2):
  the value of a local polynomial (Definition 6.12) at a fine and a coarse field.
* `zeroTree` (M1SD): a fine field with the links of the tree set to zero. Used by 6.10, 6.11, 6.13.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Conjugation on `𝔰𝔲(N)` (Statement 2.10) -/

/-- `V X V⁻¹ = V X V*` is again traceless and skew-Hermitian. -/
theorem adSU_mem (V : SU N) (X : Lie N) :
    (V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ) ∈ lieSub N := by
  have hX : X.mat ∈ lieSub N := (X : ↥(lieSub N)).2
  obtain ⟨hs, ht⟩ := hX
  have hV : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  refine ⟨?_, ?_⟩
  · rw [star_mul, star_mul, star_star, hs, neg_mul, mul_neg, mul_assoc]
  · rw [Matrix.trace_mul_comm, ← mul_assoc, hV, one_mul, ht]

/-- The adjoint action `Ad_V X = V X V⁻¹` of `V ∈ SU(N)` on `𝔰𝔲(N)` (note, Statement 2.10,
"`L(VXV⁻¹) = V L(X) V⁻¹`"); `V⁻¹ = V*` on the unitary group. -/
def adSU (V : SU N) (X : Lie N) : Lie N :=
  ⟨(V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ), adSU_mem V X⟩

/-! ## The coordinates of the joint realization (Statement 2.14) -/

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The level `0` is always defined. -/
theorem def_zero : F.Def 0 := ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- The individual coordinates of the product space `F.chainSpace j` of Statement 2.14: `none` is the
field `U_0`; `some ⟨i, inl e⟩` is the noise variable `ζ^{(i+1)}_e` at the link `e` of `Λ_{i+1}`;
`some ⟨i, inr z⟩` is the choice coordinate `ω^{(i+1)}_z`, `z ∈ Σ_{i+1}` (a point or a link of
`Λ_{i+1}`). -/
abbrev ChainIdx (j : ℕ) : Type :=
  Option (Σ i : Fin j, Link (Torus (F.side (i.1 + 1))) ⊕ Site (F.side (i.1 + 1)))

/-- The space of values of a coordinate: the fields of `Λ_0`, `SU(N)`, or `[0,1]`. -/
def ChainVal {j : ℕ} : F.ChainIdx j → Type
  | none => Field (Torus (F.side 0)) (SU N)
  | some ⟨_, Sum.inl _⟩ => SU N
  | some ⟨_, Sum.inr _⟩ => unitInterval

/-- The Borel σ-algebras of the coordinates. -/
instance chainValMeas {j : ℕ} : (k : F.ChainIdx j) → MeasurableSpace (F.ChainVal k)
  | none => (inferInstance : MeasurableSpace (Field (Torus (F.side 0)) (SU N)))
  | some ⟨_, Sum.inl _⟩ => (inferInstance : MeasurableSpace (SU N))
  | some ⟨_, Sum.inr _⟩ => (inferInstance : MeasurableSpace unitInterval)

/-- The coordinate `U_0` of `F.chainSpace j`. -/
def chainBase : (j : ℕ) → F.chainSpace j → Field (Torus (F.side 0)) (SU N)
  | 0, x => x
  | j + 1, x => chainBase j x.1

/-- The variables `(ζ^{(i+1)}, ω^{(i+1)})` of the block average number `i + 1`, `i < j`, in
`F.chainSpace j`. -/
def levelVars : (j : ℕ) → (i : Fin j) → F.chainSpace j →
    Field (Torus (F.side (i.1 + 1))) (SU N) × Ω (F.side (i.1 + 1))
  | 0, i, _ => i.elim0
  | j + 1, i, x => Fin.lastCases (motive := fun i : Fin (j + 1) =>
      Field (Torus (F.side (i.1 + 1))) (SU N) × Ω (F.side (i.1 + 1))) x.2
      (fun i' => levelVars j i' x.1) i

/-- The individual coordinates of `F.chainSpace j` (Statement 2.14(a)): `U_0`, `ζ^{(i+1)}_e`,
`ω^{(i+1)}_z`. -/
def chainCoord (j : ℕ) : (k : F.ChainIdx j) → F.chainSpace j → F.ChainVal k
  | none, x => F.chainBase j x
  | some ⟨i, Sum.inl e⟩, x => (F.levelVars j i x).1 e
  | some ⟨i, Sum.inr z⟩, x => (F.levelVars j i x).2 z

/-- The product law of Statement 2.14 with the first factor (Wilson's law) replaced by the Dirac mass
at the field `U` of `Λ_0`: the law of the variables of the first `j` block averages started at
`U_0 = U` ("given `U_0`", note:418; Statement 5.1, note:1067, 1076). Defined for every `j`; it is
used where `U_j` is defined. (Defined by M1SA as `Joint.chainFrom` and by M1SC as `Flow.chainFrom`
with an argument `F.Def j`; the two definitions are the same product.) -/
def chainFrom : (j : ℕ) → Field (Torus (F.side 0)) (SU N) → Measure (F.chainSpace j)
  | 0, U => Measure.dirac U
  | j + 1, U => (chainFrom j U).prod
      ((noiseField N (F.side (j + 1)) (F.βs j)).prod (omegaLaw (F.side (j + 1))))

end Flow

/-! ## Bounded Borel functions; links and plaquettes inside a set of points -/

/-- A bounded real Borel function (note:1087, 1108, 1999): measurable for the product σ-algebra of the
fields, and bounded. -/
def IsBoundedBorel {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- The links of a torus with both endpoints in the set `P` (note:1087, 1108, 1255). -/
def linksWithin {L : ℕ+} (P : Pt (Torus L) → Prop) : Set (Link (Torus L)) := {e | P e.1 ∧ P e.tgt}

/-- The plaquette `p` has all four vertices in `P` (note:1253, 1292, 1824): both endpoints of each of
its four links lie in `P`. -/
def PlaqWithin {R : Type} [CommRing R] (P : Pt R → Prop) (p : Plaq R) : Prop :=
  ∀ k : Fin 4, P (p.links k).1 ∧ P (p.links k).tgt

/-! ## The plaquette observables (Statements 4.18, 8.8, 8.9, 9.1, 9.7) -/

/-- The orientation of the plaquettes in the plane of `e_1` and `e_2` (directions `0` and `1` of
`Dir`) (note, 4.18, 8.9, 9.1). -/
def plane12 : {ij : Dir × Dir // ij.1 < ij.2} := ⟨((0 : Dir), (1 : Dir)), by decide⟩

/-- The plaquette `p + j e_4`, `p` the plaquette at the origin in the plane of `e_1`, `e_2`
(`e_4` is the direction `3`) (note, 8.9, 9.1). -/
def plaqJ (j : ℕ) : Plaq ℤ := ((j : ℤ) • unit (3 : Dir), plane12)

/-- `F_j(U) = ρ(U(p + j e_4))`, a function of the four links of `p + j e_4` (note, 8.9, 9.1). -/
def plaqFn (j : ℕ) (U : Field ℤ (SU N)) : ℝ := rho (hol U (plaqJ j))

/-- The signs of the four links of a plaquette in `curl` (`Plaq.links` order: `+, +, -, -`). -/
def plaqSign : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The test field `curl* 1_p`, so that `(curl A)(p) = ⟨curl* 1_p, A⟩` (note:980, 1953). -/
def curlTest (p : Plaq ℤ) : Field ℤ ℝ := curlStar fun q => if q = p then (1 : ℝ) else 0

/-- `E[(curl a)(p)(curl a)(p')]` for the real centred Gaussian field `a` with covariance kernel `Γ`:
`Σ_{s,s'} ±Γ(p_s, p'_{s'})` over the four links of each plaquette (a finite sum). -/
def curlCov (Γ : Kern) (p p' : Plaq ℤ) : ℝ :=
  ∑ s : Fin 4, ∑ s' : Fin 4, plaqSign s * plaqSign s' * Γ (p.links s) (p'.links s')

/-- `γ_m(j) = E[(curl a)(p)(curl a)(p + je_4)]` for the real centred Gaussian field `a` with the
covariance kernel of `C_m = C_{K_m}` (note, 8.9; the object of 4.18 at `p`, `p + je_4`). -/
def gammaM (p : BlockParams) (m j : ℕ) : ℝ :=
  curlCov (covKernel (Kseq p m).transInv) (plaqJ 0) (plaqJ j)

/-- `E_M[G] = E[G(Ũ_M)]` with `Ũ_M` the periodic extension of `U_M` to the links of `ℤ⁴`
(note, 8.8). -/
def expM {K : Construction N ε} (F : Flow K) (M : ℕ) (hM : F.Def M) (G : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, G (periodic (F.side M) U) ∂(F.law M hM)

/-- `cov_M[G, G'] = E_M[GG'] - E_M[G] E_M[G']` (note, 8.9, 9.1). -/
def covM {K : Construction N ε} (F : Flow K) (M : ℕ) (hM : F.Def M) (G G' : Field ℤ (SU N) → ℝ) : ℝ :=
  expM F M hM (fun U => G U * G' U) - expM F M hM G * expM F M hM G'

/-! ## Decompositions of torus sums and of formal sums on `ℤ⁴` (Definition 2.18; Statement 6.4) -/

/-- The union of two decompositions: the terms of `d₁` and those of `d₂` (note, proof of 6.4(c):
"The decomposition of `S̄_m(exp(sA))` is the union of the two"). -/
def Decomp.append {R : Type} [CommRing R] [DecidableEq R] (d₁ d₂ : Decomp R N) : Decomp R N where
  ι := d₁.ι ⊕ d₂.ι
  term := Sum.elim d₁.term d₂.term
  supp := Sum.elim d₁.supp d₂.supp
  dep := by
    rintro (i | i)
    · exact d₁.dep i
    · exact d₂.dep i

/-- The decomposition of `A ↦ κ Σ_{x ∈ Λ} Σ_Y a_Y(θ_x per exp(λA))` on the torus of side `L` into the
terms `(x, Y)` (note, 6.4(c): "the decompositions into the terms `ē_Y ∘ θ_x` of Statement 2.17(a) and
`β_m a'_Y ∘ θ_x` of Statement 2.16"). The term `(x, Y)` is `κ a_Y(θ_x per exp(λA))` for every family;
no term is set to zero. The support is `torusImage t.1 t.2` for local terms
(`a_Y` depends only on the links of `Y`) and `Finset.univ` otherwise. Support-indexed bounds, such as
(e.everyfield) (`everyFieldSum`), use this declared support. The families of 2.16 and 2.17
are local, so their supports are the images `torusImage x Y`. -/
def torusDecompOf (L : ℕ+) (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (κ lam : ℝ) :
    Decomp (Torus L) N := by
  classical
  exact
  { ι := Pt (Torus L) × Finset (Link ℤ)
    term := fun t A => κ * torusTerm (a t.2) t.1 (expField (lam • A))
    supp := fun t =>
      if DependsOn (a t.2) (t.2 : Set (Link ℤ)) then torusImage t.1 t.2 else Finset.univ
    dep := by
      intro t
      by_cases h : DependsOn (a t.2) (t.2 : Set (Link ℤ))
      · intro A A' hA
        simp only [h, if_true] at hA
        show κ * torusTerm (a t.2) t.1 (expField (lam • A)) =
          κ * torusTerm (a t.2) t.1 (expField (lam • A'))
        congr 1
        apply torusTerm_dependsOn h t.1
        intro e he
        simp only [expField, Pi.smul_apply, hA e he]
      · intro A A' hA
        simp only [h, if_false, Finset.coe_univ] at hA
        have hAA : A = A' := funext fun e => hA e (Set.mem_univ e)
        rw [hAA] }

/-- The terms of `torusDecompOf` are the terms `κ a_Y(θ_x per exp(λA))` for every family. -/
theorem torusDecompOf_term (L : ℕ+) (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (κ lam : ℝ)
    (t : Pt (Torus L) × Finset (Link ℤ)) (A : Field (Torus L) (Lie N)) :
    (torusDecompOf L a κ lam).term t A = κ * torusTerm (a t.2) t.1 (expField (lam • A)) := rfl

/-- The formal sum `A ↦ Σ_{x ∈ ℤ⁴} Σ_X a_X(θ_x exp(λA))` of a family with part (i) of Definition
d.admissible, decomposed into its terms `(x, X)`, each a function of the links `X + x` (note, 6.4(d):
"its formal sum on `ℤ⁴`"). Its derivatives are the termwise sums `Decomp.formalDirDeriv`. -/
def LocalTerms.coverDecomp {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (lam : ℝ) : Decomp ℤ N where
  ι := Pt ℤ × Finset (Link ℤ)
  term := fun t A => W.a t.2 (translate t.1 (expField (lam • A)))
  supp := fun t => shiftLinks t.1 t.2
  dep := by
    intro t A A' hA
    apply W.dep t.2
    intro e he
    have hm : (e.1 + t.1, e.2) ∈ (shiftLinks t.1 t.2 : Set (Link ℤ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp he))
    simp only [translate, expField, Pi.smul_apply, hA _ hm]

/-! ## Fine fields which vanish on the tree (Statements 6.10, 6.11, 6.13) -/

/-- The fine field `A` with the links of the tree `𝒯` set to zero: the projection onto the fields
which vanish on `𝒯`, whose coordinates are the "fine coordinates outside `𝒯`" (note, 6.10, 6.11). -/
def zeroTree (b : ℕ) {L : ℕ+} (A : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) :=
  fun e => if inTreeT b e then 0 else A e

/-! ## Local polynomials as functions of a fine and a coarse field (Statements 6.13, 6.14, 8.2) -/

/-- The value of a variable of a local polynomial (Definition 6.12) at the fine field `A` and the
coarse field `B`: the coordinate `⟨t_a, A_e⟩` of the fine field at a link `e ∉ 𝒯`, or `⟨t_a, B_f⟩`
of the coarse field, in the orthonormal basis `t_a = lieBasis N a` (the coordinates of
`Poly.toLocal`). -/
def LocalVar.val {b : ℕ} {Lc Lf : ℕ+} (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    LocalVar b Lc Lf N → ℝ
  | .inl p => inner ℝ (lieBasis N p.2) (A p.1.1)
  | .inr p => inner ℝ (lieBasis N p.2) (B p.1)

/-- The local polynomial `f` as a function of a fine and a coarse field. -/
def localEval {b : ℕ} {Lc Lf : ℕ+} (f : MvPolynomial (LocalVar b Lc Lf N) ℝ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  MvPolynomial.eval (LocalVar.val A B) f

end YMFlow
