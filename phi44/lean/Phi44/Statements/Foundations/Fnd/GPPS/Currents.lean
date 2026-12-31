module

public import Phi44.Defs.S9.FiniteVolume
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finsupp.Basic

/-! # Finite-volume current expansion

Source page numbers throughout this directory refer to the supplied GPPS preprint. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.GPPS

/-- GPPS §3.1, pp. 19–20. Unordered bonds. Diagonal weights are set to zero. -/
abbrev Edge (V : Type) := Sym2 V

/-- GPPS §3.1, p. 19. A finite-volume current, extended by zero to the ambient graph. -/
abbrev Current (V : Type) := Edge V →₀ ℕ

/-- GPPS §3.1, p. 19. The number of current endpoints at a vertex. -/
noncomputable def degree {V : Type} (n : Current V) (x : V) : ℕ := by
  classical
  exact n.sum fun e k => if x ∈ e ∧ ¬ e.IsDiag then k else 0

/-- GPPS §3.1, pp. 19–20. The moment at ordinary vertices. The optional ghost exponent
is inferred by parity since the ghost spin is one. -/
abbrev Moment (V : Type) := V → ℕ

/-- GPPS §3.1, pp. 19–20. Equality of sources away from the ghost. -/
def HasSources {V : Type} (U : Finset V) (A : Moment V) (n : Current (Option V)) : Prop :=
  ∀ x ∈ U, degree n (some x) % 2 = A x % 2

/-- GPPS (3.2) and §3.5.2, pp. 20 and 28. The product of bond factors, with a
zero factor for a used diagonal bond. -/
noncomputable def bondWeight {V : Type} (K : Edge V → ℝ≥0) (n : Current V) : ℝ≥0∞ := by
  classical
  exact n.prod fun e k => if e.IsDiag then 0 else (K e : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)

/-- GPPS §3.3, p. 23. Restrict a coupling to a volume which may contain the ghost. -/
noncomputable def cutCoupling {V : Type} (K : Edge (Option V) → ℝ≥0) (U : Finset V)
    (ghost : Bool) : Edge (Option V) → ℝ≥0 := by
  classical
  exact fun e => if ∀ z ∈ e, z.elim (ghost = true) (· ∈ U) then K e else 0

/-- GPPS (1.2), p. 3, at the coupling and mass of phi44.tex, line 2701.
The reference potential has GPPS parameters g/4 and (8 + λ)/2. -/
noncomputable def singleWeight (g lam : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(g / 4) * s ^ 4 - ((8 + lam) / 2) * s ^ 2))

/-- GPPS (1.2), p. 3. The normalized one-spin reference law. -/
noncomputable def singleLaw (g lam : ℝ) : Measure ℝ :=
  (∫⁻ s, singleWeight g lam s)⁻¹ • volume.withDensity (singleWeight g lam)

/-- GPPS (3.2), p. 20. The kth reference-spin moment. -/
noncomputable def singleMoment (g lam : ℝ) (k : ℕ) : ℝ :=
  ∫ s, s ^ k ∂singleLaw g lam

/-- GPPS (3.2), p. 20. The source-restricted current weight. The parity condition
makes every spin moment in the product an even moment. -/
noncomputable def currentWeight {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) (n : Current (Option V)) : ℝ≥0∞ := by
  classical
  exact if HasSources U A n then
    bondWeight (cutCoupling K U ghost) n *
      ∏ x ∈ U, ENNReal.ofReal (singleMoment g lam (degree n (some x) + A x))
  else 0

/-- GPPS (3.1) and §3.3, pp. 20 and 24. Sum of the weights with moment A. -/
noncomputable def currentMass {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) : ℝ≥0∞ :=
  ∑' n, currentWeight g lam U ghost K A n

/-- GPPS (1.3)–(1.4), p. 3. The finite-volume Gibbs density with the ghost spin pinned
at one, on the ordinary sites of the finite volume. -/
noncomputable def spinWeight {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (φ : U → ℝ) : ℝ≥0∞ := by
  classical
  let ψ : Option U → ℝ := fun x => x.elim 1 φ
  let S : Finset (Option U × Option U) := Finset.univ.filter fun p => p.1 ≠ p.2
  exact (∏ x : U, singleWeight g lam (φ x)) *
    ENNReal.ofReal (Real.exp ((∑ p ∈ S,
      (cutCoupling K U ghost s((p.1.map Subtype.val), (p.2.map Subtype.val)) : ℝ) *
        ψ p.1 * ψ p.2) / 2))

/-- GPPS (1.4), p. 3. The normalized finite-volume spin law. -/
noncomputable def spinLaw {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) : Measure (U → ℝ) :=
  (∫⁻ φ, spinWeight g lam U ghost K φ)⁻¹ • volume.withDensity (spinWeight g lam U ghost K)

/-- GPPS (3.1), p. 20. Spin monomial indexed by a local moment. -/
noncomputable def monomial {V : Type} (U : Finset V) (A : Moment V) (φ : U → ℝ) : ℝ :=
  ∏ x : U, φ x ^ A x

/-- GPPS (1.3)–(1.4), p. 3. The finite-volume density with an arbitrary real
field on the ordinary vertices, using each ordinary bond once. -/
noncomputable def signedSpinWeight {V : Type} (g lam : ℝ) (U : Finset V)
    (J : Edge V → ℝ≥0) (h : U → ℝ) (φ : U → ℝ) : ℝ≥0∞ := by
  classical
  let pairs : Finset (U × U) := Finset.univ.filter fun p => p.1 ≠ p.2
  exact (∏ x : U, singleWeight g lam (φ x)) *
    ENNReal.ofReal (Real.exp ((∑ p ∈ pairs,
      (J s(p.1.val, p.2.val) : ℝ) * φ p.1 * φ p.2) / 2 + ∑ x : U, h x * φ x))

/-- GPPS (1.4), p. 3. The normalized spin law for a real field. -/
noncomputable def signedSpinLaw {V : Type} (g lam : ℝ) (U : Finset V)
    (J : Edge V → ℝ≥0) (h : U → ℝ) : Measure (U → ℝ) :=
  (∫⁻ φ, signedSpinWeight g lam U J h φ)⁻¹ •
    volume.withDensity (signedSpinWeight g lam U J h)

/-- GPPS (3.2), p. 20. The real current weight, with the sign of each ghost
coefficient retained in its bond power. -/
noncomputable def signedCurrentWeight {V : Type} (g lam : ℝ) (U : Finset V)
    (J : Edge V → ℝ≥0) (h : U → ℝ) (A : Moment V) (n : Current (Option V)) : ℝ := by
  classical
  let K : Edge (Option V) → ℝ := Sym2.lift ⟨
    (fun a b => match a, b with
      | some x, some y => J s(x, y)
      | some x, none | none, some x => if hx : x ∈ U then h ⟨x, hx⟩ else 0
      | none, none => 0),
    (by
      intro a b
      cases a <;> cases b <;> simp [Sym2.eq_swap])⟩
  exact if HasSources U A n then
    (n.prod fun e k =>
      if e.IsDiag ∨ ¬ (∀ z ∈ e, z.elim True (· ∈ U)) then 0
      else K e ^ k / (k.factorial : ℝ)) *
      ∏ x ∈ U, singleMoment g lam (degree n (some x) + A x)
  else 0

/-- Phi44.tex lines 76 and 2701–2703. Each unordered interior lattice bond
has coupling one and all other coordinates are zero. -/
noncomputable def latticeInteriorCoupling (U : Finset Site) (e : Edge (Option Site)) : ℝ≥0 :=
  ∑ x ∈ U, ∑ k : Fin 4,
    if e = s(some x, some (x + unitVec k)) ∧ x + unitVec k ∈ U then 1 else 0

/-- GPPS Remark 3.2, p. 21, and phi44.tex lines 2701–2703. The real ghost
coefficient adds the exterior spins at incident neighbors to the field h. -/
noncomputable def latticeGhostField (U : Finset Site) (η : Field) (h : ℝ) (x : Site) : ℝ :=
  h + ∑ k : Fin 4,
    ((if x + unitVec k ∈ U then 0 else η (x + unitVec k)) +
     (if x - unitVec k ∈ U then 0 else η (x - unitVec k)))

/-- GPPS (3.2), p. 20, specialized to phi44.tex lines 76 and 2701–2703.
The nonnegative current adapter is used at zero external field with
nonnegative exterior spins. For real fields and exterior spins use
latticeGhostField and signedSpinLaw. -/
noncomputable def latticeCoupling (U : Finset Site) (η : Field) : Edge (Option Site) → ℝ≥0 :=
  fun e => latticeInteriorCoupling U e + ∑ x ∈ U,
    if e = s(some x, none) then
      Real.toNNReal (latticeGhostField U η 0 x)
    else 0

/-- GPPS Definition 2.4 and Proposition 2.6, pp. 9–10, use a growing positive
exterior. Phi44.tex lines 2773–2781 use the constant r^(1/4) on the exterior
of the box of radius r. -/
noncomputable def plusBoundary (r : ℕ) : Field := fun _ => (r : ℝ) ^ (1 / 4 : ℝ)

end Phi44.GPPS

namespace Phi44

open GPPS

/-- GPPS Proposition 3.1, pp. 20–21, equations (3.1)–(3.2), proved there by
absolutely convergent Taylor expansion and evenness of the reference law.
For positive quartic coefficient and nonnegative finite couplings, the
spin monomial is integrable and its expectation is the moment-current sum
divided by the positive, finite sourceless sum. The real-field identity
uses summable real weights. Remark 3.2 identifies the
specification restricted to its volume with the real-field spin law
(phi44.tex lines 2701–2703). The nonnegative specialization is also
recorded for the plus and free current laws. -/
def GPPSCurrentExpansion.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ,
    IsProbabilityMeasure (singleLaw g lam) ∧ (∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam)) ∧
    (∀ (V : Type) (U : Finset V) (ghost : Bool) (K : Edge (Option V) → ℝ≥0) (A : Moment V),
      IsProbabilityMeasure (spinLaw g lam U ghost K) ∧
      Integrable (monomial U A) (spinLaw g lam U ghost K) ∧
      0 < currentMass g lam U ghost K 0 ∧ currentMass g lam U ghost K 0 < ⊤ ∧
      currentMass g lam U ghost K A < ⊤ ∧
      (∫ φ, monomial U A φ ∂spinLaw g lam U ghost K) =
        (currentMass g lam U ghost K A / currentMass g lam U ghost K 0).toReal) ∧
    (∀ (U : Finset Site) (η : Field), (∀ x ∉ U, 0 ≤ η x) →
      IsProbabilityMeasure (specification g lam 0 U η) ∧
      (specification g lam 0 U η).map (restrictTo U) =
        spinLaw g lam U true (latticeCoupling U η)) ∧
    (∀ (V : Type) (U : Finset V) (J : Edge V → ℝ≥0) (h : U → ℝ) (A : Moment V),
      IsProbabilityMeasure (signedSpinLaw g lam U J h) ∧
      Integrable (monomial U A) (signedSpinLaw g lam U J h) ∧
      Summable (signedCurrentWeight g lam U J h A) ∧
      Summable (signedCurrentWeight g lam U J h 0) ∧
      0 < (∑' n, signedCurrentWeight g lam U J h 0 n) ∧
      (∫ φ, monomial U A φ ∂signedSpinLaw g lam U J h) =
        (∑' n, signedCurrentWeight g lam U J h A n) /
          (∑' n, signedCurrentWeight g lam U J h 0 n)) ∧
    ∀ (U : Finset Site) (η : Field) (h : ℝ),
      IsProbabilityMeasure (specification g lam h U η) ∧
      (specification g lam h U η).map (restrictTo U) =
        signedSpinLaw g lam U (fun e => latticeInteriorCoupling U (e.map some))
          (fun x => latticeGhostField U η h x)

end Phi44
