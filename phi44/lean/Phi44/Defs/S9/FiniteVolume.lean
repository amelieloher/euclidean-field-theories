module

public import Phi44.Defs.P1.Gibbs
public import Phi44.Defs.S7.FirstEnergy

/-!
# Finite volume: site data, torus Gibbs measures with a field, the pressure (paper, Section 9.1, lines 2699–2754)

Paper `paper/phi44.tex`, lines 2699–2712 and 2744–2754.

* `SiteData X`: masses `λ_x`, fields `h_x` and bond couplings `s_{x,x+e_k}` (line 2701: "We also allow masses `λ_x` and fields
  `h_x` which depend on the site, and products `-s_{xy}φ(x)φ(y)` with `s_{xy} ∈ [0,1]`"). The bond `{x, x+e_k}` carries
  `bond x k`. `SiteData.uniform λ h` is the model of `e.gibbs` with the field `h` (all `s = 1`).
* `bondEnergy D φ x k = ½(φ(x+e_k)² + φ(x)²) − s_{x,x+e_k} φ(x)φ(x+e_k)`. At `s = 1` it is `½(∇_kφ(x))²`
  (`bondEnergy_uniform`). Each site has eight bonds, so the bonds give every spin the term `4φ(x)² = 8φ(x)²/2`, and the energy
  is the paper's (line 2700: one-spin potential `gφ⁴/4 + (8+λ)φ²/2 − hφ`, bonds `−φ(x)φ(y)`), up to terms in the exterior spins
  only, which cancel in the normalisation.
* `dataLocalEnergy g D U`, `dataSpecification g D U η`: the energy of the spins in a finite `U ⊆ ℤ⁴` with their bonds to the
  exterior neighbours, and the Gibbs measure in `U` with exterior spins `η` (line 2703). At uniform data they are
  `Phi44.localEnergy` and `Phi44.specification` of Part I (`dataLocalEnergy_uniform`, `dataSpecification_uniform`).
* `dataTorusEnergy`, `dataTorusGibbs`: the same on the torus of side `N`.
* `torusFieldEnergy N λ g h = gibbsEnergy N λ g − h∑_xφ(x)` and `torusGibbsField N λ g h`, the paper's `E_{M,λ,h}` on the torus
  of side `N = L` (line 2705); at `h = 0` it is `torusGibbs` of Section 7 (`torusGibbsField_zero`). `torusPartition`,
  `torusPressure N λ g h = p_M(λ, h)`: "the logarithm of the partition function divided by `L⁴`" (line 2705).
* `pressure g λ h = p(λ, h)`: the limit of the torus pressures as the side grows (line 2752). A literal limit (`limUnder`,
  a literal construction); every statement that reads it asserts the convergence
  (`Phi44.ExtremalMeasures.Stmt`; background `Phi44.PressureLimit.Stmt`, proof at lines 2750–2752).
* `zeroBoxEnergy g λ h r`, `zeroBoxPressure g λ h r`: the energy and the pressure in the box `U_r = [-r, r]⁴` with zero
  exterior spins (lines 2750, 2789); `Phi44.PressureLimit.Stmt` asserts that they converge to `pressure g λ h` as well.
* `periodize N φ`: "We identify fields on the torus with periodic fields on `ℤ⁴`" (line 2705); `torusLaw μ` is the image of a
  law of torus fields.
* `l1Dist`, `distToExterior U y = d(y)`, the graph distance from `y` to `Uᶜ` (line 2703); `IsExteriorNeighbour`,
  `ExteriorBoundedBy U η ρ`: the exterior spins (at the exterior neighbours of `U`) are bounded by `ρ` (line 2719).
* `IsSmallestTemperedGibbs`: `γ` is a smallest tempered Gibbs measure `γ⁻` (Lemma 9.2, line 2756), the counterpart of
  `Phi44.IsLargestTemperedGibbs` of Part I. Ruling D7: `γ^±` are not Lean objects; statements quantify over every measure
  with the property, and Lemma 9.2 (`Phi44.ExtremalMeasures.Stmt`) asserts existence and uniqueness.

`dataSpecification`, `dataTorusGibbs` and `torusGibbsField` are normalised literal formulas (the zero measure
where the normaliser is infinite), `torusPartition` a Bochner integral and `torusPressure` its logarithm. For `g > 0` all are
the paper's objects (background `Phi44.DataGibbsIsProbability.Stmt`); the numbered statements that read them assert the
condition (finite positive normaliser, `HasGibbsDensity`, or `IsProbabilityMeasure`) where they read them.
* `IsTranslationInvariant μ`, `IsMixing μ` (line 2905: covariances of local functions with finite second moments and the
  translates of others tend to zero).
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- Site data of Section 9.1 (line 2701): masses `λ_x`, fields `h_x`, and the coupling `s_{x,x+e_k}` of the bond
`{x, x+e_k}` as `bond x k`. -/
structure SiteData (X : Type*) where
  /-- The mass `λ_x`. -/
  mass : X → ℝ
  /-- The external field `h_x`. -/
  field : X → ℝ
  /-- The coupling `s_{x,x+e_k}` of the bond `{x, x+e_k}`. -/
  bond : X → Fin 4 → ℝ

namespace SiteData

variable {X : Type*}

/-- The data of `e.gibbs` with mass `λ` and field `h`: `λ_x = λ`, `h_x = h`, every `s_{xy} = 1`. -/
def uniform (lam h : ℝ) : SiteData X := ⟨fun _ => lam, fun _ => h, fun _ _ => 1⟩

/-- The data have `(λ_x, h_x) ∈ Ω` at every site and `s_{xy} ∈ [0, 1]` on every bond (Lemma 9.1, line 2719). -/
def IsIn (D : SiteData X) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ x, (D.mass x, D.field x) ∈ Ω) ∧ ∀ x k, D.bond x k ∈ Set.Icc (0 : ℝ) 1

end SiteData

/-! ### Finite sets of `ℤ⁴` -/

/-- The energy of the bond `{x, x+e_k}`: `½(φ(x+e_k)² + φ(x)²) − s_{x,x+e_k} φ(x)φ(x+e_k)`. -/
def bondEnergy (D : SiteData Site) (φ : Field) (x : Site) (k : Fin 4) : ℝ :=
  (φ (x + unitVec k) ^ 2 + φ x ^ 2) / 2 - D.bond x k * φ x * φ (x + unitVec k)

/-- The energy of the spins in the finite set `U`, with their bonds to the exterior neighbours (lines 2700–2703). The bond
`{x, x+e_k}` is counted at `x` if `x ∈ U`, and at `x+e_k` if only `x+e_k ∈ U`, as in `Phi44.localEnergy`. -/
def dataLocalEnergy (g : ℝ) (D : SiteData Site) (U : Finset Site) (φ : Field) : ℝ :=
  ∑ x ∈ U, ((∑ k, (bondEnergy D φ x k +
      if x - unitVec k ∈ U then 0 else bondEnergy D φ (x - unitVec k) k)) +
    D.mass x / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - D.field x * φ x)

/-- The Boltzmann weight `exp(−H_U)` of the spins `ζ` in `U` with exterior `η`. -/
def dataWeight (g : ℝ) (D : SiteData Site) (U : Finset Site) (η : Field) (ζ : U → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-dataLocalEnergy g D U (glue U ζ η)))

/-- The Gibbs measure in the finite set `U` with exterior spins `η` and site data `D` (line 2703): the law on `Field` equal to
`η` off `U`, whose spins in `U` have the density `exp(−H_U)/Z` with respect to Lebesgue measure on `ℝ^U`. -/
def dataSpecification (g : ℝ) (D : SiteData Site) (U : Finset Site) (η : Field) : Measure Field :=
  (∫⁻ ζ, dataWeight g D U η ζ)⁻¹ • (volume.withDensity (dataWeight g D U η)).map fun ζ => glue U ζ η

/-- The graph (`ℓ¹`) distance `|x − y|_1` on `ℤ⁴`. -/
def l1Dist (x y : Site) : ℕ := ∑ k, (x k - y k).natAbs

/-- `d(y)`: the graph distance from `y` to the complement of the finite set `U` (line 2703). It is `0` off `U`. -/
def distToExterior (U : Finset Site) (y : Site) : ℕ := sInf {n | ∃ z, z ∉ U ∧ l1Dist y z = n}

/-- `z` is an exterior neighbour of `U`: `z ∉ U` and `z` has a neighbour in `U`. -/
def IsExteriorNeighbour (U : Finset Site) (z : Site) : Prop :=
  z ∉ U ∧ ∃ k, z + unitVec k ∈ U ∨ z - unitVec k ∈ U

/-- The exterior spins of `U` are bounded by `ρ` (line 2719): `|η(z)| ≤ ρ` at every exterior neighbour `z` of `U`. -/
def ExteriorBoundedBy (U : Finset Site) (η : Field) (ρ : ℝ) : Prop :=
  ∀ z, IsExteriorNeighbour U z → |η z| ≤ ρ

/-! ### Tori -/

section Torus

variable (N : ℕ) [NeZero N]

/-- The energy on the torus of side `N` with site data `D` (lines 2700–2701), every bond `{x, x+e_k}` counted once. -/
def dataTorusEnergy (g : ℝ) (D : SiteData (TorusSite N)) (φ : TorusField N) : ℝ :=
  ∑ x, ((∑ k, ((φ (x + unitSite k) ^ 2 + φ x ^ 2) / 2 - D.bond x k * φ x * φ (x + unitSite k))) +
    D.mass x / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - D.field x * φ x)

/-- The Gibbs measure on the torus of side `N` with site data `D`: density `exp(−dataTorusEnergy)/Z`. -/
def dataTorusGibbs (g : ℝ) (D : SiteData (TorusSite N)) : Measure (TorusField N) :=
  (volume : Measure (TorusField N)).tilted fun φ => -dataTorusEnergy N g D φ

/-- The energy of `e.gibbs` on the torus with the further term `−h∑_xφ(x)` (line 2700). -/
def torusFieldEnergy (mass g h : ℝ) (φ : TorusField N) : ℝ := gibbsEnergy N mass g φ - h * ∑ x, φ x

/-- The Gibbs measure on the torus of side `N` at mass `λ`, coupling `g` and field `h`; its expectation is the paper's
`E_{M,λ,h}` (line 2705) for `N = L`. -/
def torusGibbsField (mass g h : ℝ) : Measure (TorusField N) :=
  (volume : Measure (TorusField N)).tilted fun φ => -torusFieldEnergy N mass g h φ

/-- The partition function `∫ exp(−H) dφ` on the torus (Lebesgue measure). -/
def torusPartition (mass g h : ℝ) : ℝ := ∫ φ, Real.exp (-torusFieldEnergy N mass g h φ)

/-- The pressure `p_M(λ, h)`: the logarithm of the partition function divided by `L⁴` (line 2705), for `L = N`. -/
def torusPressure (mass g h : ℝ) : ℝ := Real.log (torusPartition N mass g h) / (N : ℝ) ^ 4

/-- A field on the torus as a periodic field on `ℤ⁴` (line 2705). -/
def periodize (φ : TorusField N) : Field := fun x => φ fun k => ((x k : ℤ) : ZMod N)

/-- The law on `Field` of the periodic field of a law of torus fields. -/
def torusLaw (μ : Measure (TorusField N)) : Measure Field := μ.map (periodize N)

end Torus

/-- The pressure `p(λ, h) = lim p_M(λ, h)` as the side of the torus grows (line 2752): a literal limit, the junk value of
`limUnder` where the limit does not exist. Every statement that reads it asserts the convergence. -/
def pressure (g mass h : ℝ) : ℝ := limUnder atTop fun N : ℕ => torusPressure (N + 1) mass g h

/-- The energy of the spins `ζ` in the box `U_r = [-r, r]⁴` of side `2r + 1` (line 2767) with zero exterior spins, at mass
`λ`, coupling `g` and field `h` (lines 2746, 2750): `Phi44.localEnergy` at the field equal to `ζ` in `U_r` and to `0` outside.
The bonds to the exterior contribute `φ(x)²/2` each, so every spin keeps the term `8φ(x)²/2` of the one-spin potential. -/
def zeroBoxEnergy (g lam h : ℝ) (r : ℕ) (ζ : box r → ℝ) : ℝ :=
  localEnergy g lam h (box r) (glue (box r) ζ 0)

/-- The pressure in the box `U_r` with zero exterior spins (lines 2750, 2789): the logarithm of the partition function
`∫ exp(−H) dζ` (Lebesgue measure on `ℝ^{U_r}`) divided by `|U_r|`. A literal formula; the statements that read it assert
`HasGibbsDensity (zeroBoxEnergy g λ h r)` (background `Phi44.PressureLimit.Stmt`). -/
def zeroBoxPressure (g lam h : ℝ) (r : ℕ) : ℝ :=
  Real.log (∫ ζ : box r → ℝ, Real.exp (-zeroBoxEnergy g lam h r ζ)) / ((box r).card : ℝ)

/-! ### The smallest tempered Gibbs measure, translation invariance, mixing -/

/-- `γ` is the smallest tempered Gibbs measure at mass `λ` and zero field for the stochastic order (line 2756). Not turned
into an object: statements quantify over every such `γ`. -/
def IsSmallestTemperedGibbs (g lam : ℝ) (γ : Measure Field) : Prop :=
  IsTemperedGibbs g lam 0 γ ∧ ∀ γ', IsTemperedGibbs g lam 0 γ' → StochasticLE γ γ'

/-- `μ` is invariant under the translations of `ℤ⁴`. -/
def IsTranslationInvariant (μ : Measure Field) : Prop := ∀ a : Site, μ.map (shiftField a) = μ

/-- `μ` is mixing (line 2905): for measurable functions `F`, `F'` of finitely many spins with finite second moments,
`cov(F, F'_x) → 0` as `|x| → ∞`, where `F'_x = F' ∘ (φ ↦ φ(· + x))` is the translate of `F'`. -/
def IsMixing (μ : Measure Field) : Prop :=
  ∀ (s s' : Finset Site) (F : (s → ℝ) → ℝ) (F' : (s' → ℝ) → ℝ), Measurable F → Measurable F' →
    MemLp (fun φ => F (restrictTo s φ)) 2 μ → MemLp (fun φ => F' (restrictTo s' φ)) 2 μ →
    Tendsto (fun x : Site =>
      (∫ φ, F (restrictTo s φ) * F' (restrictTo s' (shiftField x φ)) ∂μ) -
        (∫ φ, F (restrictTo s φ) ∂μ) * ∫ φ, F' (restrictTo s' (shiftField x φ)) ∂μ) cofinite (𝓝 0)

/-! ### Checks of the definitions -/

/-- At `s = 1` the bond energy is `½(∇_kφ(x))²`. -/
theorem bondEnergy_uniform (lam h : ℝ) (φ : Field) (x : Site) (k : Fin 4) :
    bondEnergy (SiteData.uniform lam h) φ x k = latticeGrad k φ x ^ 2 / 2 := by
  simp only [bondEnergy, SiteData.uniform, latticeGrad]
  ring

/-- At uniform data the energy in `U` is the energy `Phi44.localEnergy` of Part I. -/
theorem dataLocalEnergy_uniform (g lam h : ℝ) (U : Finset Site) (φ : Field) :
    dataLocalEnergy g (SiteData.uniform lam h) U φ = localEnergy g lam h U φ := by
  unfold dataLocalEnergy localEnergy
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bondEnergy_uniform]
  rfl

/-- At uniform data the Gibbs measure in `U` is the specification `Phi44.specification` of Part I. -/
theorem dataSpecification_uniform (g lam h : ℝ) (U : Finset Site) (η : Field) :
    dataSpecification g (SiteData.uniform lam h) U η = specification g lam h U η := by
  have hw : dataWeight g (SiteData.uniform lam h) U η = boltzmannWeight g lam h U η := by
    funext ζ
    simp only [dataWeight, boltzmannWeight, dataLocalEnergy_uniform]
  simp only [dataSpecification, specification, hw]

/-- At uniform data the torus energy is `torusFieldEnergy`. -/
theorem dataTorusEnergy_uniform (N : ℕ) [NeZero N] (mass g h : ℝ) (φ : TorusField N) :
    dataTorusEnergy N g (SiteData.uniform mass h) φ = torusFieldEnergy N mass g h φ := by
  simp only [dataTorusEnergy, torusFieldEnergy, gibbsEnergy, SiteData.uniform, torusGrad, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ k : Fin 4, (φ (x + unitSite k) ^ 2 + φ x ^ 2) / 2 - 1 * φ x * φ (x + unitSite k) =
      1 / 2 * (φ (x + unitSite k) - φ x) ^ 2 := fun k => by ring
  simp only [this]

/-- At zero field `torusGibbsField` is the Gibbs measure `torusGibbs` of Section 7. -/
theorem torusGibbsField_zero (N : ℕ) [NeZero N] (mass g : ℝ) :
    torusGibbsField N mass g 0 = torusGibbs N mass g := by
  simp only [torusGibbsField, torusGibbs, torusFieldEnergy, zero_mul, sub_zero]

end Phi44
