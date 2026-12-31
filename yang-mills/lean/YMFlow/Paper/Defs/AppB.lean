module

public import YMFlow.Paper.Defs.S11

/-!
# Objects of Appendix B (first layer)

The paper, sections/B-twoloop.tex. Defined here:
* `𝒟_U(A)φ` (B:17), internal functions and the group `𝔊_∘` (B:19), the tree gauge `𝔨_UA = A|_𝒯` (B:23);
* `ad_X`, `𝔷 = t ad_X`, the transport `Υ(x,y)`, `Ω`, `x^⊥` (B:89-93), midpoints and the transport
  coordinates `U_e = exp(Υ(x_e,m_e)A_e)U^{(t)}_e` (B:95), the centred covariant difference `𝒟` and its
  adjoint (B:97-98), the second and third derivatives `𝒦`, `Φ'''` of a local action in these coordinates
  (B:128, B:887), `𝒫 = 𝒦 + 𝒟𝒟*` (B:128), the symbol `Φ̂'''` (B:888-891);
* the continuum objects `D^{(1)}`, `D^{(2)}` (B:124-126), `𝒫̊` (B:144), `𝔮`, `ς`, `S̊_R`, `G̊_R`, `N̊_R`
  (B:148-156), the polynomials (e.rdot) (B:182-185), the cutoff `χ`, `χ_R` (B:186), `χ^{⟨q⟩}` (B:768),
  `Ṁ` (B:774), `G̊^χ`, `N̊^χ` (e.insert) (B:858-862), `G̊^χ_x` (B:952);
* the colour tensor `𝔠(Y,Y',Y'') = ⟨Y,[Y',Y'']⟩` (B:882).
Operators on the Lie algebra are matrices in the orthonormal basis `lieBasis` (M1); positions in `ℝ⁴` are
`Dir → ℝ` with the Euclidean norm `|x| = (Σ x_i²)^{1/2}` (B:9), not the sup norm of `Dir → ℝ`.
The vacuum graphs, `𝔉₂`, the gauge conditions, the lattice kernels `𝒢_R`, `𝒮_R`, `𝒩_R` of l.kernels, the
functional `ℱ_R`, the pairs, `𝔭`, `Σ`, `𝒴`, `ℰ_R`, `𝒱_R`, `𝔄_R` and the evaluation tables are not defined
here. Paper coordinates `x_1,…,x_4` are `x 0,…,x 3` in Lean.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ}

/-! ## The energy at the field (B:15-30) -/

/-- `𝒟_U(A)φ` (B:17): the derivative at `s = 0` of the field `A_s` with `exp(A_s)U = exp(-sφ)exp(A)U`,
that is `A_s(e) = log(e^{-sφ(x)} e^{A_e} U_e e^{sφ(y)} U_e⁻¹)` for `e = (x,y)` (Core `gaugeAct`, M1 `logSU`).
It is the paper's object for `A` near zero, where `A_s` is the principal logarithm (B:27: `A` in a
neighbourhood of zero). -/
def gaugeDerivD {R : Type} [CommRing R] (U : Field R (SU N)) (A : Field R (Lie N)) (φ : Pt R → Lie N) :
    Field R (Lie N) := fun e =>
  deriv (fun s : ℝ => logSU (gaugeAct (fun x => expSU ((-s) • φ x)) (expMul A U) e * (U e)⁻¹)) 0

/-- A point of `bℤ⁴` (B:19). -/
def InCoarseZ (b : ℕ) (x : Pt ℤ) : Prop := ∀ i, (b : ℤ) ∣ x i

/-- A point of the torus in `bℤ⁴` (the side is a multiple of `b`, B:16), through its lift (Core `liftPt`). -/
def InCoarseT (b : ℕ) {L : ℕ+} (x : Pt (Torus L)) : Prop := InCoarseZ b (liftPt x)

/-- An **internal** fine function on `ℤ⁴` (B:19): it vanishes on `bℤ⁴`. -/
def IsInternalZ (b : ℕ) (φ : Pt ℤ → Lie N) : Prop := ∀ x, InCoarseZ b x → φ x = 0

/-- An **internal** fine function on a torus whose side is a multiple of `b` (B:19). -/
def IsInternalT (b : ℕ) {L : ℕ+} (φ : Pt (Torus L) → Lie N) : Prop := ∀ x, InCoarseT b x → φ x = 0

/-- `g ∈ 𝔊_∘` on `ℤ⁴` (B:19): the gauge transformation is one on `bℤ⁴`. -/
def InGcircZ (b : ℕ) (g : Gauge ℤ N) : Prop := ∀ x, InCoarseZ b x → g x = 1

/-- `g ∈ 𝔊_∘` on a torus (B:19). -/
def InGcircT (b : ℕ) {L : ℕ+} (g : Gauge (Torus L) N) : Prop := ∀ x, InCoarseT b x → g x = 1

/-- The **tree gauge** (B:23): `𝔨_UA` is the restriction of `A` to the links of `𝒯` (M1 `inTree`); it
does not depend on `U`. -/
def treeGaugeK (b : ℕ) (A : Field ℤ (Lie N)) : {e : Link ℤ // inTree b e} → Lie N := fun e => A e.1

/-- The tree gauge on a torus (M1 `inTreeT`). -/
def treeGaugeKT (b : ℕ) {L : ℕ+} (A : Field (Torus L) (Lie N)) : {e : Link (Torus L) // inTreeT b e} → Lie N :=
  fun e => A e.1

/-! ## Operators on the Lie algebra -/

/-- Linear maps of the Lie algebra as matrices in the basis `lieBasis` (M1). -/
abbrev LieEnd (N : ℕ) : Type := Matrix (LieIdx N) (LieIdx N) ℝ

/-- The bracket `[X,Y] = ad_X Y`, the derivative at `s = 0` of `Ad(exp(sX))Y = e^{sX}Ye^{-sX}`
(M1 `adSU`, Core `expSU`); it equals the matrix commutator `XY - YX`. -/
def adLie (X Y : Lie N) : Lie N := deriv (fun s : ℝ => adSU (expSU (s • X)) Y) 0

/-- The matrix of `ad_X` in the basis `lieBasis`. -/
def adMat (X : Lie N) : LieEnd N := fun α β => inner ℝ (lieBasis N α) (adLie X (lieBasis N β))

/-- The action of a matrix on the Lie algebra through the coordinates in `lieBasis`. -/
def matAct (M : LieEnd N) (Y : Lie N) : Lie N :=
  ∑ α, (∑ β, M α β * inner ℝ (lieBasis N β) Y) • lieBasis N α

/-- `𝔷 = t ad_X` (B:89). -/
def zfrak (X : Lie N) (t : ℝ) : LieEnd N := t • adMat X

/-- The colour tensor `𝔠(Y,Y',Y'') = ⟨Y,[Y',Y'']⟩` (B:882). -/
def cfrak (Y Y' Y'' : Lie N) : ℝ := inner ℝ Y (adLie Y' Y'')

/-! ## Positions, transports and transport coordinates (B:89-98) -/

/-- The Euclidean square `|x|² = Σ_i x_i²` on `ℝ⁴` (B:9). -/
def esq (x : Dir → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The Euclidean norm `|x|` on `ℝ⁴` (B:9). -/
def enorm4 (x : Dir → ℝ) : ℝ := Real.sqrt (esq x)

/-- The transport from `y` to `x`, `Υ(x,y) = exp(½𝔷(x_1+y_1)(y_2-x_2))` (B:89-91), a matrix exponential
(a convergent series). -/
def Upsilon (X : Lie N) (t : ℝ) (x y : Dir → ℝ) : LieEnd N :=
  NormedSpace.exp (((1 / 2 : ℝ) * (x 0 + y 0) * (y 1 - x 1)) • zfrak X t)

/-- `Ω`, the `4 × 4` matrix with `Ω_{12} = 1`, `Ω_{21} = -1` and all other entries zero (B:93). -/
def OmegaM : Matrix Dir Dir ℝ := fun i j =>
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- `x^⊥ = Ωx` (B:93), so that `u·v^⊥ = u_1v_2 - u_2v_1`. -/
def perpV (x : Dir → ℝ) : Dir → ℝ := OmegaM.mulVec x

/-- A lattice point as a point of `ℝ⁴`. -/
def ptR (x : Pt ℤ) : Dir → ℝ := fun i => (x i : ℝ)

/-- The midpoint `m_e = x_e + ½e_i` of a link `e = (x_e, i)` (B:95). -/
def midpt (e : Link ℤ) : Dir → ℝ := ptR e.1 + (1 / 2 : ℝ) • Pi.single e.2 1

/-- The field in transport coordinates (B:95): `U_e = exp(Υ(x_e,m_e)A_e)U^{(t)}_e` (S11 `magField`). -/
def transField (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) : Field ℤ (SU N) := fun e =>
  expSU (matAct (Upsilon X t (ptR e.1) (midpt e)) (A e)) * magField X t e

/-- `𝒟 = 𝒟_{U^{(t)}}(0)` in transport coordinates (B:96-98), the centred covariant difference
`(𝒟φ)_e = Υ(m_e,m_e+½e_i)φ(m_e+½e_i) - Υ(m_e,m_e-½e_i)φ(m_e-½e_i)`; here `m_e ± ½e_i` are the points
`x_e + e_i` and `x_e`. The paper states this formula for `𝒟`; that it is `gaugeDerivD` in these
coordinates is the computation of B:96. -/
def transD (X : Lie N) (t : ℝ) (φ : Pt ℤ → Lie N) : Field ℤ (Lie N) := fun e =>
  matAct (Upsilon X t (midpt e) (ptR e.tgt)) (φ e.tgt) - matAct (Upsilon X t (midpt e) (ptR e.1)) (φ e.1)

/-- The adjoint `𝒟*` of `transD` for the inner products `Σ_e ⟨A_e,A'_e⟩`, `Σ_x ⟨φ(x),φ'(x)⟩` (the transports
are orthogonal, so the adjoint uses the transposed matrices). -/
def transDstar (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) : Pt ℤ → Lie N := fun x =>
  ∑ i : Dir, (matAct (Upsilon X t (midpt (x - unit i, i)) (ptR x)).transpose (A (x - unit i, i)) -
    matAct (Upsilon X t (midpt (x, i)) (ptR x)).transpose (A (x, i)))

/-- The second derivative `𝒦` of a local action `W = Σ_x Σ_X a_X ∘ θ_x` at `U^{(t)}` in transport
coordinates (B:128), as a bilinear form on the coordinates at the links `e`, `e'`:
`Σ_{(x,X)} ∂_{(e,Y)}∂_{(e',Y')}(a_X ∘ θ_x)` (M1 `dirDeriv` of `A ↦ a_X(θ_x exp(ΥA)U^{(t)})`), the sum over
all translates (03:8-12). Absolutely convergent by part (i) of
d.admissible; only then is this `tsum` the paper's object. For the paper's `𝒦`, `W = W_{∞,0}`. -/
def transK {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (X : Lie N) (t : ℝ) (e e' : Link ℤ)
    (Y Y' : Lie N) : ℝ :=
  ∑' p : Pt ℤ × Finset (Link ℤ),
    dirDeriv (fun A => W.a p.2 (translate p.1 (transField X t A))) 0 ![e, e'] ![Y, Y']

/-- `𝒫 = 𝒦 + 𝒟𝒟*` (B:128) as a bilinear form on the coordinates at `e`, `e'`:
`𝒦(e,e')[Y,Y'] + Σ_x ⟨(𝒟*(Y at e))(x), (𝒟*(Y' at e'))(x)⟩` (a finite sum: `𝒟*` has finite range). -/
def transP {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (X : Lie N) (t : ℝ) (e e' : Link ℤ)
    (Y Y' : Lie N) : ℝ :=
  transK W X t e e' Y Y' +
    ∑' x : Pt ℤ, inner ℝ (transDstar X t (atLink e Y) x) (transDstar X t (atLink e' Y') x)

/-- The barycentre `y` of three midpoints, the centre of the links `e_0, e_1, e_2` (B:885; the proof of
l.vertex uses `Σ_b (m_b - y) = 0`). -/
def centre3 (e : Fin 3 → Link ℤ) : Dir → ℝ := (1 / 3 : ℝ) • ∑ b, midpt (e b)

/-- `Φ'''_{e_0e_1e_2}` (B:887): the third derivative of `W = Σ_x Σ_X a_X ∘ θ_x` at `U^{(t)}` in transport
coordinates (the sum over all translates, 03:8-12), restricted to
the fields supported by `e_0, e_1, e_2`, with the slot `b` composed with `Υ(m_b,y)`. Absolutely
convergent by part (i) of d.admissible; for the paper's object `W = W_{∞,0}`. -/
def Phi3 {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (X : Lie N) (t : ℝ) (e : Fin 3 → Link ℤ)
    (Y : Fin 3 → Lie N) : ℝ :=
  ∑' p : Pt ℤ × Finset (Link ℤ), dirDeriv (fun A => W.a p.2 (translate p.1 (transField X t A))) 0 e
    (fun b => matAct (Upsilon X t (midpt (e b)) (centre3 e)) (Y b))

/-- `Φ̂'''(k_0,k_1,k_2) = Σ_{e_1,e_2} Φ'''_{e_0e_1e_2} exp(i Σ_b k_b·(m_b - y))` (B:888-891), `e_0` fixed and
`e_1, e_2` running over the links in the directions `i_1, i_2`. Absolutely convergent at each order in `t`
by l.vertex (i). -/
def Phi3hat {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (X : Lie N) (t : ℝ) (e0 : Link ℤ)
    (i1 i2 : Dir) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) : ℂ :=
  ∑' x : Pt ℤ × Pt ℤ,
    let e : Fin 3 → Link ℤ := ![e0, (x.1, i1), (x.2, i2)]
    (Phi3 W X t e Y : ℂ) *
      Complex.exp (Complex.I * ((∑ b, ∑ a, k b a * (midpt (e b) a - centre3 e a) : ℝ) : ℂ))

/-! ## The continuum (B:120-186) -/

/-- The partial derivative `∂_i` in `x ∈ ℝ⁴` of a matrix-valued function, entrywise. -/
def posDeriv {ι κ : Type} (f : (Dir → ℝ) → Matrix ι κ ℝ) (i : Dir) (x : Dir → ℝ) : Matrix ι κ ℝ :=
  fun a c => deriv (fun s : ℝ => f (x + s • Pi.single i 1) a c) 0

/-- `D^{(1)}_i = ∂_i - ½𝔷x^⊥_i` (B:124) on functions with values in maps into the Lie algebra. -/
def Dop1 {κ : Type} (X : Lie N) (t : ℝ) (f : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ) (i : Dir) (x : Dir → ℝ) :
    Matrix (LieIdx N) κ ℝ :=
  posDeriv f i x - ((1 / 2 : ℝ) * perpV x i) • (zfrak X t * f x)

/-- `D^{(2)}_i = -∂_i - ½𝔷x^⊥_i` (B:126). -/
def Dop2 {κ : Type} (X : Lie N) (t : ℝ) (f : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ) (i : Dir) (x : Dir → ℝ) :
    Matrix (LieIdx N) κ ℝ :=
  -posDeriv f i x - ((1 / 2 : ℝ) * perpV x i) • (zfrak X t * f x)

/-- `𝒫̊ = -(D^{(1)})²I - 2𝔷Ω` (B:144) on matrix kernels `G_{ij}`:
`(𝒫̊G)_{ij} = -Σ_a D^{(1)}_aD^{(1)}_aG_{ij} - 2Σ_l Ω_{il}𝔷G_{lj}`. -/
def Pcirc (X : Lie N) (t : ℝ) (G : Dir → Dir → (Dir → ℝ) → LieEnd N) (i j : Dir) (x : Dir → ℝ) : LieEnd N :=
  -(∑ a, Dop1 X t (fun y => Dop1 X t (G i j) a y) a x) - ∑ l, (2 * OmegaM i l) • (zfrak X t * G l j x)

/-- `𝔮(x) = x_1² + x_2² - x_3² - x_4²` (B:148). -/
def qfrak (x : Dir → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

/-- `ς = log(|x|/R)` (B:148). The paper's object for `x ≠ 0` and `R > 0`. -/
def varsig (R : ℝ) (x : Dir → ℝ) : ℝ := Real.log (enorm4 x / R)

/-- The scalar kernel of the continuum (e.continuum) (B:152):
`S̊_R(x) = (4π²)⁻¹(|x|⁻² - 𝔷²(|x|²/64 + 𝔮ς/48))`. The paper's object for `x ≠ 0`, `R > 0`. -/
def Scirc (X : Lie N) (t R : ℝ) (x : Dir → ℝ) : LieEnd N :=
  (1 / (4 * Real.pi ^ 2)) • ((esq x)⁻¹ • (1 : LieEnd N) -
    (esq x / 64 + qfrak x * varsig R x / 48) • (zfrak X t * zfrak X t))

/-- The vector kernel of the continuum (e.continuum) (B:153): `G̊_R(x) = S̊_R(x)I + (4π²)⁻¹(-𝔷ςΩ +
𝔷²(|x|²ς/4 - |x|²/6)Ω² + (𝔷²/12)x^⊥(x^⊥)ᵀ)`, entry `(i,j)`. The paper's object for `x ≠ 0`, `R > 0`. -/
def Gcirc (X : Lie N) (t R : ℝ) (i j : Dir) (x : Dir → ℝ) : LieEnd N :=
  (if i = j then Scirc X t R x else 0) +
    (1 / (4 * Real.pi ^ 2)) • ((-(varsig R x * OmegaM i j)) • zfrak X t +
      ((esq x * varsig R x / 4 - esq x / 6) * (OmegaM * OmegaM) i j +
        perpV x i * perpV x j / 12) • (zfrak X t * zfrak X t))

/-- The ghost kernel `N̊_R = D^{(2)}S̊_R` (B:156), component `i` (the index of the field at the second slot).
The paper's object for `x ≠ 0`, `R > 0`; only its coefficients of `t⁰, t¹, t²` are used (the products are
modulo `t³`, B:87). -/
def Ncirc (X : Lie N) (t R : ℝ) (i : Dir) (x : Dir → ℝ) : LieEnd N := Dop2 X t (Scirc X t R) i x

/-- The adjoint ghost line `N̊_R^* = D^{(1)}S̊_R` (B:950), for `x ≠ 0`, `R > 0`, modulo `t³`. -/
def NcircStar (X : Lie N) (t R : ℝ) (i : Dir) (x : Dir → ℝ) : LieEnd N := Dop1 X t (Scirc X t R) i x

/-- The polynomial `∂_{log R}S̊_R = 𝔷²𝔮/(192π²)` (e.rdot) (B:182-184), named `𝒮̇` in B:952-955. -/
def Sdot (X : Lie N) (t : ℝ) (x : Dir → ℝ) : LieEnd N :=
  (qfrak x / (192 * Real.pi ^ 2)) • (zfrak X t * zfrak X t)

/-- The polynomial `∂_{log R}G̊_R = (4π²)⁻¹(𝔷Ω + 𝔷²((𝔮/48)I - (|x|²/4)Ω²))` (e.rdot) (B:184), the
polynomial `𝒢̇` of B:952. -/
def Gdot (X : Lie N) (t : ℝ) (i j : Dir) (x : Dir → ℝ) : LieEnd N :=
  (1 / (4 * Real.pi ^ 2)) • (OmegaM i j • zfrak X t +
    ((if i = j then qfrak x / 48 else 0) - esq x / 4 * (OmegaM * OmegaM) i j) • (zfrak X t * zfrak X t))

/-- **The cutoff of Appendix B** (B:186): smooth, with values in `[0,1]`, equal to one on `[0,1]` and to
zero on `[4,∞)`. The paper asks for smoothness on `[0,∞)`; we ask for a smooth function on `ℝ`, which
restricts nothing about the values on `[0,∞)` (every such function extends). -/
def IsCutoffB (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ χ ∧ (∀ s, 0 ≤ s → 0 ≤ χ s ∧ χ s ≤ 1) ∧ (∀ s, 0 ≤ s → s ≤ 1 → χ s = 1) ∧ ∀ s, 4 ≤ s → χ s = 0

/-- `χ_R(x) = χ(|x|²/R²)` (B:186), for `R > 0`. -/
def chiR (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) : ℝ := χ (esq x / R ^ 2)

/-- `χ^{⟨q⟩}(x) = (|x|/R)^{2q}χ^{(q)}(|x|²/R²)` (B:768), for `q ∈ {1,2,3}` and `R > 0`. -/
def chiBr (χ : ℝ → ℝ) (R : ℝ) (q : ℕ) (x : Dir → ℝ) : ℝ :=
  (esq x / R ^ 2) ^ q * iteratedDeriv q χ (esq x / R ^ 2)

/-- The polynomial generator `Ṁ(x) = (4π²)⁻¹((𝔷/2)(x^⊥)ᵀ - 𝔷²(|x|²/48 - 1/192)xᵀ)` (B:774), a row indexed
by the direction `j` of the midpoint; `x` is the displacement of a point from a midpoint. -/
def Mdot (X : Lie N) (t : ℝ) (j : Dir) (x : Dir → ℝ) : LieEnd N :=
  (1 / (4 * Real.pi ^ 2)) • ((perpV x j / 2) • zfrak X t -
    ((esq x / 48 - 1 / 192) * x j) • (zfrak X t * zfrak X t))

/-- `G̊^χ` (e.insert) (B:860): `4π²G̊^χ(x) = χ^{⟨1⟩}(x)|x|⁻²(𝔷(x(x^⊥)ᵀ - x^⊥xᵀ) - (𝔷²/12)|x|²xxᵀ)`,
entry `(i,j)`. The paper's object for `x ≠ 0`. -/
def GchiCirc (χ : ℝ → ℝ) (X : Lie N) (t R : ℝ) (i j : Dir) (x : Dir → ℝ) : LieEnd N :=
  (1 / (4 * Real.pi ^ 2)) • ((chiBr χ R 1 x / esq x) •
    ((x i * perpV x j - perpV x i * x j) • zfrak X t - (esq x * x i * x j / 12) • (zfrak X t * zfrak X t)))

/-- `N̊^χ` (e.insert) (B:861): `4π²N̊^χ(x) = |x|⁻²(𝔷(6χ^{⟨1⟩} + 2χ^{⟨2⟩})(x^⊥)ᵀ - (𝔷²/2)χ^{⟨1⟩}|x^⊥|²xᵀ)`,
a row indexed by `j`. The paper's object for `x ≠ 0`. -/
def NchiCirc (χ : ℝ → ℝ) (X : Lie N) (t R : ℝ) (j : Dir) (x : Dir → ℝ) : LieEnd N :=
  (1 / (4 * Real.pi ^ 2)) • ((esq x)⁻¹ •
    (((6 * chiBr χ R 1 x + 2 * chiBr χ R 2 x) * perpV x j) • zfrak X t -
      (chiBr χ R 1 x * esq (perpV x) * x j / 2) • (zfrak X t * zfrak X t)))

/-- The matrix line `G̊^χ_x : y ↦ G̊^χ(y) + (χ_R(x) - χ_R(y))𝒢̇(y)` (B:952), for `x ≠ 0`. -/
def GchiLine (χ : ℝ → ℝ) (X : Lie N) (t R : ℝ) (x : Dir → ℝ) (i j : Dir) (y : Dir → ℝ) : LieEnd N :=
  GchiCirc χ X t R i j y + (chiR χ R x - chiR χ R y) • Gdot X t i j y

end YMFlow
