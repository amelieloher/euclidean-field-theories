module

public import SigmaModel.Defs.Exp.Place
public import SigmaModel.Defs.Obs.Tangent
public import SigmaModel.Statements.Bg.Gauss.FlatCutoff
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure

/-!
# The data of one integration step and the centre of the Gaussian (paper, L1302-L1336)

`StepData` holds what does not depend on the periods: grid, kernels, level, polynomials, the
strength `b = g⁻²` and the scales `M, M', p, u, u', W, K_L`. `StepOn` adds the torus of the sites,
the torus of the blocks, and the two input families. The plane is the torus without periods, and all
formulas below are the same for both.

Everything is relative to a finite set `B` of blocks, the region, and to a finite set `m` of marks.
On a torus one may take all blocks. For the weight of a selection one takes the union of the
supports. All sums are then finite, and the weight does not depend on the rest of the region
(`RegionFree`).

The chart is the graph chart `q = √(1 - |ξ|²) T + ξ`, `ξ ∈ T^⊥`, in place of `Exp_T` of the paper
(L1315, L1333, L1421). So `ξ = Π_T q` is linear in the spin and
`J(ξ)/J(0) = (1 - |ξ|²)^{-1/2} = 1/(T·q)`. All cutoffs are functions of the chord `|q - T|`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- The data of one step, for all periods. -/
structure StepData where
  /-- the grid of the observation -/
  g : StepGrid
  /-- the kernels of the step on the plane -/
  O : StepOps Lattice Lattice
  /-- `c₀, d_*, R_*` and the edge kernels of all levels -/
  S : StepGeometry
  /-- the level `i` of the input -/
  lvl : ℕ
  /-- the square symmetries of the bulk -/
  sym : Finset (Bool × Bool × Bool)
  /-- the polynomials of the input -/
  poly : PolyCoef
  /-- the strength `b = g⁻²` -/
  b : ℝ
  /-- `M = M_k` -/
  M : ℕ
  /-- `M' = M_{k-1}` -/
  M' : ℕ
  /-- `p = p_k` -/
  p : ℝ
  /-- `u = u_k` -/
  u : ℝ
  /-- `u' = u_{k-1}` -/
  u' : ℝ
  /-- the constant `W` of the profiles of the observations -/
  W : ℝ
  /-- the constant `K_L` of the chart cutoffs -/
  Kc : ℝ

/-- A step on the torus `T` with torus of blocks `T'`, with the input families. -/
structure StepOn (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G G' : Type) [AddCommGroup G]
    [AddCommGroup G'] extends StepData where
  /-- the torus of the sites -/
  T : Periods G
  /-- the torus of the blocks -/
  T' : Periods G'
  /-- the smooth errors of the input -/
  F : TermFamily 𝕜 n G
  /-- the signed weights of the input -/
  K : WeightFamily 𝕜 n G

namespace StepData

variable (X : StepData)

/-- `g = b^{-1/2}` -/
noncomputable def eps : ℝ := (√X.b)⁻¹

/-- `X_* = 1 + M + p` (L1523) -/
def big : ℝ := 1 + X.M + X.p

/-- `r = ⌊M/10⁵⌋`, the radius of the windows (L1206) -/
def range : ℕ := X.M / 10 ^ 5

/-- the truncated kernels of the plane -/
noncomputable def cutO : StepOps Lattice Lattice := X.O.cut X.g (cutRange X.M)

end StepData

/-- `J(0) = |𝕊^d|⁻¹` (L1423) -/
noncomputable def chartJ0 (n : ℕ) : ℝ := ((volume : Measure (Amb n)).toSphere.real Set.univ)⁻¹

/-- `a_g = (2πg²)^{d/2} J(0)` with `d = n - 1` (L1424) -/
noncomputable def gaussVol (n : ℕ) (b : ℝ) : ℝ :=
  (2 * Real.pi / b) ^ (((n : ℝ) - 1) / 2) * chartJ0 n

/-- `z_d(b)`, the normaliser of the output (L769), written without a choice of a unit vector. -/
noncomputable def outNorm (n : ℕ) (b : ℝ) : ℝ :=
  ∫ e : Sph n, ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n ∂sphUnif n

/-- The spin with tangent coordinate `ξ = Π_T z` at `T`, in the graph chart. For `|ξ| > 1`, where
the chart is not defined and all cutoffs vanish, the value is `-T`. -/
noncomputable def chartSpin {n : ℕ} (T : Sph n) (z : Amb n) : Sph n :=
  if h : ‖tang (T : Amb n) z‖ ≤ 1 then
    ⟨√(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) + tang (T : Amb n) z, by
      have hT : ‖(T : Amb n)‖ = 1 := by simp
      have h0 : inner ℝ (T : Amb n) (tang (T : Amb n) z) = 0 := by
        simp [tang, inner_sub_right, inner_smul_right, hT]
      have h1 : 0 ≤ 1 - ‖tang (T : Amb n) z‖ ^ 2 := by
        nlinarith [norm_nonneg (tang (T : Amb n) z)]
      have h2 : ‖√(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) + tang (T : Amb n) z‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, inner_smul_left, h0, norm_smul, hT]
        simp [Real.sq_sqrt h1]
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg
        (√(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) + tang (T : Amb n) z)]⟩
  else -T

/-- The state of a factor: region, marks, output spins, input spins. Factors are functions of it. -/
structure StepState (n : ℕ) (G G' : Type) where
  /-- the region, a set of blocks -/
  B : Finset G'
  /-- the marks -/
  m : Finset (Mark G G')
  /-- the output -/
  V : Config G' n
  /-- the input spins -/
  q : Config G n

/-- There is a marked output bond. Without one the energies are used without clipping and with
output masks one (L1257). -/
def hasOutput {G G' : Type} (m : Finset (Mark G G')) : Prop := ∃ f, Sum.inr (Sum.inr f) ∈ m

namespace StepOn

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

/-! ### Regions -/

/-- The kernels of the step on the torus, truncated before they are folded. -/
noncomputable def ker : StepOps G G' := X.cutO.fold X.T X.T'

/-- The place `a` lies within `t M` of the marks. -/
def Near (m : Finset (Mark G G')) (t : ℝ) (a : Lattice) : Prop := IsNear X.g X.T X.T' m (t * X.M) a

/-- The sites of a region. -/
noncomputable def sites (B : Finset G') : Finset G := sitesOf X.g X.T X.T' B

/-- The fine bonds of a region. -/
noncomputable def edges (B : Finset G') : Finset (EdgeOf G) := X.T.bondsIn (X.sites B)

open Classical in
/-- The fixed sites, within `3M` of the marks (L1232). -/
noncomputable def fixed (B : Finset G') (m : Finset (Mark G G')) : Finset G :=
  (X.sites B).filter fun x => X.Near m 3 (X.T.sitePlace x)

open Classical in
/-- The free set `E` (L1235). -/
noncomputable def free (B : Finset G') (m : Finset (Mark G G')) : Finset G :=
  (X.sites B).filter fun x => ¬ X.Near m 3 (X.T.sitePlace x)

open Classical in
/-- The selected rows: both parts of the bonds, and the blocks, farther than `5M/2` from all marks
(L1235). -/
noncomputable def rows (B : Finset G') (m : Finset (Mark G G')) : Finset (RowOf G ⊕ G') :=
  ((Finset.univ ×ˢ X.edges B).disjSum B).filter fun h =>
    ¬ X.Near m (5 / 2) (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))

/-! ### The affine field -/

/-- The parent spin `T_x = V_{[x]}` (L1313). -/
def parent (V : Config G' n) (x : G) : Sph n := V (X.T.blockOf X.g X.T' x)

/-- `D^s f = (𝖣_i^s f, -Qf)` as a kernel (L1239). -/
noncomputable def rowK (h : RowOf G ⊕ G') (x : G) : ℝ :=
  Sum.elim (fun ρ => rowKer X.T.step X.S.c₀ X.ker.root ρ x) (fun Y => -X.ker.avg Y x) h

/-- `A₀ = (D^s)* D^s` (L1241). -/
noncomputable def prec : G → G → ℝ := X.ker.gram X.T.step X.S.c₀

/-- The matrix `D`: selected rows and free columns. -/
noncomputable def matD (B : Finset G') (m : Finset (Mark G G')) : Matrix (X.rows B m)
    (X.free B m) ℝ :=
  fun h x => X.rowK h x

open Classical in
/-- The window covariance `𝖢 = 𝖢_0` on the free set, as a kernel on the sites (L1159, L1319). -/
noncomputable def covK (B : Finset G') (m : Finset (Mark G G')) : G → G → ℝ :=
  windowCov X.prec X.T.dist (X.free B m) X.range 0

/-- The window covariance as a matrix. -/
noncomputable def matC (B : Finset G') (m : Finset (Mark G G')) : Matrix (X.free B m)
    (X.free B m) ℝ :=
  fun x y => X.covK B m x y

/-- The spin chosen by an observation: the direction of the mean for `none`, a sampled spin for
`some k` (L764-L769). -/
noncomputable def chosen (A : G' → Option Lattice) (q : Config G n) (Y : G') : Amb n :=
  match A Y with
  | none =>
    let v := X.g.mean fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)
    ‖v‖⁻¹ • v
  | some k => q (X.T.siteOf X.g X.T' Y k)

open Classical in
/-- The data of (e.obs.energy) in the region `B`, with the truncated kernels (L1204-L1224). For
`clip = false` there is no clipping and the output masks are one (L1257). -/
noncomputable def energyIn (B : Finset G') (clip : Bool) (q : Config G n) (V : Config G' n)
    (mhat : G' → Amb n) :
    EnergyData (X.edges B) (X.T'.bondsIn B) B
      ((Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) n where
  c₀ := X.S.c₀
  d := X.S.dStar
  u := X.u
  u' := X.u'
  root e f := X.ker.root e f
  root' e f := X.ker.root' e f
  isoM ρ r := X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1, r.2)
  isoN h r := X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (r.1, r.2)
  mask e := X.T.mask X.S.rStar X.u q e
  mask' f := if clip then X.T'.mask X.S.rStar X.u' V f else 1
  clip := clip
  grad e := X.T.diff q e
  grad' f := X.T'.diff V f
  obs Y := V Y - mhat Y

/-- The data on the quadratic branch with normalised means, used for all terms which are not
assigned to marks (L1450). -/
noncomputable def quad (B : Finset G') (q : Config G n) (V : Config G' n) :=
  X.energyIn B false q V (X.chosen (fun _ => none) q)

open Classical in
/-- The physical vector `𝓡 = (𝖣_i^s q, V - m̂) - 𝖬_s ζ` on the quadratic branch (L1323), zero
outside the region. -/
noncomputable def phys (B : Finset G') (q : Config G n) (V : Config G' n) : RowOf G ⊕ G' → Amb n
  | Sum.inl (i, e) => if h : e ∈ X.edges B then
      (X.quad B q V).X (i, ⟨e, h⟩) - (X.quad B q V).zw (Sum.inl (i, ⟨e, h⟩)) else 0
  | Sum.inr Y => if h : Y ∈ B then
      (X.quad B q V).obs ⟨Y, h⟩ - (X.quad B q V).zw (Sum.inr ⟨Y, h⟩) else 0

/-- The first cutoff, from `K_L u` to `2 K_L u`, as a function of the squared chord (L1317, L1435).
-/
noncomputable def cutA (s : ℝ) : ℝ :=
    Bg.descendingCutoff ((X.Kc * X.u) ^ 2) ((2 * X.Kc * X.u) ^ 2) s

/-- The second cutoff, from `2 K_L u` to `3 K_L u` (L1435). -/
noncomputable def cutB (s : ℝ) : ℝ :=
  Bg.descendingCutoff ((2 * X.Kc * X.u) ^ 2) ((3 * X.Kc * X.u) ^ 2) s

/-- The squared chord between a spin and its parent. -/
noncomputable def turnSq (V : Config G' n) (q : Config G n) (x : G) : ℝ :=
  ‖(q x : Amb n) - X.parent V x‖ ^ 2

/-- The tangent coordinate `ξ_x = Π_{T_x} q_x`. -/
noncomputable def coord (V : Config G' n) (q : Config G n) (x : G) : Amb n :=
  tang (X.parent V x : Amb n) (q x)

variable (s : StepState n G G')

/-- The affine constant `F^a_h` (L1324): the physical vector at the parent spins, and the fixed
sites. It uses the output and the fixed input spins only. The paper projects the first term at an
output spin nearest to the row. The normal part of this term is of second order, so the projection
is not needed: (p.obs.gaussian) allows every offset, and the two estimates of l.exp.prediction hold
for this one. -/
noncomputable def affine (h : RowOf G ⊕ G') : Amb n :=
  X.phys s.B (X.parent s.V) s.V h +
    ∑ x ∈ X.fixed s.B s.m, (X.rowK h x * X.cutA (X.turnSq s.V s.q x)) • X.coord s.V s.q x

open Classical in
/-- The mean `μ = -Π𝖢ΠD*F^a` (L1328), zero outside the free set. -/
noncomputable def mu (x : G) : Amb n :=
  if h : x ∈ X.free s.B s.m then
    tangentMean (X.matD s.B s.m) (X.matC s.B s.m) (fun y => X.parent s.V y) (fun r => X.affine s r)
      ⟨x, h⟩ else 0

/-- `(D z + F^a)_h` for a field on the free sites. -/
noncomputable def affineAt (z : G → Amb n) (h : RowOf G ⊕ G') : Amb n :=
  ∑ x ∈ X.free s.B s.m, X.rowK h x • z x + X.affine s h

/-- The stationary residual `r^a = Dμ + F^a` (L1328). -/
noncomputable def resid (h : RowOf G ⊕ G') : Amb n := X.affineAt s (X.mu s) h

/-- The predicted spin `q̂_x` (L1329), in the graph chart. -/
noncomputable def predicted (x : G) : Sph n := chartSpin (X.parent s.V x) (X.mu s x)

/-! ### The sample -/

open Classical in
/-- The fixed spins, with parent values at all other sites. -/
noncomputable def withFixed (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B m) n) : Config G n :=
  fun x => if h : x ∈ X.fixed B m then η ⟨x, h⟩ else X.parent V x

open Classical in
/-- The sampled input spins (L1333): `q_x` is `η_x` at the fixed sites and has tangent coordinate
`ξ_x = μ_x + gΠZ_x` at the free sites. Outside the region it is the parent spin. -/
noncomputable def sample (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ) : Config G n :=
  let q := X.withFixed B m V η
  fun x => if h : x ∈ X.free B m then
    chartSpin (X.parent V x) (tangentSample (fun y : X.free B m => X.parent V y)
      (fun y => X.mu ⟨B, m, V, q⟩ y) X.eps Z ⟨x, h⟩) else q x

/-- The law `𝒩(0, 𝖢 ⊗ I_n)` of `Z` (L1333). -/
noncomputable def noise (n : ℕ) (B : Finset G') (m : Finset (Mark G G')) :
    Measure (X.free B m × Fin n → ℝ) := by
  classical exact Bg.gaussianCoords 0 (Matrix.kronecker (X.matC B m) (1 : Matrix (Fin n) (Fin n) ℝ))

end StepOn

end SigmaModel
