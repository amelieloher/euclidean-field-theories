module

public import YMFlow.M3.Statements.Common
public import YMFlow.Paper.Defs.S13
public import YMFlow.Paper.Defs.S13Cube

/-!
# Statements: shared definitions, the roots of M5 and M6 and their composition

M4, M5 and M6 are Corollary 4.3 (c.matrix, 04:86-100), Theorem D (t.typical, 01:176-182, with Lemma
l.localmatrix, 13:11-19) and Theorem E (t.cubeenergy, 01:194-200, with its eleven lemmas, 13:115-434) of
the paper. One folder for the three milestones: the milestone of a node is a field of the
table. Conventions as in M2 and M3:
* shape `Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε)`; the flow `F : Flow K` and the level are quantified
  inside, constants in the order of the paper;
* a node which lives in the setting of Corollary c.exit (13:148, "In this subsection and the next, $m\le M$ in
  the setting of Corollary c.exit") is a **θ-node**: `∀ θ, K.IsTwoLoopNumber θ → …`, read with the θ-copies of
  M2 (`ExitAtTh`, `IsExitLevelTh`, `Flow.IsExitFlowTh`), so that it needs M2 only and not M3;
* the roots are the printed theorems (`Construction.TypicalAt`, `Construction.CubeEnergyAt`) in the
  modular form `M2.ModularPart` read by `M2.coreMain_of_M2`, composed with M3's root (`51/121` is the two-loop
  number).

Defined here:
* `Construction.TypicalAtTh`, `Construction.CubeEnergyAtTh`: the θ-copies of `TypicalAt`, `CubeEnergyAt`
  (bodies unchanged but for `ExitSettingTh`, `IsExitLevelTh`, `IsExitFlowTh`), with `typicalAtTh_51`,
  `cubeEnergyAtTh_51`;
* `M456.ExitLevels`: the levels `m ≤ M` of the setting of c.exit for `θ` (13:148);
* `M456.LpLe`: an `L^p` bound with measurability;
* blocks of matrices at pairs of links (`blockOf`, 13:6 "the norm $|Q(e,f)|$ of its block"), the periodic
  block of a form of `ℤ⁴` (`perFormBlock`, 04:84 "act on a torus as periodic kernels"), `⟨B, K_m B⟩` on a torus
  (`torusKForm`), the distance from a point to the nearest vertex of a plaquette (`plaqVertDist`, 13:16);
* links and plaquettes of the torus in the coordinates of a root `z` (`linkAt`, `plaqAt`, 13:189-191), the
  restriction of a field of `ℤ⁴` to the internal links of `Y_r` (`restrictBox`, 13:180), the `ℓ²` inner
  product of Lie fields (`lieInner`), the finite set of the links of a torus in a set (`finLinks`), `𝔮A` and
  `⟨u, v⟩` for matrices and vectors indexed by links and basis elements (`lmatApply`, `vecInner`, 13:306);
* `M456.modularPart_of_th`: a part in the θ-form and M3's root give the part in the modular form at
  `51/121` (the composers of the roots, `Roots.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Construction

variable (K : Construction N ε)

/-- **Theorem t.typical for `θ`** (01:176-182): the predicate `TypicalAt` (Paper/Defs/Main.lean) with the exit
setting, the exit level and the exit flows of `θ` (M2 `ExitSettingTh`, `IsExitLevelTh`, `IsExitFlowTh`);
`typicalAtTh_51` identifies it with `TypicalAt` at `θ = 51/121`. -/
def TypicalAtTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧ K.KmDomain ∧
  ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ,
    K.IsExitLevelTh θ δ β M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧ (∀ m (hM : m ≤ M), 3 ≤ F.abar m (hdef m hM)) ∧
      ∀ m (hM : m ≤ M) (a : Pt (Torus (F.side m))) (s : ℕ),
        (s : ℝ) ≤ F.abar m (hdef m hM) ^ D → s + 1 ≤ ((F.side m : ℕ+) : ℕ) →
        MeasurableSet {U | C * Real.log (F.abar m (hdef m hM)) / Real.sqrt (F.abar m (hdef m hM)) <
            matOpNorm (restrictLinks (internalLinks (torusCube a s))
              ((F.abar m (hdef m hM))⁻¹ • formMat (F.cgm m (hdef m hM) U) - F.Ktransported m U))} ∧
        F.law m (hdef m hM) {U | C * Real.log (F.abar m (hdef m hM)) / Real.sqrt (F.abar m (hdef m hM)) <
            matOpNorm (restrictLinks (internalLinks (torusCube a s))
              ((F.abar m (hdef m hM))⁻¹ • formMat (F.cgm m (hdef m hM) U) - F.Ktransported m U))} ≤
          ENNReal.ofReal (C * Real.exp (-(c * Real.log (F.abar m (hdef m hM)) ^ 2)))

/-- **Theorem t.cubeenergy for `θ`** (01:194-200): the predicate `CubeEnergyAt` with the exit setting, the exit
level and the exit flows of `θ` (the exponent `θ` of the theorem is a different number, bound inside). -/
def CubeEnergyAtTh (θ δ : ℝ) (j : ℕ) (βbar : ℝ) : Prop :=
  K.ExitSettingTh θ δ j βbar ∧
  ∃ θ' c C : ℝ, 0 < θ' ∧ 0 < c ∧ 0 < C ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∃ hdef : ∀ m, m ≤ M → F.Def m,
      K.ObservedUpTo F M hdef ∧
      ∀ m (hM : m ≤ M),
        3 ≤ F.abar m (hdef m hM) ∧
        2 ≤ F.abar m (hdef m hM) ^ θ' ∧
        F.abar m (hdef m hM) ^ θ' < (1 / 2) * (((F.side m : ℕ+) : ℕ) - 1 : ℝ) ∧
        ∀ R : ℕ, 2 ≤ R → (R : ℝ) ≤ F.abar m (hdef m hM) ^ θ' →
          0 < F.cgmStar m (hdef m hM) ∧ F.cgmStar m (hdef m hM) < ⊤ ∧ F.cgmDir m (hdef m hM) R < ⊤ ∧
          c * (R : ℝ) ^ (-8 : ℤ) ≤
            (F.cgmDir m (hdef m hM) R).toReal / (F.cgmStar m (hdef m hM)).toReal - 1 ∧
          (F.cgmDir m (hdef m hM) R).toReal / (F.cgmStar m (hdef m hM)).toReal - 1 ≤
            C * (R : ℝ) ^ (-8 : ℤ)

theorem typicalAtTh_51 (δ : ℝ) (j : ℕ) (βbar : ℝ) :
    K.TypicalAtTh (51 / 121) δ j βbar = K.TypicalAt δ j βbar := by
  simp only [TypicalAtTh, TypicalAt, exitSettingTh_51, isExitLevelTh_51, Flow.isExitFlowTh_51]

theorem cubeEnergyAtTh_51 (δ : ℝ) (j : ℕ) (βbar : ℝ) :
    K.CubeEnergyAtTh (51 / 121) δ j βbar = K.CubeEnergyAt δ j βbar := by
  simp only [CubeEnergyAtTh, CubeEnergyAt, exitSettingTh_51, isExitLevelTh_51, Flow.isExitFlowTh_51]

end Construction

namespace M456

/-! ## The setting of Corollary c.exit and `L^p` bounds -/

/-- **The levels of the setting of c.exit for `θ`** (13:148, "In this subsection and the next, $m\le M$ in the
setting of Corollary c.exit"): for every exit data with the conclusions of c.exit for `θ` with the constant
`C_x` and the floor `β_**`, every `β ≥ β̄`, the exit level `M`, every allowed side and history and every
`m ≤ M`, the field `U_m` is defined and `P` holds at the level `m` (the form of M2 `LocalExp.Bound`). -/
def ExitLevels (K : Construction N ε) (θ Cx βss : ℝ) (P : (Fl : Flow K) → (m : ℕ) → Fl.Def m → Prop) :
    Prop :=
  ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ), K.ExitAtTh θ Cx βss δ j βbar → ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ,
    K.IsExitLevelTh θ δ β M → ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : Fl.Def m,
      P Fl m hm

/-- `‖f‖_{L^p(μ)} ≤ b`, with `f` almost everywhere strongly measurable (so that the bound is not read with
Mathlib's value of the lower integral of a non-measurable function). -/
def LpLe {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0∞) (f : Ω → ℝ) (b : ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ eLpNorm f p μ ≤ ENNReal.ofReal b

/-! ## Blocks of matrices at pairs of links -/

/-- The block `Q(e,f)` at the links `e`, `f` of a matrix indexed by links and basis elements (13:6, "For a
quadratic form~$Q$ and links $e,f$ we use the norm $|Q(e,f)|$ of its block"; 04:20): a square matrix on the
basis of the Lie algebra. Its norm is `matOpNorm`, the operator norm in the orthonormal basis `lieBasis`, so
that `matOpNorm (blockOf M e f)` is the norm of the bilinear form `(X, Y) ↦ Q(X at e, Y at f)`. -/
def blockOf {L : ℕ+} (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ) (e f : Link (Torus L)) :
    Matrix (LieIdx N) (LieIdx N) ℝ :=
  fun a b => M (e, a) (f, b)

/-- The block at `(e,f)` of a form `F` of degree two on `ℤ⁴` acting on the torus of side `L` as a periodic
kernel (04:84, "where $K_m$ and $D^2W_{m,h}(1)$ act on a torus as periodic kernels"; M1 `perKern` for scalar
kernels): `Σ_{f' above f} F(e', f')[u_a, u_b]`, `e'` the standard lift of `e`. The paper's block when the sum
converges absolutely, as it does for the forms `D^2W_{m,h}(1)` of local actions (part (i) of d.admissible). -/
def perFormBlock (L : ℕ+) (F : Form N 2) (e f : Link (Torus L)) : Matrix (LieIdx N) (LieIdx N) ℝ :=
  fun a b => ∑' f' : (projLink L ⁻¹' {f}), F ![liftLink e, f'] ![lieBasis N a, lieBasis N b]

/-- `⟨B, K B⟩ = Σ_{e,f} K^Λ(e,f) ⟨B_e, B_f⟩` for a scalar kernel `K` of `ℤ⁴` acting on the fields of the torus
of side `L` as the periodic kernel (M1 `perKern`; 04:84, 04:91). -/
def torusKForm (L : ℕ+) (Kk : Kern) (B : Field (Torus L) (Lie N)) : ℝ :=
  ∑ e, ∑ f, perKern L L Kk e f * inner ℝ (B e) (B f)

/-- `dist(x, p)`, the distance from the point `x` to the nearest vertex of the plaquette `p` (13:16), in the
Core's torus distance `pdist`; the vertices of `p` are the endpoints of its four links. -/
def plaqVertDist {L : ℕ+} (x : Pt (Torus L)) (p : Plaq (Torus L)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin 4 =>
    min (pdist x (p.links k).1) (pdist x (p.links k).tgt)

/-! ## Coordinates relative to a root, boxes of `ℤ⁴`, fields of `ℤ⁴` -/

/-- The link `z + e` of the torus of side `L` for a link `e` of `ℤ⁴` (13:189-191, "For a cube with another
centre we use the centre as the root"; the links of `Y_r` around `z` in the coordinates of `ℤ⁴`). -/
def linkAt {L : ℕ+} (z : Pt (Torus L)) (e : Link ℤ) : Link (Torus L) := (z + proj L e.1, e.2)

/-- The plaquette `z + q` of the torus of side `L` for a plaquette `q` of `ℤ⁴`. -/
def plaqAt {L : ℕ+} (z : Pt (Torus L)) (q : Plaq ℤ) : Plaq (Torus L) := (z + proj L q.1, q.2)

open Classical in
/-- The restriction of a field of `ℤ⁴` to the internal links of `Y_r = [-r, r]⁴` (M1 `InBox`), by zeros
elsewhere (13:180, "the restriction of $\psi_j(K_m)f_{p,\xi}$ to the internal links of~$Y_r$"). -/
def restrictBox {M : Type} [Zero M] (r : ℕ) (f : Field ℤ M) : Field ℤ M :=
  fun e => if InBox r e then f e else 0

/-- `⟨f, g⟩ = Σ_e ⟨f_e, g_e⟩` for Lie fields on `ℤ⁴` (13:150); a `tsum`, a finite sum at every use (one of the
two fields has finite support) or an absolutely convergent one. -/
def lieInner (f g : Field ℤ (Lie N)) : ℝ := ∑' e, inner ℝ (f e) (g e)

open Classical in
/-- The finite set of the links of a torus in a set `S` of links (for Core `IsCk`, which reads a `Finset`). -/
def finLinks {L : ℕ+} (S : Set (Link (Torus L))) : Finset (Link (Torus L)) := Finset.univ.filter (· ∈ S)

/-- `(𝔮A)_x = Σ_y 𝔮(x,y)⟨u_{y.2}, A_{y.1}⟩` for a matrix indexed by links and basis elements (13:303), in the
coordinates of the basis (`coordOf`); a `tsum`, absolutely convergent at every use. -/
def lmatApply (q : LMat N) (A : Field ℤ (Lie N)) (x : Link ℤ × LieIdx N) : ℝ :=
  ∑' y, q x y * coordOf A y

/-- `⟨u, v⟩ = Σ_x u_x v_x` for vectors indexed by links and basis elements (13:306). -/
def vecInner (u v : Link ℤ × LieIdx N → ℝ) : ℝ := ∑' x, u x * v x

/-! ## Composition of the roots -/

/-- A part in the θ-form for every two-loop number gives the part at `51/121` in the modular form, with M3's
root. -/
theorem modularPart_of_th (K : Construction N ε) (P : ℝ → ℝ → ℕ → ℝ → Prop) (P51 : ℝ → ℕ → ℝ → Prop)
    (hP : ∀ δ j βbar, P (51 / 121) δ j βbar = P51 δ j βbar)
    (h : ∀ θ : ℝ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ (P θ)) (h3 : M3.Root.Stmt N ε K) :
    M2.ModularPart K P51 := by
  intro C hC
  obtain ⟨β₁, hβ⟩ := h _ h3 C hC
  refine ⟨β₁, fun βss hss δ j βbar hX => ?_⟩
  rw [← hP]
  exact hβ βss hss δ j βbar (by rw [Construction.exitAtTh_51]; exact hX)

end M456

end YMFlow
