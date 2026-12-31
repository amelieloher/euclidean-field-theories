module

public import Phi44Eps.Statements.S5.FieldStatements

/-!
# Volumes, tori and convergent parameters: the definitions of Sections 5.5 and 5.6

Paper `paper/phi44eps.tex`, lines 744–766, 964–1060. Literal formulas on top of `Core`.

* `cutKernelTop ε R` for `R ∈ (0,∞]`: `D_R`, and `D_∞ = 0` (line 754); `cutLawTop`, `chiTop`: the law `E_{R,h}` on `ℤ³` and `χ_R` for `0 < R ≤ ∞`. For `R < ∞` they are
  `cutLaw` and `cutSusceptibility` of the core (`cutLawTop_ofReal`, `chiTop_ofReal`), for `R = ∞` the law without cutoff and `χ(λ)`.
* `IsInteractionKernel J`: even, nonnegative off the origin and summable. The kernels `J_R`, and `J_R + sQ` of line 1687, are of this kind.
* `torusFieldLaw`: a law on the torus as a law of fields on `ℤ³`: "Functions on a torus are regarded as functions on its cube, continued by zero" (line 1026). The spins outside
  the cube `[-N/2, N/2)³` are zero, so every moment and cumulant with a site outside the cube is zero.
* `ParamsConverge`: convergence of the parameters `(ε_k, g_k, λ_k, R_k)` (line 1026).
* `exitWeight g b J Λ w`: the number `ρ_Λ(w)` (line 985), in `ℝ≥0∞`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Cutoffs `0 < R ≤ ∞` -/

/-- `D_R` for `0 < R < ∞`, and `D_∞ = 0` (line 754). -/
def cutKernelTop (ε : ℝ) (R : ℝ≥0∞) : Site → ℝ := if R = ⊤ then 0 else cutKernel ε R.toReal

/-- `D_R` on the torus of side `N` for `0 < R < ∞`, and `D_∞ = 0`. -/
def torusCutKernelTop (N : ℕ) [NeZero N] (ε : ℝ) (R : ℝ≥0∞) : TorusSite N → ℝ := if R = ⊤ then 0 else torusCutKernel N ε R.toReal

/-- The kernel of the matrix `J_R` (e.ferro.JR, line 751) on `ℤ³`, for `0 < R ≤ ∞`. For `g = ∞` its diagonal contains `λ = -b`, which does not change the law. -/
def cutInteraction (ε lam : ℝ) (R : ℝ≥0∞) : Site → ℝ := interactionKernel ε lam (cutKernelTop ε R)

/-- The matrix `J_R` on the torus of side `N`, for `0 < R ≤ ∞` (line 758). -/
def torusCutInteraction (N : ℕ) [NeZero N] (ε lam : ℝ) (R : ℝ≥0∞) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  torusMatrix N ε lam (torusCutKernelTop N ε R)

/-- The law `E_{R,h}` on `ℤ³` for `0 < R ≤ ∞`; `b = -λ` if `g = ∞`. -/
def cutLawTop (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : Field) : Measure Field := latticeLaw ε g lam (cutKernelTop ε R) h

/-- The free state that defines `cutLawTop` exists. -/
def CutLawTopExists (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : Field) : Prop := LatticeLawExists ε g lam (cutKernelTop ε R) h

/-- `χ_R` for `0 < R ≤ ∞`, with `χ_∞ = χ(λ)`. -/
def chiTop (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) : ℝ≥0∞ := susceptibility ε g lam (cutKernelTop ε R)

/-- The free law of `E_R` in the finite set `Λ`, for `0 < R ≤ ∞` (line 758), as a law of fields on `ℤ³` that vanish outside `Λ`. -/
def cutBoxLaw (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (Λ : Finset Site) : Measure Field := boxLaw g (-lam) (cutInteraction ε lam R) Λ 0

/-- The law `E_{R,h}` on the torus of side `N` for `0 < R ≤ ∞`. -/
def torusCutLawTop (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N) : Measure (TorusField N) :=
  torusLaw N ε g lam (torusCutKernelTop N ε R) h

/-- An interaction kernel on `ℤ³`: even, nonnegative off the origin, summable. Its restriction to a finite set is a ferromagnet. -/
def IsInteractionKernel (J : Site → ℝ) : Prop := (∀ x, J (-x) = J x) ∧ (∀ x, x ≠ 0 → 0 ≤ J x) ∧ Summable J

/-! ### Tori as cubes in `ℤ³` -/

/-- `x` is in the cube `[-N/2, N/2)³` of the torus of side `N` (line 758). -/
def InTorusCube (N : ℕ) (x : Site) : Prop := torusRep (torusProj N x) = x

/-- A field on the torus as a field on its cube, continued by zero (line 1026). -/
def torusToField (N : ℕ) (φ : TorusField N) : Field :=
  open Classical in fun x => if InTorusCube N x then φ (torusProj N x) else 0

/-- The law `E_{R,h}` on the torus of side `N`, `0 < R ≤ ∞`, as a law of fields on `ℤ³`. The source is the restriction of the function `h` on `ℤ³` to the cube ("the same field on
the cube", line 1060). -/
def torusFieldLaw (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : Field) : Measure Field :=
  (torusCutLawTop N ε g lam R (restrictToTorus N h)).map (torusToField N)

/-- The set `Λ` embeds into the torus of side `N` (line 993). -/
def EmbedsInTorus (N : ℕ) (Λ : Finset Site) : Prop := Set.InjOn (torusProj N) (Λ : Set Site)

/-- `∑_x E[φ(0)φ(x)]` for a law of fields on `ℤ³`, in `ℝ≥0∞`: the susceptibility of a free law, of a law on a torus (through `torusFieldLaw`), or of the free state. -/
def lawSusceptibility (μ : Measure Field) : ℝ≥0∞ := ∑' x : Site, ENNReal.ofReal (twoPoint μ x)

/-! ### Norms of families of sites, weights -/

/-- `max_i |x_i|` for a family of sites (the maximum of the Euclidean norms; `0` for the empty family). -/
def familyNorm {m : ℕ} (x : Fin m → Site) : ℝ := ⨆ i, siteNorm (x i)

/-- `max_i |x_i|` for a family of sites of the torus, with the periodic distance to the origin. -/
def torusFamilyNorm {N m : ℕ} (x : Fin m → TorusSite N) : ℝ := ⨆ i, torusNorm (x i)

/-- `ρ_Λ(w) = ∑_{u ∈ Λ} E_Λ[φ(0)φ(u)] ∑_{z ∉ Λ} J(u,z) w(z)` (line 987) for the free law in `Λ ∋ 0` with the interaction kernel `J`, and a weight `w ≥ 1`. It is a number in
`[0,∞]`: for `R = ∞` and an exponential weight the sum over `z` diverges. The terms are nonnegative, so `ENNReal.ofReal` clips nothing. -/
def exitWeight (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (w : Site → ℝ) : ℝ≥0∞ :=
  open Classical in
  ∑ u ∈ Λ, ENNReal.ofReal (twoPoint (boxLaw g b J Λ 0) u) * ∑' z : Site, if z ∈ Λ then 0 else ENNReal.ofReal (J (u - z)) * ENNReal.ofReal (w z)

/-! ### Convergent parameters -/

/-- The parameters `(ε_i, g_i, λ_i, R_i)` converge to `(ε, g, λ, R)` along the filter `l` (line 1026). Paper: "Parameters `(ε_k,g_k,λ_k,R_k)` *converge* if every entry does,
with `R_k → R ∈ (0,∞]`. If the limit is an Ising model with `b > 0`, the conditions on `g_k` and `λ_k` are `g_k → ∞` and `-λ_k/g_k → b`, or `g_k = ∞` and `b_k → b`."

Here `b = -λ` for the Ising model, so for `g = ∞` the condition reads `λ_i/g_i → λ` for the indices with `g_i < ∞` and `λ_i → λ` for those with `g_i = ∞`; both kinds may
occur in one family. All parameters are those of the section: `0 ≤ ε_i ≤ 1/5`, `0 < g_i ≤ ∞`, `b_i > 0` if `g_i = ∞`, `0 < R_i ≤ ∞`; for the family it is enough that
they are so eventually. A sequence is the case `l = atTop` on `ℕ`; the general filter gives convergence that is uniform on compact sets of parameters. -/
def ParamsConverge {ι : Type*} (l : Filter ι) (εs : ι → ℝ) (gs : ι → ℝ≥0∞) (lams : ι → ℝ) (Rs : ι → ℝ≥0∞) (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) : Prop :=
  (∀ᶠ i in l, εs i ∈ Set.Icc (0 : ℝ) (1 / 5) ∧ IsFerroParam (gs i) (-lams i) ∧ 0 < Rs i) ∧
  (ε ∈ Set.Icc (0 : ℝ) (1 / 5) ∧ IsFerroParam g (-lam) ∧ 0 < R) ∧
  Tendsto εs l (𝓝 ε) ∧ Tendsto gs l (𝓝 g) ∧ Tendsto Rs l (𝓝 R) ∧
  (g < ⊤ → Tendsto lams l (𝓝 lam)) ∧
  (g = ⊤ → Tendsto (fun i => if gs i = ⊤ then lams i else lams i / (gs i).toReal) l (𝓝 lam))

/-! ### Sources on `ℤ³` -/

/-- `h` grows at most like a power of `|x|` (line 1060): `|h(x)| ≤ a (1 + |x|)^p`. -/
def HasGrowth (a : ℝ) (p : ℕ) (h : Field) : Prop := ∀ x, |h x| ≤ a * (1 + siteNorm x) ^ p

/-- The sources for which the paper defines `E_{R,h}` on `ℤ³` (lines 1058–1060): finite support for `0 < R ≤ ∞`, or growth of at most a power of `|x|` if `R < ∞` and
`χ_R < ∞`. -/
def AdmissibleSource (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : Field) : Prop :=
  (Function.support h).Finite ∨ (R < ⊤ ∧ chiTop ε g lam R < ⊤ ∧ ∃ a p, HasGrowth a p h)

/-! ### Checks -/

theorem cutLawTop_ofReal (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) {R : ℝ} (hR : 0 < R) (h : Field) : cutLawTop ε g lam (ENNReal.ofReal R) h = cutLaw ε g lam R h := by
  simp [cutLawTop, cutLaw, cutKernelTop, ENNReal.toReal_ofReal hR.le]

theorem chiTop_ofReal (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) {R : ℝ} (hR : 0 < R) : chiTop ε g lam (ENNReal.ofReal R) = cutSusceptibility ε g lam R := by
  simp [chiTop, cutSusceptibility, cutKernelTop, ENNReal.toReal_ofReal hR.le]

theorem cutLawTop_top (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (h : Field) : cutLawTop ε g lam ⊤ h = latticeLaw ε g lam 0 h := by
  simp [cutLawTop, cutKernelTop]

theorem chiTop_top (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : chiTop ε g lam ⊤ = susceptibility ε g lam 0 := by
  simp [chiTop, cutKernelTop]

/-- `χ_R` is the susceptibility of the law `E_R`. -/
theorem chiTop_eq_lawSusceptibility (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) : chiTop ε g lam R = lawSusceptibility (cutLawTop ε g lam R 0) := rfl

/-- The kernels `D` with `0 < R ≤ ∞` are those of `IsCutoff` in the core. -/
theorem isCutoff_iff {ε : ℝ} {D : Site → ℝ} : IsCutoff ε D ↔ ∃ R : ℝ≥0∞, 0 < R ∧ D = cutKernelTop ε R := by
  constructor
  · rintro (rfl | ⟨R, hR, rfl⟩)
    · exact ⟨⊤, ENNReal.zero_lt_top, by simp [cutKernelTop]⟩
    · exact ⟨ENNReal.ofReal R, ENNReal.ofReal_pos.2 hR, by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]⟩
  · rintro ⟨R, hR, rfl⟩
    by_cases h : R = ⊤
    · exact .inl (by simp [cutKernelTop, h])
    · exact .inr ⟨R.toReal, ENNReal.toReal_pos hR.ne' h, by simp [cutKernelTop, h]⟩

/-- Every site of the torus has its representative in the cube, and there `torusToField` returns the field on the torus. -/
theorem torusToField_torusRep {N : ℕ} (φ : TorusField N) (x : TorusSite N) : torusToField N φ (torusRep x) = φ x := by
  simp [torusToField, InTorusCube, torusProj_torusRep]

theorem measurable_torusToField (N : ℕ) : Measurable (torusToField N) := by
  refine Measurable.of_eval fun x => ?_
  unfold torusToField
  by_cases hx : InTorusCube N x
  · simp only [hx, ite_true]; exact measurable_pi_apply _
  · simp only [hx, ite_false]; exact measurable_const

/-- An interaction kernel gives a ferromagnet on every finite set of sites. -/
theorem isFerromagnetic_kernelMatrix {J : Site → ℝ} (hJ : IsInteractionKernel J) (Λ : Finset Site) : IsFerromagnetic (kernelMatrix J Λ) := by
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => hJ.2.1 _ fun h => hxy (Subtype.ext (sub_eq_zero.1 h))⟩
  have h := hJ.1 (x.1 - y.1)
  rwa [neg_sub] at h

end Phi44Eps
