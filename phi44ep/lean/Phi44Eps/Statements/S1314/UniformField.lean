module

public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Defs.S5.Volume

/-!
# The field in a uniform source (Section 13.1): the facts without a number, and the first part of Lemma 13.1

Paper `paper/phi44eps.tex`, lines 4628–4683. "Let `M_R(λ,h)` be the mean of `φ(0)` in the free state with the cutoff `R ≤ ∞` and the uniform field `h > 0`."
`IsCutoff ε D` says that `D = D_R` for some `0 < R < ∞`, or `D = 0` (`R = ∞`). The range `0 ≤ ε ≤ 1/5` is that of Section 5, from which everything here is derived.

The existence of the free state in a uniform field, of the limit e.magn.pressure over cubes and of the limit `M(λ) = lim_{h↓0} M(λ,h)` are the background statements `FreeStateExistence`,
`PressureExists` and `SpontaneousMagnetisationExists` of `P1a/Background/FreeStates.lean`. The other facts that the paper proves in the text of Section 13.1, and cites by their displays or
by the section (lines 4673, 4679, 4722, 4739, 4767, 4813, 5360), are here:
* `UniformFieldLaw.Stmt`: translation invariance and the inequalities of Griffiths for the free state in a uniform field;
* `UniformFieldMonotone.Stmt`: the magnetisation as a function of the field and of the mass;
* `TorusPressure.Stmt`: tori have the same pressure;
* `UniformFieldLeeYang.Stmt`: e.magn.LY, in finite volume;
* `MagnetisationDerivative.Stmt`: e.magn.mean, in cubes and on tori.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **The free state in a uniform field** (unnumbered fact, lines 958, 983 and 4637). For `0 < R ≤ ∞` and `h ≥ 0` the free state in the field `h` is translation invariant, and it
satisfies the inequalities of Griffiths ("In a field `h ≥ 0` the moments and the covariances of products of spins are nonnegative", line 4637). -/
def UniformFieldLaw.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ D : Site → ℝ, IsCutoff ε D → ∀ h : ℝ, 0 ≤ h →
    LatticeLawExists ε g lam D (fun _ => h) ∧ GriffithsInequalities (latticeLaw ε g lam D fun _ => h) ∧
    ∀ a : Site, (latticeLaw ε g lam D fun _ => h).map (fun φ x => φ (x + a)) = latticeLaw ε g lam D fun _ => h

/-- **The magnetisation as a function of the field and of the mass** (unnumbered facts, lines 4644, 4739, 4813). For `0 < R ≤ ∞` and `h > 0`: `M_R(λ,h) > 0`; it does not
decrease in `h`, and `M_R(λ,h)/h` does not increase in `h` ("This mean increases with `h`, and its quotient by `h` decreases"); it does not increase in the mass ("The magnetisation
decreases in the mass"). -/
def UniformFieldMonotone.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ D : Site → ℝ, IsCutoff ε D → ∀ h : ℝ, 0 < h →
    0 < magnetisation ε g lam D h ∧
    (∀ h' : ℝ, h ≤ h' → magnetisation ε g lam D h ≤ magnetisation ε g lam D h' ∧ magnetisation ε g lam D h' / h' ≤ magnetisation ε g lam D h / h) ∧
    ∀ lam' : ℝ, lam ≤ lam' → IsFerroParam g (-lam') → magnetisation ε g lam' D h ≤ magnetisation ε g lam D h

/-- The pressure on the torus of side `N` for the cutoff `0 < R ≤ ∞` and the uniform field `h` (line 4637). As in `pressure`, for `g = ∞` the mass is left out of the matrix. -/
noncomputable def torusPressure (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : ℝ) : ℝ :=
  open Classical in
  ((N : ℝ) ^ 3)⁻¹ * Real.log (ferroPartition g (-lam) (torusCutInteraction N ε (if g = ⊤ then 0 else lam) R) fun _ => h).toReal

/-- **Tori have the same pressure** (unnumbered fact, line 4637; used at lines 4750 and 5360). Paper: "The interaction between `Q` and its complement sums to `o(|Q|)`, and therefore
tori have the same pressure." For `0 < R ≤ ∞` and `h ≥ 0`. The limit over cubes is `PressureExists.Stmt`, and the integrals are finite and positive by `FerroLawIsProbability.Stmt`. -/
def TorusPressure.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ≥0∞, 0 < R → ∀ h : ℝ, 0 ≤ h →
    Tendsto (fun N : ℕ+ => torusPressure N ε g lam R h) atTop (𝓝 (pressure ε g lam (cutKernelTop ε R) h))

/-- **The mean of the sum of the spins in a uniform field** (e.magn.LY, line 4641). Paper: "Let `X` be the sum of all spins in a cube or on a torus with `N` sites, at zero field. With the
numbers `v` and `u_j` of Lemma 5.3 for this `X`, the mean of `X/N` in the field `h` is `(1/N) ∂_h log E[e^{hX}] = (h/N)(v + ∑_j 2u_j/(1 + u_jh²))`, `v + 2∑_j u_j = E[X²]`. This mean
increases with `h`, and its quotient by `h` decreases. So its derivative is nonnegative and at most this quotient."

Form. For any finite ferromagnet; without the factor `1/N`. The derivative of the mean is the sum of the covariances, `∑_{x,y} G(h)(x,y)`. The numbers `u_j` are those of e.ferro.LYcum,
which the proof of Lemma 13.1 uses at the same time (line 4679). `u` is a sequence completed by zeros, as in `LeeYang.Stmt`. -/
def UniformFieldLeeYang.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J →
    ∃ (v : ℝ) (u : ℕ → ℝ), 0 ≤ v ∧ (∀ j, 0 ≤ u j) ∧ Summable u ∧
      v + 2 * ∑' j, u j = ∑ x, ∑ y, pairMoment (ferroLaw g b J 0) x y ∧
      (∀ n : ℕ, 2 ≤ n → (∑' j, u j ^ n) / n =
        (-1) ^ (n - 1) * jointCumulant (ferroLaw g b J 0) (fun (_ : Fin (2 * n)) φ => ∑ x, φ x) / (2 * n).factorial) ∧
      ∀ h : ℝ,
        ∑ x, fieldMean (ferroLaw g b J fun _ => h) x = h * (v + ∑' j, 2 * u j / (1 + u j * h ^ 2)) ∧
        HasDerivAt (fun h' : ℝ => ∑ x, fieldMean (ferroLaw g b J fun _ => h') x) (∑ x, ∑ y, fieldCov (ferroLaw g b J fun _ => h) x y) h ∧
        0 ≤ ∑ x, ∑ y, fieldCov (ferroLaw g b J fun _ => h) x y ∧
        (0 < h → ∑ x, ∑ y, fieldCov (ferroLaw g b J fun _ => h) x y ≤ (∑ x, fieldMean (ferroLaw g b J fun _ => h) x) / h)

/-- **The magnetisation is the derivative of the pressure** (e.magn.mean, line 4646). Paper: "So the limit, in cubes and on tori, is `M_R(λ,h) = ∂_h p_R(λ,h)`", for `h > 0`.

Form. The mean on the torus is that of the spin at `0`, by translation invariance the mean of `X/N`. The pressure is continuous on `[0,∞)`: this is used when `f'` is integrated from
`k = 0` (line 4727); it holds because the means are bounded for bounded `h`. -/
def MagnetisationDerivative.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ≥0∞, 0 < R →
    ContinuousOn (pressure ε g lam (cutKernelTop ε R)) (Set.Ici 0) ∧
    ContinuousOn (magnetisation ε g lam (cutKernelTop ε R)) (Set.Ioi 0) ∧
    ∀ h : ℝ, 0 < h →
      HasDerivAt (pressure ε g lam (cutKernelTop ε R)) (magnetisation ε g lam (cutKernelTop ε R) h) h ∧
      Tendsto (fun N : ℕ+ => fieldMean (torusCutLawTop N ε g lam R fun _ => h) 0) atTop (𝓝 (magnetisation ε g lam (cutKernelTop ε R) h))

/-- **Lemma 13.1** (`l.magn.field`, line 4652; a uniform field), first part, e.magn.cut. Paper: "Let `λ ∈ ℝ`, `0 < R < ∞` and `h > 0`. Then
`0 ≤ 1/M_R(λ,h) - 1/M(λ,h) ≤ d_R/h`."

Form. Every mass, `b > 0` for the Ising model. Both laws exist and both magnetisations are positive, so that the quotients are the paper's. -/
def UniformFieldMagnetisation.partCutoff.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R h : ℝ, 0 < R → 0 < h →
    LatticeLawExists ε g lam (cutKernel ε R) (fun _ => h) ∧ LatticeLawExists ε g lam 0 (fun _ => h) ∧
    0 < magnetisation ε g lam (cutKernel ε R) h ∧ 0 < magnetisation ε g lam 0 h ∧
    0 ≤ 1 / magnetisation ε g lam (cutKernel ε R) h - 1 / magnetisation ε g lam 0 h ∧
    1 / magnetisation ε g lam (cutKernel ε R) h - 1 / magnetisation ε g lam 0 h ≤ cutMass ε R / h

/-! ### Checks -/

/-- `M_R ≤ M`, and the interaction beyond the length `R` contributes at most `(d_R/h) M(λ,h)²` (the form used at line 4844). -/
theorem magnetisation_sub_le {m m' d h : ℝ} (hm : 0 < m) (hm' : 0 < m') (h0 : 0 ≤ 1 / m - 1 / m') (h1 : 1 / m - 1 / m' ≤ d / h) :
    m ≤ m' ∧ m' - m ≤ d / h * m' ^ 2 := by
  have h2 : m ≤ m' := (one_div_le_one_div hm' hm).1 (by linarith)
  have h3 : m' - m = (1 / m - 1 / m') * (m * m') := by field_simp
  refine ⟨h2, ?_⟩
  rw [h3]
  have h4 : 0 ≤ d / h := h0.trans h1
  calc (1 / m - 1 / m') * (m * m') ≤ d / h * (m * m') := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ d / h * (m' * m') := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hm'.le) h4
    _ = d / h * m' ^ 2 := by ring

end Phi44Eps
