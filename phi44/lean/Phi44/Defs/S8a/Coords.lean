module

public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Defs.S7.Admissible
public import Phi44.Defs.S8a.Tensor
public import Phi44.Defs.S8a.Stop

/-!
# Coordinates, the remainder and the window (paper, Definition 8.1 `d.coords`, lines 1659–1702, and lines 1814–1816)

Level `m` with side `N` (the convention `N = L/ℓ_m`); the reference at the stiffness `ν` and the mass `t` at
level `m` is `refLaw b m N ν t` (the paper's `E_{ν,t}`, line 1659), with `C_m⁻¹ = (refCov b m N ν t)⁻¹`,
`∂_t C_m⁻¹ = refInvDerivT b m N ν t`, `∂_ν C_m⁻¹ = refInvDerivNu b m N ν t` and `P_m = quarticProfile b m N ν t`.

* `refAvgDeriv b m N ν t k H xs = E_{ν,t}[∂^k H(φ_m)](xs)` and `refAvgHessian = E_{ν,t}[H''(φ_m)]`.
* `shapeDefect b m N ν t F = 𝗉_m(F) = 𝗌(F) - F̄ 𝗌(∂_t C_m⁻¹)/\overline{∂_t C_m⁻¹}` (lines 1678–1682), "with the reference at the
  stiffness and mass under consideration".
* `coordB b m N t H ν = 𝖡_ν = E_{ν,t}[H''(φ_m)] - C_m⁻¹(ν, t)` and `coordPsi b m N t H ν = Ψ(ν) = 𝗉_m(𝖡_ν)` (line 1690).
* `CoordsSetting b m N θ t H`: the standing assumptions of Definition 8.1 (line 1688): `t ∈ (0, θ]`, `t (L/ℓ_m)² ≥ 1`
  (`1 ≤ t N²`), `H` even, `C⁸`, with the symmetries of the lattice, and the averages `E_{ν,t}[H'']`, which `Ψ` reads at every
  trial stiffness, exist: the entries of `H''` are integrable under `E_{ν,t}` for every `ν ∈ [1/2, 2]`. The other "averages
  below" of line 1688, `E_{ν_m,t}[∂⁴H]` and `E_{ν_m,t}[∂⁶H]`, are read at the fitted stiffness `ν_m` only; their existence
  there is part of `IsCoords`, and not asked at other stiffnesses. The level bound `m ≤ M` is built into the side.
* `IsCoords b m N θ t H ν r g`: `(ν, r, g)` are coordinates of `H` with mass `t` (lines 1692–1694); the standing assumptions are
  part of the predicate, so "`H` has coordinates" includes them, with the integrability of the entries of `∂⁴H` and `∂⁶H`
  under `E_{ν,t}` at the coordinate `ν`.
* `coordF2`, `coordF4`: the tensors `F_2`, `F_4` (line 1696).
* `RemainderLE ϱ' θ b m N t H ν r g ε`: the remainder of `H` is at most `ε` (lines 1696–1698). The paper defines the remainder
  as the
  least `ε ≥ 0` with three bounds; the set of such `ε` is closed and upward closed, so "the remainder is at most `ε`" holds
  iff `ε` satisfies the bounds, which is the predicate. Reading of "`|F_4| + |E[∂⁶H]| ≤ ε⟦1⟧_{ϱ'}`": the two tensors have
  four and six indices, so their sum is not defined; we read it as both bounds, `|F_4| ≤ ε⟦1⟧_{ϱ'}` and
  `|E[∂⁶H]| ≤ ε⟦1⟧_{ϱ'}`, entry by entry (this is how lines 1839–1853, 2038–2047 and
  2090–2105 use and prove it; the sum of the two bounds costs a factor `2`, absorbed in `K'`). The predicate contains
  `IsCoords b m N θ t H ν r g` with the fixed `θ ≤ 1/2` of the setting (lines 801–806, 1655; the remainder is defined only for
  coordinates, line 1694) and the geometry `b ≥ 3` odd, `N` even (line 1655), hence `0 < t ≤ θ` and the integrability of the
  entries of `H''`, `∂⁴H`, `∂⁶H` under `E_{ν,t}`, so that no average it reads is a junk value.
* `InWindow cst b m N t K K' g a H ν r gm`: `H` is in the window with allowance `a ≥ 0` (lines 1814–1816), with coordinates
  `(ν, r, gm)` and mass `t` (the schedule `t_m` of a stop, `Stop.sched`), the constants `K`, `K'` and the bare coupling `g`.
  The coordinates are arguments: the window is stated for given coordinates (constants report, finding A4: they are
  quantified before the allowance `a ≤ A g_m`).

Domains. `shapeDefect` divides by `\overline{∂_t C_m⁻¹} = d_m² > 0` (Lemma 8.3, `ReferenceTotals.partRef.Stmt`);
the averages are Bochner integrals, and `CoordsSetting` (for `H''`, every `ν ∈ [1/2, 2]`) and `IsCoords` (for `∂⁴H`, `∂⁶H`, at
the coordinate `ν`) assert their integrability; the inverse `C_m⁻¹` and the law `refLaw` are
those of a positive definite `C_m(ν, t)` for `ν ∈ [1/2, 2]` and `t > 0` (`ReferenceMatrices.posDef.Stmt`), and `CoordsSetting`
and `IsCoords` restrict to these arguments. `coordB`, `coordPsi` at other arguments are literal formulas which no statement reads.
-/

@[expose] public section

open MeasureTheory

namespace Phi44

variable (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]

/-- The average `E_{ν,t}[∂^k H(φ_m)]` of the `k`-th derivative under the reference, entry by entry (paper line 1659). -/
noncomputable def refAvgDeriv (ν t : ℝ) (k : ℕ) (H : TorusField N → ℝ) (xs : Fin k → TorusSite N) : ℝ :=
  ∫ φ, derivEntry k H φ xs ∂refLaw b m N ν t

/-- The averaged Hessian `E_{ν,t}[H''(φ_m)]` as a matrix (paper line 1690). -/
noncomputable def refAvgHessian (ν t : ℝ) (H : TorusField N → ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y => ∫ φ, hessian H φ x y ∂refLaw b m N ν t

/-- `𝗉_m(F) = 𝗌(F) - F̄ 𝗌(∂_t C_m⁻¹)/\overline{∂_t C_m⁻¹}` with the reference at the stiffness `ν` and the mass `t`
(paper lines 1678–1682). -/
noncomputable def shapeDefect (ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ) : ℝ :=
  secondMoment F - matrixTotal F * secondMoment (refInvDerivT b m N ν t) / matrixTotal (refInvDerivT b m N ν t)

/-- `𝖡_ν = E_{ν,t}[H''(φ_m)] - C_m⁻¹(ν, t)` (paper line 1690). -/
noncomputable def coordB (t : ℝ) (H : TorusField N → ℝ) (ν : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  refAvgHessian b m N ν t H - (refCov b m N ν t)⁻¹

/-- `Ψ(ν) = 𝗉_m(𝖡_ν)`, with `𝗉_m` at the stiffness `ν` and the mass `t` (paper line 1690). -/
noncomputable def coordPsi (t : ℝ) (H : TorusField N → ℝ) (ν : ℝ) : ℝ :=
  shapeDefect b m N ν t (coordB b m N t H ν)

/-- The standing assumptions of Definition 8.1 (paper line 1688): `t ∈ (0, θ]` with `t (L/ℓ_m)² ≥ 1`, and `H` an even `C⁸`
function of the fields at level `m` with the symmetries of the lattice, for which the averages `E_{ν,t}[H''(φ_m)]` exist at every
trial stiffness `ν ∈ [1/2, 2]` (those of `∂⁴H` and `∂⁶H`, read at the fitted stiffness only, are in `IsCoords`; module
docstring). -/
def CoordsSetting (θ t : ℝ) (H : TorusField N → ℝ) : Prop :=
  t ∈ Set.Ioc 0 θ ∧ 1 ≤ t * (N : ℝ) ^ 2 ∧ ContDiff ℝ 8 H ∧ (∀ φ, H (-φ) = H φ) ∧ IsLatticeSymmetric H ∧
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ xs : Fin 2 → TorusSite N,
      Integrable (fun φ => derivEntry 2 H φ xs) (refLaw b m N ν t)

/-- **Definition 8.1** (`d.coords`, paper lines 1686–1694): numbers `ν ∈ [1/2, 2]`, `r` and `g` are *coordinates of `H` with
mass `t`* if `Ψ(ν) = 0`, `ν r \overline{∂_t C_m⁻¹(ν, t)} = \overline{𝖡_ν}` and `6ν²g P̄_m = \overline{E_{ν,t}[∂⁴H(φ_m)]}`,
under the standing assumptions `CoordsSetting` and the existence of the averages of `∂⁴H` and `∂⁶H` at `(ν, t)` (line 1688). -/
def IsCoords (θ t : ℝ) (H : TorusField N → ℝ) (ν r g : ℝ) : Prop :=
  CoordsSetting b m N θ t H ∧ ν ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
    (∀ xs : Fin 4 → TorusSite N, Integrable (fun φ => derivEntry 4 H φ xs) (refLaw b m N ν t)) ∧
    (∀ xs : Fin 6 → TorusSite N, Integrable (fun φ => derivEntry 6 H φ xs) (refLaw b m N ν t)) ∧
    coordPsi b m N t H ν = 0 ∧
    ν * r * matrixTotal (refInvDerivT b m N ν t) = matrixTotal (coordB b m N t H ν) ∧
    6 * ν ^ 2 * g * tensorTotal (quarticProfile b m N ν t) = tensorTotal (refAvgDeriv b m N ν t 4 H)

/-- `F_2 = 𝖡_{ν_m} - ν_m r_m ∂_t C_m⁻¹(ν_m, t)` (paper line 1696). -/
noncomputable def coordF2 (t : ℝ) (H : TorusField N → ℝ) (ν r : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  coordB b m N t H ν - (ν * r) • refInvDerivT b m N ν t

/-- `F_4 = E_{ν_m,t}[∂⁴H(φ_m)] - 6ν_m²g_m P_m` (paper line 1696); `F_4^{(m)}` of line 1812 is this tensor for `H_m`. -/
noncomputable def coordF4 (t : ℝ) (H : TorusField N → ℝ) (ν g : ℝ) (xs : Fin 4 → TorusSite N) : ℝ :=
  refAvgDeriv b m N ν t 4 H xs - 6 * ν ^ 2 * g * quarticProfile b m N ν t xs

/-- The remainder of `H` with the coordinates `(ν, r, g)` and the mass `t` is at most `ε` (paper lines 1696–1699): for all
sites and fields, `∑_y e^{ϱ'|x-y|}|F_2(x,y)| ≤ ε`, `|F_4| ≤ ε⟦1⟧_{ϱ'}`, `|E_{ν,t}[∂⁶H(φ_m)]| ≤ ε⟦1⟧_{ϱ'}` and
`|∂⁸H(φ)| ≤ ε⟦1⟧_{ϱ'}(·; φ)` (module docstring for the reading of the middle bound). The paper defines the remainder only
after coordinates have been supplied (line 1694), in the setting where `θ ∈ (0, 1/2]` is fixed before the level and the mass
(lines 592, 801–806, 1655) and `b ≥ 3` is odd, `N` even (line 1655), so the first conjunct is this geometry, `θ ≤ 1/2`, and that
`(ν, r, g)` are coordinates of `H` with mass `t ≤ θ`; it contains `t > 0`, the existence of the averages read here, and the
integrability of `∂⁶H`. -/
def RemainderLE (ϱ' θ t : ℝ) (H : TorusField N → ℝ) (ν r g ε : ℝ) : Prop :=
  (3 ≤ b ∧ Odd b ∧ Even N ∧ θ ≤ 1 / 2 ∧ IsCoords b m N θ t H ν r g) ∧
  (∀ x, ∑ y, Real.exp (ϱ' * torusDist x y) * |coordF2 b m N t H ν r x y| ≤ ε) ∧
  (∀ xs : Fin 4 → TorusSite N, |coordF4 b m N t H ν g xs| ≤ ε * env ϱ' 1 xs) ∧
  (∀ xs : Fin 6 → TorusSite N, |refAvgDeriv b m N ν t 6 H xs| ≤ ε * env ϱ' 1 xs) ∧
  ∀ (φ : TorusField N) (xs : Fin 8 → TorusSite N), |derivEntry 8 H φ xs| ≤ ε * envGrowth ϱ' 1 xs φ

/-- The energy `H` at level `m` (side `N`) is *in the window with allowance `a ≥ 0`* (paper lines 1814–1816), with the coordinates
`(ν, r, gm)` and the mass `t` (the schedule `t_m` of the stop): it is admissible of size `K √gm`, `(ν, r, gm)` are
coordinates of `H` with mass `t` with remainder at most `K' gm²`, and `a ≥ 0`, `0 < gm ≤ 2g`, `|ν - 1| ≤ 1/4`, `|r| ≤ K' gm² + a`.
The constants of Definition 7.3 are `cst`; `g` is the bare coupling. -/
def InWindow (cst : AdmConstants) (t K K' g a : ℝ) (H : TorusField N → ℝ) (ν r gm : ℝ) : Prop :=
  0 ≤ a ∧ IsAdmissible cst b m N (K * Real.sqrt gm) H ∧ IsCoords b m N cst.θ t H ν r gm ∧
    RemainderLE b m N cst.ϱ' cst.θ t H ν r gm (K' * gm ^ 2) ∧ 0 < gm ∧ gm ≤ 2 * g ∧ |ν - 1| ≤ 1 / 4 ∧
    |r| ≤ K' * gm ^ 2 + a

/-- Coordinates for an upper bound `θ` of the mass are coordinates for the upper bound `t` (the mass itself). -/
theorem IsCoords.atOwnMass {θ t : ℝ} {H : TorusField N → ℝ} {ν r g : ℝ}
    (h : IsCoords b m N θ t H ν r g) : IsCoords b m N t t H ν r g := by
  rcases h with ⟨⟨ht, hsize, hsmooth, heven, hsym, h2⟩, hν, h4, h6, hfit, hr, hg⟩
  exact ⟨⟨⟨ht.1, le_rfl⟩, hsize, hsmooth, heven, hsym, h2⟩, hν, h4, h6, hfit, hr, hg⟩

/-- Check of the definitions: the remainder bound is monotone in `ε` (the paper's remainder is a least element). -/
theorem RemainderLE.mono {ϱ' θ t : ℝ} {H : TorusField N → ℝ} {ν r g ε ε' : ℝ}
    (h : RemainderLE b m N ϱ' θ t H ν r g ε) (hε : ε ≤ ε') : RemainderLE b m N ϱ' θ t H ν r g ε' := by
  have henv : ∀ {k : ℕ} (xs : Fin k → TorusSite N), 0 ≤ env ϱ' 1 xs := fun xs =>
    Finset.sum_nonneg fun _ _ => by simp [Real.exp_nonneg]
  have henvG : ∀ {k : ℕ} (xs : Fin k → TorusSite N) (φ : TorusField N), 0 ≤ envGrowth ϱ' 1 xs φ :=
    fun xs φ => Finset.sum_nonneg fun _ _ => by
      simp only [Pi.one_apply, one_mul]
      exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨h0, fun x => (h1 x).trans hε, fun xs => (h2 xs).trans (mul_le_mul_of_nonneg_right hε (henv xs)),
    fun xs => (h3 xs).trans (mul_le_mul_of_nonneg_right hε (henv xs)),
    fun φ xs => (h4 φ xs).trans (mul_le_mul_of_nonneg_right hε (henvG xs φ))⟩

end Phi44
