module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.P1.LatticeOps
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Gaussian reference on `ℤ⁴` (paper lines 790–792, 1667–1669)

"The reference chain is also defined on `ℤ⁴`, as the limit `L → ∞` at fixed `ν`, `t` and `m`, and at `t = 0` as the limit
`t → 0` after `L → ∞`. Propositions 7.1 and 7.2, and (e.alias) for `q ∈ [-π, π]⁴` (`q ≠ 0` if `t = 0`), hold there with the
same constants." (line 790). "A convolution on a torus whose symbol is the restriction of a symbol on `ℤ⁴` has as kernel the
periodisation of the kernel on `ℤ⁴`." (line 1669)

We define the kernels on `ℤ⁴` by their symbols, the functions of a real momentum of `S8a/Symbols` (`refSymbol`,
`aliasF`, `aliasMomentum`, `momentumBox`), as Fourier integrals over `[-π, π]⁴` with the normalisation `(2π)⁻⁴` (the limit of
`N⁻⁴ ∑_q` over the momenta of the torus of side `N`). The symbols are even, so the kernels are cosine transforms. A site at
every level is a site of `ℤ⁴` (`Site`). The statement `ReferenceZ4.limit.Stmt` certifies that these are the paper's objects:
the integrands are integrable, the torus matrices at `t > 0` are the periodisations of these kernels (so the kernels are the
limits `L → ∞`), and the kernels at `t = 0` are the limits `t → 0+`. Every statement that reads a kernel
concludes `ReferenceZ4Integrable` for its arguments.

With `ℓ = b^m`, `p_k = (q + 2πk)/b` the momenta at level `m` folded by `T` onto a momentum `q` at level `m + 1`, `a_k =
Ĉ_m(ν, t)(p_k)` and `𝒟_b(q) = b² + ∑_k f_k(q)² a_k` (`= b² Ĉ_{m+1}(ν, b²t)(q)`, as `C_{m+1} = TC_mT* + I`):

* `refCovKernelZ4 b m ν t x = C_m^∞(ν, t)(0, x)`, symbol `Ĉ_m(ν, t)` (`e.alias`); `refCovZ4` of `S8a/Symbols` is its value
  at
  `t = 0` (`refCovZ4_eq`).
* `refInvZ4 b m ν t x = (C_m^∞)⁻¹(0, x)`, symbol `Ĉ_m⁻¹`.
* `refGammaZ4 b m ν t x y = Γ_m^∞(x, y)` (line 608, `Γ_m = (C_m⁻¹ + T*T)⁻¹`), from the Woodbury formula
  `Γ_m = C_m - C_m T*(I + T C_m T*)⁻¹ T C_m`: on the aliases of `q` it is the matrix `a_k δ_{kk'} - f_k f_{k'} a_k a_{k'}/𝒟_b(q)`,
  and `Γ(x, y) = (2π)⁻⁴ b⁻⁴ ∫ ∑_{k,k'} (⋯) e^{i(p_k·x - p_{k'}·y)} dq` (the plane wave `e^{ip_k·x}` at level `m` and its adjoint
  `T* e^{iq·y} = b⁻³ ∑_k f_k e^{ip_k·x}`, line 643).
* `refJZ4 b m ν t x y = J_m^∞(x, y)` (`J_m = Γ_m T*`, line 608): `J_m e^{iq·y} = b⁻¹ ∑_k (f_k a_k/𝒟_b(q)) e^{ip_k·x}`.
* `condMeanZ4 b i m ν t x y = J_{i,m}^∞(x, y)` (`J_{i,m} = C_i T^{(m-i)*} C_m⁻¹`, line 675), with `s = b^(m-i)`, the aliases
  `p_k = (q + 2πk)/s` and the mass `t/s²` at level `i`:
  `J_{i,m} e^{iq·y} = s⁻³ ∑_k f_k Ĉ_i(ν, t/s²)(p_k)/Ĉ_m(ν, t)(q) e^{ip_k·x}`.
  At `i = 0` the coefficient is `s⁻¹ ĵ(q + 2πk)` (`Ĉ_0(ν, t/s²)(p_k) = s²/A_k`), the kernel of `e.Jsymbol` (line 650).
* `quarticProfileZ4 b m ν t ys = P_m^∞(y_1, …, y_4) = ∑_x ∏_i J_{0,m}^∞(x, y_i)` (line 720), a `tsum`; statements that read it
  conclude its summability.
* The distance `|x - y|` on `ℤ⁴` is `siteNorm (x - y)` (`P1/Defs/LatticeOps`); the site `b y` is `(b : ℤ) • y`.

At `t = 0` and `q = 0` the symbols involve a division by `A_0(0) = 0` (Lean's value `0`); this is a single point, irrelevant to
the integrals.
-/

@[expose] public section

open MeasureTheory

namespace Phi44

variable (b : ℕ) [NeZero b]

/-- `𝒟_b(q) = b² + ∑_k f_k(q)² Ĉ_m(ν, t)(p_k)`, `p_k = (q + 2πk)/b`: `b²` times the symbol of `C_{m+1}(ν, b²t) = TC_mT* + I`
at the momentum `q` at level `m + 1` (paper lines 608, 643, 1665). -/
noncomputable def linkDenom (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  (b : ℝ) ^ 2 + ∑ k : Fin 4 → Fin b, aliasF b q k ^ 2 * refSymbol b m ν t (aliasMomentum b q k)

/-- The symbol of `Γ_m` on the aliases `p_k`, `p_{k'}` of `q`: `a_k δ_{kk'} - f_k f_{k'} a_k a_{k'}/𝒟_b(q)`, `a_k = Ĉ_m(p_k)`
(paper line 608; Woodbury). -/
noncomputable def gammaSymbol (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k k' : Fin 4 → Fin b) : ℝ :=
  (if k = k' then refSymbol b m ν t (aliasMomentum b q k) else 0) -
    aliasF b q k * aliasF b q k' * refSymbol b m ν t (aliasMomentum b q k) *
      refSymbol b m ν t (aliasMomentum b q k') / linkDenom b m ν t q

/-- The symbol of `J_m = Γ_m T*` on the alias `p_k` of `q`: `f_k a_k/𝒟_b(q)` (paper line 608). -/
noncomputable def linkSymbol (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin b) : ℝ :=
  aliasF b q k * refSymbol b m ν t (aliasMomentum b q k) / linkDenom b m ν t q

/-- The symbol of `J_{i,m}` on the alias `p_k = (q + 2πk)/s` of `q`, `s = b^(m-i)`: `f_k Ĉ_i(ν, t/s²)(p_k)/Ĉ_m(ν, t)(q)`
(paper lines 608, 675). -/
noncomputable def condMeanSymbol (i m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ (m - i))) : ℝ :=
  aliasF (b ^ (m - i)) q k * refSymbol b i ν (t / ((b : ℝ) ^ (m - i)) ^ 2) (aliasMomentum (b ^ (m - i)) q k) /
    refSymbol b m ν t q

/-- `C_m^∞(ν, t)(0, x)`, the covariance at level `m` on `ℤ⁴`: the kernel with symbol `Ĉ_m(ν, t)` (paper lines 790, 601). -/
noncomputable def refCovKernelZ4 (m : ℕ) (ν t : ℝ) (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * ∫ q in momentumBox, refSymbol b m ν t q * Real.cos (∑ j, q j * (x j : ℝ))

omit [NeZero b] in
/-- `refCovZ4` of `S8a/Symbols` (mass zero) is `refCovKernelZ4` at `t = 0`, read where both are the paper's `C_m^∞(0, x)`
under these conditions: odd `b ≥ 3`, `ν ∈ [1/2, 2]` and the symbol `Ĉ_m(ν, 0)` integrable on `[-π, π]⁴`. -/
theorem refCovZ4_eq (m : ℕ) (ν : ℝ) (x : Site)
    (_hb : 3 ≤ b) (_hodd : Odd b) (_hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (_h : IntegrableOn (refSymbol b m ν 0) momentumBox) :
    refCovZ4 b m ν x = refCovKernelZ4 b m ν 0 x := rfl

/-- `(C_m^∞)⁻¹(ν, t)(0, x)`, the kernel on `ℤ⁴` with symbol `Ĉ_m(ν, t)⁻¹` (paper line 790). -/
noncomputable def refInvZ4 (m : ℕ) (ν t : ℝ) (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * ∫ q in momentumBox, (refSymbol b m ν t q)⁻¹ * Real.cos (∑ j, q j * (x j : ℝ))

/-- `Γ_m^∞(x, y)` on `ℤ⁴`, for sites `x`, `y` at level `m` (paper lines 608, 790). -/
noncomputable def refGammaZ4 (m : ℕ) (ν t : ℝ) (x y : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * ((b : ℝ) ^ 4)⁻¹ *
    ∫ q in momentumBox, ∑ k : Fin 4 → Fin b, ∑ k' : Fin 4 → Fin b,
      gammaSymbol b m ν t q k k' *
        Real.cos (∑ j, (aliasMomentum b q k j * (x j : ℝ) - aliasMomentum b q k' j * (y j : ℝ)))

/-- `J_m^∞(x, y)` on `ℤ⁴`, for a site `x` at level `m` and a site `y` at level `m + 1` (paper lines 608, 790). -/
noncomputable def refJZ4 (m : ℕ) (ν t : ℝ) (x y : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * (b : ℝ)⁻¹ *
    ∫ q in momentumBox, ∑ k : Fin 4 → Fin b,
      linkSymbol b m ν t q k * Real.cos (∑ j, aliasMomentum b q k j * ((x j : ℝ) - b * (y j : ℝ)))

/-- `J_{i,m}^∞(x, y)` on `ℤ⁴`, for a site `x` at level `i ≤ m` and a site `y` at level `m`, in the chain whose mass at level
`m` is `t` (paper lines 608, 675, 650, 790). -/
noncomputable def condMeanZ4 (i m : ℕ) (ν t : ℝ) (x y : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * (((b : ℝ) ^ (m - i)) ^ 3)⁻¹ *
    ∫ q in momentumBox, ∑ k : Fin 4 → Fin (b ^ (m - i)),
      condMeanSymbol b i m ν t q k *
        Real.cos (∑ j, aliasMomentum (b ^ (m - i)) q k j * ((x j : ℝ) - ((b ^ (m - i) : ℕ) : ℝ) * (y j : ℝ)))

/-- The quartic profile on `ℤ⁴`, `P_m^∞(y_1, …, y_4) = ∑_x ∏_i J_{0,m}^∞(x, y_i)` (paper lines 720, 790), a `tsum` (junk `0`
if not summable; statements that read it conclude its summability). -/
noncomputable def quarticProfileZ4 (m : ℕ) (ν t : ℝ) (ys : Fin 4 → Site) : ℝ :=
  ∑' x : Site, ∏ i, condMeanZ4 b 0 m ν t x (ys i)

/-- The symbols of the reference on `ℤ⁴` at level `m` are integrable on `[-π, π]⁴` (so that the kernels above are the Fourier
integrals of the paper): `Ĉ_m`, `Ĉ_m⁻¹`, the symbols of `Γ_m`, `J_m` and of `J_{i,m}` for `i ≤ m`. -/
def ReferenceZ4Integrable (m : ℕ) (ν t : ℝ) : Prop :=
  IntegrableOn (refSymbol b m ν t) momentumBox ∧
  IntegrableOn (fun q => (refSymbol b m ν t q)⁻¹) momentumBox ∧
  (∀ k k' : Fin 4 → Fin b, IntegrableOn (fun q => gammaSymbol b m ν t q k k') momentumBox) ∧
  (∀ k : Fin 4 → Fin b, IntegrableOn (fun q => linkSymbol b m ν t q k) momentumBox) ∧
  ∀ i ≤ m, ∀ k : Fin 4 → Fin (b ^ (m - i)), IntegrableOn (fun q => condMeanSymbol b i m ν t q k) momentumBox

end Phi44
