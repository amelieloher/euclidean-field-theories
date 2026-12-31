module

public import YMFlow.M2.Statements.Flow
public import YMFlow.Paper.Defs.S11Op
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Paper.Defs.AppB

/-!
# Packet P6: the domains of Section 11 (job M2R8)

Further clauses of statements of `OneLoop.lean`, in a module of their own so
that `OneLoop.lean` stays within 1000 lines; `OneLoop.lean` imports it and names each part in its statement:
* `Covariant.PartDom`, a conjunct of `Covariant.Stmt` (l.covariant): the domains of the sums, integrals and contours
  of the `S11`, `S11Calc` definitions (11:104-110, 11:128-137, 11:155-157), and the trace derivatives for
  families with locally uniform decay (`IsCovDiffFamilyLoc`);
* `CritField.SmoothZ`, `CritField.InvDecay`, conjuncts of `CritField.Body` (x.critfield, l.criticalfield (i)): the
  smooth dependence on bounded coarse fields on `ℤ⁴` (11:180, 11:234) and one decay bound for every inverse `𝒞(V)`
  (11:182, 11:210-214);
* `CritCoeff.SmoothLogZ`, a conjunct of `CritCoeff.Body` (x.critcoeff, l.criticalfield (ii)): the smooth dependence
  of `log 𝒞(V)` (11:220-234).
Also here, moved unchanged from `OneLoop.lean` (they are used in this module): `IsCov`, `IsPosCov`, `cellZ`, `cellT`.
Paper lines `11:n` are lines of the paper, 11-coefficients.tex. Conventions of `OneLoop.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexOrder ENNReal

namespace YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- **A covariant `t`-kernel** (11:106-110): there are coefficients `𝒪_{z,n}` with
`TKernel.IsCovariantWith`. -/
def IsCov {ι ι' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (O : TKernel ι ι') : Prop :=
  ∃ Oz, O.IsCovariantWith adE adE' Oz

/-- `𝒪` is self-adjoint, covariant, with positive definite symbol at `t = 0` (as in 11:133). -/
def IsPosCov {ι : Type} [Fintype ι] (adE : Matrix ι ι ℝ) (O : TKernel ι ι) : Prop :=
  ∃ Oz, O.IsCovariantWith adE adE Oz ∧ O.adj = O ∧ ∀ k, (tSymbol Oz 0 k).PosDef

/-- The coarse cell `⌊x/b⌋` of a fine point of `ℤ⁴` (11:171). -/
def cellZ (b : ℕ) (x : Pt ℤ) : Pt ℤ := fun α => x α / (b : ℤ)

/-- The coarse cell of a fine point of the torus of side `L_f = bL_c`. -/
def cellT (b : ℕ) {Lf : ℕ+} (Lc : ℕ+) (x : Pt (Torus Lf)) : Pt (Torus Lc) :=
  fun α => (((x α).val / b : ℕ) : ZMod Lc)

/-- A complex kernel (11:104 with complex entries, for the resolvents of 11:155): `|𝒪(y,y')| ≤
C(1+|y|+|y'|)^C exp(-c|y-y'|)`, entrywise (the bound of `KernelM.IsKernel`). -/
def IsKernelC {ι ι' : Type} (O : KernelC ι ι') : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ y y' i j, ‖O y y' i j‖ ≤
    C * (1 + pdist y 0 + pdist y' 0 : ℝ) ^ C * Real.exp (-(c * pdist y y'))

/-- **A differentiable family of covariant `t`-kernels with locally uniform decay** on a set `S` (
M2C6A 3; 11:137, 11:142, "a differentiable family"): as `IsCovDiffFamily` of `OneLoop.lean`, except that the bound
`Ce^{-c|z|}` of the coefficients of `𝒪_ϑ` and `𝒪'_ϑ` is uniform only on `S ∩ (ϑ₀-ρ, ϑ₀+ρ)`, for every `ϑ₀ ∈ S`.
`IsCovDiffFamily` (one bound on all of `S`, as on the compact paths of x.detinterp) implies it. -/
def IsCovDiffFamilyLoc {ι ι' : Type} [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (O O' : ℝ → TKernel ι ι') (S : Set ℝ) : Prop :=
  ∃ Oz Oz' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι' ℝ,
    (∀ θ ∈ S, (O θ).IsCovariantWith adE adE' (Oz θ) ∧ (O' θ).IsCovariantWith adE adE' (Oz' θ)) ∧
    (∀ θ₀ ∈ S, ∃ ρ c C : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ θ ∈ S, |θ - θ₀| < ρ → ∀ z n i j,
      |Oz θ z n i j| ≤ C * Real.exp (-(c * pdist z 0)) ∧ |Oz' θ z n i j| ≤ C * Real.exp (-(c * pdist z 0))) ∧
    ∀ θ ∈ S, ∀ n y y' i j, HasDerivWithinAt (fun s => O s n y y' i j) (O' θ n y y' i j) S θ

namespace Covariant

/-- **The domains of l.covariant**: the sums and integrals of the definitions which
l.covariant reads converge absolutely, and the contour of `f(𝒪)` is the paper's.
* 11:104, "Kernels act on functions~$f$ of polynomial growth": these sums converge absolutely;
* 11:106, "by the absolute convergence of the sums": the sums of the composition of two kernels converge absolutely,
  real (`KernelM.comp`) and complex (`KernelC.comp`), and the composition of complex kernels is a kernel;
* 11:111: the Fourier sums of a covariant `t`-kernel converge absolutely, those of the symbol (`tSymbol`) and of the
  row `y = 0` (`KernelC.symbol0`, read by `TKernelC.inv`, `specLo`, `specHi`); the symbols are integrable on
  `[-π,π]⁴`, and so are the products of `Part2` (11:128-132);
* 11:133, 11:155, "has an inverse with an exponentially decaying kernel": for a translation invariant complex kernel
  with exponentially decaying coefficients and a symbol invertible at every `k`, the integrand of `KernelC.invTI` is
  integrable and `KernelC.invTI` is a kernel;
* 11:133-137, 11:155, for `𝒪` self-adjoint and covariant with `𝒪̂_0(k)` positive definite (`IsPosCov`): `0 < specLo
  ≤ specHi` (the first only when `ι` is nonempty: for `ι` empty the zero kernel satisfies `IsPosCov` and `specLo = 0`, and every
  contour clause is vacuous), the norms of the symbols are bounded (`specHi` is not the value of an unbounded supremum), and the
  numerical range of every `𝒪̂_0(k)` lies in `[specLo, specHi]`, so the circle of `holoC` (through `specLo/2` and
  `2 specHi`) has a positive radius, lies in the right half plane and encloses all eigenvalues; at every `λ` off
  this interval the inverse of `λ - 𝒪^{[0]}` (`KernelC.invTI`) and the coefficients of the resolvent `(λ - 𝒪)⁻¹` are
  kernels, so that all the convolutions of `TKernelC.inv` converge absolutely (second clause); for `f` holomorphic
  in the right half plane the integrands of `holoC` are integrable on every circle in the right half plane around
  `[specLo, specHi]`, and the integral over every such circle is `holoC f` ("a contour … around the eigenvalues",
  11:136; Cauchy's theorem, 11:155);
* 11:137, 11:142, "for a differentiable family": the trace derivatives of `Part3` and `Part4` for families with
  locally uniform decay (`IsCovDiffFamilyLoc`) on a convex set. -/
def PartDom : Prop :=
  (∀ (ι ι' : Type) (O : KernelM ι ι'), O.IsKernel → ∀ f : Pt ℤ → ι' → ℝ,
    (∃ (C : ℝ) (k : ℕ), ∀ y j, |f y j| ≤ C * (1 + pdist y 0 : ℝ) ^ k) →
      ∀ y i j, Summable fun y' => |O y y' i j * f y' j|) ∧
  (∀ (ι ι' ι'' : Type) (O : KernelM ι ι') (O' : KernelM ι' ι''), O.IsKernel → O'.IsKernel →
    ∀ y y'' i j k, Summable fun y' => |O y y' i j * O' y' y'' j k|) ∧
  (∀ (ι ι' ι'' : Type) [Fintype ι'] (O : KernelC ι ι') (O' : KernelC ι' ι''), IsKernelC O → IsKernelC O' →
    (∀ y y'' i j k, Summable fun y' => ‖O y y' i j * O' y' y'' j k‖) ∧ IsKernelC (O.comp O')) ∧
  (∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ) (O : TKernel ι ι')
    (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ), O.IsCovariantWith adE adE' Oz → ∀ (n : Fin 3) (i : ι) (j : ι'),
      (∀ k : Dir → ℝ, (Summable fun z => ‖((Oz z n i j : ℝ) : ℂ) * ewave k z‖) ∧
        Summable fun z => ‖O.toC n 0 z i j * ewave k z‖) ∧
      IntegrableOn (fun k => tSymbol Oz n k i j) kbox) ∧
  (∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ) (O : TKernel ι ι')
    (O' : TKernel ι' ι) (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (Oz' : Pt ℤ → Fin 3 → Matrix ι' ι ℝ),
    O.IsCovariantWith adE adE' Oz → O'.IsCovariantWith adE' adE Oz' → ∀ a b : Fin 3,
      IntegrableOn (fun k => (tSymbol Oz a k * tSymbol Oz' b k).trace) kbox) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (O : KernelC ι ι),
    (∃ c C : ℝ, 0 < c ∧ ∀ y z i j, O y (y + z) i j = O 0 z i j ∧
      ‖O 0 z i j‖ ≤ C * Real.exp (-(c * pdist z 0))) → (∀ k, IsUnit (O.symbol0 k)) →
      (∀ y y' i j, IntegrableOn (fun k => (O.symbol0 k)⁻¹ i j * star (ewave k (y' - y))) kbox) ∧
        IsKernelC (KernelC.invTI O)) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ) (O : TKernel ι ι), IsPosCov adE O →
    (Nonempty ι → 0 < O.specLo) ∧ O.specLo ≤ O.specHi ∧ BddAbove (Set.range fun k => frobC ((O.toC 0).symbol0 k)) ∧
    (∀ (k : Dir → ℝ) (v : ι → ℂ),
      O.specLo * (∑ i, star (v i) * v i).re ≤ (∑ i, ∑ j, star (v i) * ((O.toC 0).symbol0 k i j * v j)).re ∧
      (∑ i, ∑ j, star (v i) * ((O.toC 0).symbol0 k i j * v j)).re ≤ O.specHi * (∑ i, star (v i) * v i).re) ∧
    (∀ lam : ℂ, (∀ x ∈ Set.Icc O.specLo O.specHi, (x : ℂ) ≠ lam) →
      IsKernelC (KernelC.invTI ((lam • TKernelC.one - O.toC : TKernelC ι ι) 0)) ∧ ∀ n, IsKernelC (O.resolvent lam n)) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.re} → ∀ (c : ℂ) (R : ℝ), 0 < R →
      Metric.closedBall c R ⊆ {z | 0 < z.re} → (∀ x ∈ Set.Icc O.specLo O.specHi, dist (x : ℂ) c < R) →
      ∀ n y y' i j, CircleIntegrable (fun z => f z * O.resolvent z n y y' i j) c R ∧
        (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z * O.resolvent z n y y' i j) =
          O.holoC f n y y' i j) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ), adE.transpose = -adE →
    ∀ (O O' : ℝ → TKernel ι ι) (S : Set ℝ), Convex ℝ S → IsCovDiffFamilyLoc adE adE O O' S →
      (∀ θ ∈ S, (O θ).adj = O θ ∧
        ∀ Oz, (O θ).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef) →
      ∀ θ ∈ S, ∀ n : Fin 3,
        HasDerivWithinAt (fun s => (O s).trLog n) (((O θ).inv.mul (O' θ)).Tr n) S θ) ∧
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (adE : Matrix ι ι ℝ)
    (adE' : Matrix ι' ι' ℝ), adE.transpose = -adE → adE'.transpose = -adE' →
    ∀ (A A' : ℝ → TKernel ι ι') (Ainv : ℝ → TKernel ι' ι) (S : Set ℝ), Convex ℝ S →
      IsCovDiffFamilyLoc adE adE' A A' S →
      (∀ θ ∈ S, IsCov adE' adE (Ainv θ) ∧ (A θ).mul (Ainv θ) = TKernel.one ∧
        (Ainv θ).mul (A θ) = TKernel.one) →
      ∀ θ ∈ S, ∀ n : Fin 3,
        HasDerivWithinAt (fun s => jfrak (A s) n) (((Ainv θ).mul (A' θ)).Tr n) S θ

end Covariant

namespace CritField

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- **The smooth dependence on bounded coarse fields on `ℤ⁴`** (11:180, "it depends
smoothly on~$V$"; 11:234, "On~$\Z^4$ the construction is the same, with bounded fields"): for every family `U_*`,
`𝒞` of critical points and inverses (`IsCfieldZ`) at the coarse fields with `|V_e| ≤ r'`, in the chart
`V = exp(B)` on the open ball `‖B‖_∞ < r'` of the bounded Lie fields (`lp … ∞`; there `|V_e| ≤ |B_e| < r'`): the map
`𝒞` of critical points and inverses (`IsCfieldZ`) at the coarse fields with `|V_e| ≤ r'`, in the chart
`critHessZ`) and of `𝒞`, are `C^∞`. -/
def SmoothZ (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) : Prop :=
  ∀ (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (Cst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ),
    (∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → IsCfieldZ K W0 r V (Ustar V) (Cst V)) →
    (∃ Lg : lp (fun _ : Link ℤ => Lie N) ∞ → lp (fun _ : Link ℤ => Lie N) ∞,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Lg (Metric.ball 0 r') ∧
      ∀ B ∈ Metric.ball (0 : lp (fun _ : Link ℤ => Lie N) ∞) r', ∀ e,
        Lg B e = logSU (Ustar (expField fun f => B f) e)) ∧
    ∀ p p' : FreeLinkZ K.b N,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B : lp (fun _ : Link ℤ => Lie N) ∞ =>
        critHessZ K W0 (expField fun f => B f) (Ustar (expField fun f => B f)) p p') (Metric.ball 0 r') ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B : lp (fun _ : Link ℤ => Lie N) ∞ =>
        Cst (expField fun f => B f) p p') (Metric.ball 0 r')

/-- **One decay bound for every `𝒞(V)`** (11:182, "an inverse~$\mathcal C(V)$ with an
exponentially decaying kernel"; 11:210-214: the Neumann series of `Φ''⁻¹` converges in `‖·‖_{ν'}` with norm at most
`C`, uniformly in `V` and `Λ`): there are `c, C > 0` such that every entry of the inverse `𝒞(V)` at the critical point
is at most `Ce^{-c d}`, `d` the distance of the coarse cells of the two links, for all coarse fields with
`B ↦ log U_*(exp B)` into the bounded fine fields, and every coefficient of the second derivative at `U_*` (
x.critcoeff at the order `0` cannot serve its own proof (11:215-218 use this one). -/
def InvDecay (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) : Prop :=
  ∃ cD CD : ℝ, 0 < cD ∧ 0 < CD ∧
    (∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → ∀ (U : Field ℤ (SU N))
      (C' : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ), IsCfieldZ K W0 r V U C' → ∀ p p' : FreeLinkZ K.b N,
        |C' p p'| ≤ CD * Real.exp (-(cD * pdist (cellZ K.b p.1.1.1) (cellZ K.b p'.1.1.1)))) ∧
    ∀ Lc Lf : ℕ+, (Lf : ℕ) = K.b * Lc → ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∀ U : Field (Torus Lf) (SU N), IsCriticalT K W0 r V U → ∀ p p' : FreeLinkT K.b Lf N,
        |CfieldT K W0 V U p p'| ≤
          CD * Real.exp (-(cD * pdist (cellT K.b Lc p.1.1.1) (cellT K.b Lc p'.1.1.1)))

end CritField

namespace CritCoeff

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- **The smooth dependence of `log 𝒞(V)` on bounded coarse fields on `ℤ⁴`** (11:180,
`|V_e| ≤ r'`, on `ℤ⁴` (`IsCfieldZ`) and on every torus of side `L_f = bL_c` (`CfieldT`). The bound of
coefficient of `log 𝒞(exp B)` is `C^∞` on the open ball `‖B‖_∞ < r'` of the bounded Lie fields (as
`CritField.SmoothZ`). -/
def SmoothLogZ (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) : Prop :=
  ∀ (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ),
    (∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') →
      IsCfieldZ K W0 r V (Ustar V) (Cst V) ∧ IsLogCfieldZ K W0 r V (Ustar V) (Lst V)) →
    ∀ p p' : FreeLinkZ K.b N, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun B : lp (fun _ : Link ℤ => Lie N) ∞ => Lst (expField fun f => B f) p p') (Metric.ball 0 r')

end CritCoeff

end YMFlow.M2
