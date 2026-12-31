module

public import YMFlow.Paper.Defs.S11Calc
public import YMFlow.Paper.Defs.HS

/-!
# The critical field and Laplace's expansion at a fixed coarse field (l.criticalfield, x.reproduction)

The paper, sections/11-coefficients.tex:158-189 and 260-266, B-twoloop.tex:41-57. On a torus `Λ` whose side
is a multiple of `b` and on `ℤ⁴`, for a coarse field `V` near the flat field:
* the region of integration of (e.laplace) and the critical point `U_*(V)` of `Φ(·,V)` in it, among the
  fine fields which are one on `𝒯` (l.criticalfield (i); `IsCriticalT`, and `S11`'s `IsCriticalZ` on `ℤ⁴`);
* the second derivative of `Φ(·,V)` in the free links, in the coordinates `exp(Ia)` and `exp(Ia)U`
  (l.criticalfield (i));
* `𝒞(V)`, its inverse at `U = U_*(V)` (on a torus by the inverse matrix; on `ℤ⁴` a predicate, the
  inverse with an exponentially decaying kernel being unique), and `log 𝒞(V)` by the holomorphic
  calculus of 11:236 (on a torus by the contour integral; on `ℤ⁴` a predicate, the resolvents being
  characterised as inverses);
* the integral of (e.laplace) as a function of the coarse field, and the coefficients `F_h` of Laplace's
  expansion (B:41-43, x.reproduction) as a predicate.
`log U_*(V)` is the field `e ↦ logSU (U_*(V)_e)` (M1 `logSU`); no new object is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## On a torus -/

/-- The region of integration of (e.laplace) on a torus (03:63; 11:180): the fine fields which are one on
`𝒯` (M1 `inTreeT`) and have `|U_e| ≤ c'` (Core `absSU`) on the other links. -/
def InLaplaceRegionT (K : Construction N ε) {L : ℕ+} (c' : ℝ) (U : Field (Torus L) (SU N)) : Prop :=
  (∀ e, inTreeT K.b e → U e = 1) ∧ ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c'

/-- **`U = U_*(V)` on a torus** (l.criticalfield (i), 11:180, 11:206): the fine side is `L_f = b L_c` (11:177,
"on every torus~$\Lambda$ whose side~$L$ is a multiple of~$b$": `Φ` and `𝒯`
are the paper's only then), `U` is in the region of integration (`InLaplaceRegionT`, radius `c'`), and it is
a critical point of `Φ(·,V)` (`torusPhi`) among the fine fields which are one on `𝒯`: for every free
link `e` and every `X`, `s ↦ Φ(exp(s(X at e))U, V)` is differentiable at `s = 0` with derivative `0`
(`HasDerivAt`, so that non-differentiability does not count). The lemma takes a small
radius (`0 < c' ≤ δ₀/4` at least, the near-flat region of 03:63, `LaplaceIntDomain`; here `c'` is the
integration radius, the paper's `c` of 11:177) and `|V_e| ≤ c_V` with a small constant `c_V > 0`; then there
is exactly one such `U`, and the second derivative of `Φ(·,V)` in the free links is at least a constant
`c_H > 0` (11:182, a statement). The paper's `c'` of 11:177, 11:182 is this coarse-field and Hessian
constant (`c_V`, `c_H`: positive constants of the lemma, distinct from the radius and read by no
predicate here; `IsPosHessZ` names the Hessian one `c₀`). -/
def IsCriticalT (K : Construction N ε) (W0 : LocalAction N c Cj) (c' : ℝ) {Lc Lf : ℕ+}
    (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N)) : Prop :=
  (Lf : ℕ) = K.b * Lc ∧ InLaplaceRegionT K c' U ∧ ∀ e, ¬ inTreeT K.b e → ∀ X : Lie N,
    HasDerivAt (fun s : ℝ => torusPhi K W0 (expMul (s • atLink e X) U) V) 0 0

/-- The coordinates of the free fine fields on a torus: a link outside `𝒯` and a basis index. -/
abbrev FreeLinkT (b : ℕ) (L : ℕ+) (N : ℕ) : Type := {p : Link (Torus L) × LieIdx N // ¬ inTreeT b p.1}

/-- The second derivative of `Φ(·,V)` in the free links in the coordinates `exp(Ia)U` at `a = 0`
(l.criticalfield (i), 11:182; M1 `dirDeriv`), as a matrix on the free coordinates. -/
def critHessT (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+} (V : Field (Torus Lc) (SU N))
    (U : Field (Torus Lf) (SU N)) : Matrix (FreeLinkT K.b Lf N) (FreeLinkT K.b Lf N) ℝ := fun p p' =>
  dirDeriv (fun A => torusPhi K W0 (expMul A U) V) 0 ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2]

/-- The second derivative of `Φ(·,V)` in the free links in the coordinates `exp(Ia)` at `a = A₀`
(l.criticalfield (i), 11:182), for a field `A₀` which vanishes on `𝒯`. -/
def hessExpT (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+} (V : Field (Torus Lc) (SU N))
    (A₀ : Field (Torus Lf) (Lie N)) : Matrix (FreeLinkT K.b Lf N) (FreeLinkT K.b Lf N) ℝ := fun p p' =>
  dirDeriv (fun A => torusPhi K W0 (expField A) V) A₀ ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2]

/-- **`𝒞(V)` on a torus** (l.criticalfield (i), 11:182, 11:214): the inverse of `critHessT` at `U = U_*(V)`.
The paper's object when `IsCriticalT K W0 c' V U` (the critical point in the region) and the second
derivative is positive definite (the lemma); statements assert both. -/
def CfieldT (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+} (V : Field (Torus Lc) (SU N))
    (U : Field (Torus Lf) (SU N)) : Matrix (FreeLinkT K.b Lf N) (FreeLinkT K.b Lf N) ℝ :=
  (critHessT K W0 V U)⁻¹

/-- The holomorphic calculus `f(M) = (2πi)⁻¹∮ f(λ)(λ - M)⁻¹ dλ` of a real square matrix (11:236), over the
circle through `lo/2` and `2hi` (`holoCentre`, `holoRadius`) with `lo = |M⁻¹|⁻¹`, `hi = |M|` (Frobenius norms,
`frobC`). For a symmetric positive definite `M` all eigenvalues lie in `[lo, hi]`, `lo > 0`, and this is
the paper's `f(M)` for `f` holomorphic in the right half plane (independent of the contour by Cauchy's
theorem, a statement). -/
def matHoloC {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℂ → ℂ) (M : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  let Mc : Matrix ι ι ℂ := M.map (↑)
  fun i j => (2 * Real.pi * Complex.I)⁻¹ *
    ∮ z in C(holoCentre (frobC Mc⁻¹)⁻¹ (frobC Mc), holoRadius (frobC Mc⁻¹)⁻¹ (frobC Mc)),
      f z * (z • (1 : Matrix ι ι ℂ) - Mc)⁻¹ i j

/-- **`log 𝒞(V)` on a torus** (l.criticalfield (ii), 11:236): `f(𝒞(V)⁻¹)` for `f(λ) = -log λ`, by the
holomorphic calculus of `critHessT` (real part; the logarithm of a positive definite symmetric matrix is
real). The paper's object under the conditions of `CfieldT`. -/
def logCfieldT (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+} (V : Field (Torus Lc) (SU N))
    (U : Field (Torus Lf) (SU N)) : Matrix (FreeLinkT K.b Lf N) (FreeLinkT K.b Lf N) ℝ :=
  -((matHoloC Complex.log (critHessT K W0 V U)).map Complex.re)

/-! ## On `ℤ⁴` -/

/-- The coordinates of the free fine fields on `ℤ⁴`: a link outside `𝒯` and a basis index. -/
abbrev FreeLinkZ (b N : ℕ) : Type := {p : Link ℤ × LieIdx N // ¬ inTree b p.1}

/-- The second derivative of `Φ(·,V)` on `ℤ⁴` in the free links in the coordinates `exp(Ia)U` at `a = 0`
(l.criticalfield (i)), through the differences of `PhiDiffZ` (the fields `exp(A)U` with `A` of finite
support differ from `U` at finitely many links). -/
def critHessZ (K : Construction N ε) (W0 : LocalAction N c Cj) (V U : Field ℤ (SU N)) :
    FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ := fun p p' =>
  dirDeriv (fun A => PhiDiffZ K W0 V U (expMul A U)) 0 ![p.1.1, p'.1.1] ![lieBasis N p.1.2, lieBasis N p'.1.2]

/-- The second derivative of `Φ(·,V)` on `ℤ⁴` in the free links in the coordinates `exp(Ia)` at `a = A₀`
(l.criticalfield (i)). -/
def hessExpZ (K : Construction N ε) (W0 : LocalAction N c Cj) (V : Field ℤ (SU N)) (A₀ : Field ℤ (Lie N)) :
    FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ := fun p p' =>
  dirDeriv (fun A => PhiDiffZ K W0 V (expField A₀) (expField A)) A₀ ![p.1.1, p'.1.1]
    ![lieBasis N p.1.2, lieBasis N p'.1.2]

/-- `C` is the inverse of `H` with an exponentially decaying kernel, as infinite matrices on the free
coordinates of `ℤ⁴` (11:182, "it has an inverse 𝒞(V) with an exponentially decaying kernel"):
`|C(p,p')| ≤ C₀e^{-c₀|x_p - x_{p'}|}` (Core `pdist` of the initial points), the products `HC` and `CH`
converge absolutely entry by entry, and both are the identity. Such an inverse is unique. -/
def IsInvExpZ {b : ℕ} (H C : FreeLinkZ b N → FreeLinkZ b N → ℂ) : Prop :=
  (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ p p', ‖C p p'‖ ≤ C₀ * Real.exp (-(c₀ * pdist p.1.1.1 p'.1.1.1))) ∧
  (∀ p p'', Summable fun p' => H p p' * C p' p'') ∧ (∀ p p'', Summable fun p' => C p p' * H p' p'') ∧
  (∀ p p'', ∑' p', H p p' * C p' p'' = if p = p'' then 1 else 0) ∧
  ∀ p p'', ∑' p', C p p' * H p' p'' = if p = p'' then 1 else 0

/-- The second derivative `H` on the free coordinates of `ℤ⁴` is at least `c₀ > 0` (l.criticalfield (i),
11:182, "is at least~$c'$": the paper's `c'` there is this Hessian constant, not the integration radius,
which is the `c'` of the Lean predicates and the paper's `c` of 11:177): `Σ_{p,p'} a_p H(p,p') a_{p'} ≥ c₀ Σ_p a_p²` for every finitely supported `a`. -/
def IsPosHessZ {b : ℕ} (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ a : FreeLinkZ b N →₀ ℝ,
    c₀ * a.sum (fun _ x => x ^ 2) ≤ a.sum fun p x => a.sum fun p' y => x * H p p' * y

/-- **`C = 𝒞(V)` on `ℤ⁴`** (l.criticalfield (i), 11:182, 11:234): `U = U_*(V)` (`IsCriticalZ`: the critical
point of `Φ(·,V)` in the region of integration of radius `c'`), the second derivative
`critHessZ` at `U` is positive (`IsPosHessZ`), and `C` is its inverse with an
exponentially decaying kernel. This determines `𝒞(V)` (the critical point and the inverse are unique). -/
def IsCfieldZ (K : Construction N ε) (W0 : LocalAction N c Cj) (c' : ℝ) (V U : Field ℤ (SU N))
    (C : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) : Prop :=
  IsCriticalZ K W0 c' V U ∧ IsPosHessZ (critHessZ K W0 V U) ∧
    IsInvExpZ (fun p p' => (critHessZ K W0 V U p p' : ℂ)) (fun p p' => (C p p' : ℂ))

/-- **`L = log 𝒞(V)` on `ℤ⁴`** (l.criticalfield (ii)-(iii), 11:236): `U = U_*(V)` (`IsCriticalZ`, radius `c'`)
with a positive second derivative (`IsPosHessZ`), and for some circle `C(c₁, r)` in the right half plane
(`0 < r < c₁`) such that `λ - 𝒞(V)⁻¹` has an inverse with an exponentially decaying kernel `Res λ` for every
`λ` on or outside the circle (so the spectrum of `𝒞(V)⁻¹ = critHessZ` lies inside), the integrands
`log λ · Res λ(p,p')` are integrable on the circle (Mathlib `CircleIntegrable`, so that the circle
integral is not Mathlib's default `0`) and
`L = -Re (2πi)⁻¹∮ log λ (λ - 𝒞(V)⁻¹)⁻¹ dλ`. The resolvents are unique and the integral does not depend on
the circle (Cauchy), so `L` is determined; this is the paper's `log 𝒞(V)`. -/
def IsLogCfieldZ (K : Construction N ε) (W0 : LocalAction N c Cj) (c' : ℝ) (V U : Field ℤ (SU N))
    (L : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) : Prop :=
  IsCriticalZ K W0 c' V U ∧ IsPosHessZ (critHessZ K W0 V U) ∧
  ∃ (c₁ r : ℝ) (Res : ℂ → FreeLinkZ K.b N → FreeLinkZ K.b N → ℂ), 0 < r ∧ r < c₁ ∧
    (∀ z : ℂ, r ≤ ‖z - c₁‖ →
      IsInvExpZ (fun p p' => (if p = p' then z else 0) - (critHessZ K W0 V U p p' : ℂ)) (Res z)) ∧
    (∀ p p', CircleIntegrable (fun z => Complex.log z * Res z p p') (c₁ : ℂ) r) ∧
    ∀ p p', L p p' =
      -((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((c₁ : ℂ), r), Complex.log z * Res z p p').re

/-! ## Laplace's expansion at a fixed coarse field -/

/-- The integral of (e.laplace) at a coarse field `V` (03:58-65; 11:262; B:41): over the fine fields which
are one on `𝒯` and have `|U_e| ≤ c'` on the other links, of `exp(-Σ_h β^{1-h}W_h(U) - βΣ_e ρ(V_eQ_e(U)⁻¹))`,
with respect to the Haar measure of the free links. `laplaceInt` is its value at
`V = exp(β^{-1/2}B)`. The paper's integral in the domain `LaplaceIntDomain K c' β` (`β > 0`, a near-flat
radius `0 < c' ≤ δ₀/4`), which `IsLaplaceCoeffs` uses. -/
def laplaceIntV (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (c' β : ℝ) (V : Field (Torus Lc) (SU N)) : ℝ :=
  ∫ U, (if ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c' then
      Real.exp (-(∑ h : Fin (q + 1), β ^ ((1 : ℝ) - h) * (W h).onTorus (treeOne K.b U)) -
        β * ∑ e, rho (V e * (K.qLocal (treeOne K.b U) e)⁻¹))
    else 0) ∂(haarField (K.fineSide Lc))

/-- **The coefficients `F_0, …, F_3` of Laplace's expansion** (B:41-43, x.reproduction; 11:262 for `F_0`,
`F_1`) for the actions `W_{∞,0}, W_{∞,1}, W_{∞,2}` on the coarse torus of side `L_c`: smooth functions
(Core `IsCk`, `IsSmoothT`) such that, for every small radius `c'` of the region of integration, there
are `c'' > 0`, `C` and `β₀ > 0` such that for `β ≥ β₀` and `V` near the flat field (`|V_e| ≤ c''`) the integral
`laplaceIntV` is **positive** (so its logarithm is not Mathlib's default)
and minus its logarithm is `Σ_{h≤3} β^{1-h}F_h(V) + O(β^{-3})` up to a number `κ(β)` which does not depend
on `V`. Asymptotic expansions are unique, so the `F_h` are determined near the flat field up to additive
constants, which do not enter their derivatives (e.reproduction); in particular `F_0 = Φ(U_*(V),V)` and
`F_1 = W_{∞,1}(U_*(V)) - ½ log det 𝒞(V)` up to constants (11:262) are consequences (Laplace's method),
not part of the predicate. Smoothness is asked on all fields; only the values near the flat field enter.
The constant in the error may depend on the torus (B:41). Domain: the integral is read
only for `β ≥ β₀ > 0` and radii `0 < c' ≤ c₀ ≤ δ₀/4` (`LaplaceIntDomain`), at coarse fields near the flat
field; Laplace's method applies there because the second derivative of the leading term `Φ(·,V)` in the
free links is at least a positive constant (l.criticalfield (i), 11:182, the bound for `critHessT`) and the
critical point is unique in the region (B:33), facts which are statements of the paper and not part of the
predicate; the torus side is a multiple of `b` (`Lf = b Lc` is built into `K.fineSide Lc`). -/
def IsLaplaceCoeffs (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (Lc : ℕ+)
    (F : Fin 4 → Field (Torus Lc) (SU N) → ℝ) : Prop :=
  (∀ h, IsSmoothT (F h)) ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 4 ∧ ∀ c' : ℝ, 0 < c' → c' ≤ c₀ →
    ∃ (c'' C β₀ : ℝ) (κ : ℝ → ℝ), 0 < c'' ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ V : Field (Torus Lc) (SU N),
      (∀ f, absSU (V f) ≤ c'') →
        0 < laplaceIntV K W Lc c' β V ∧
        |-Real.log (laplaceIntV K W Lc c' β V) - κ β - ∑ h : Fin 4, β ^ ((1 : ℝ) - h) * F h V| ≤
          C * β ^ (-3 : ℝ)

end YMFlow
