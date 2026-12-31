module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Common

/-!
# Statements 4.15, 4.16, 4.17, 4.18, 4.19 of the working note for M1

The Gaussian statements of Section 4 of the note: the covariance identity (4.15), the lift (4.16), the
scaling of forms (4.17), the Maxwell asymptotics (4.18) and the comparison of Gaussian expectations
(4.19). One namespace per statement, each with a `def Stmt : Prop`; nothing here is proved.

Conventions as in Statements/Kernels.lean. A Gaussian field is a random variable on a given
probability space (`IsCentredGaussianField`, `IsIndepGaussianFamily`, `IsMeanSquareSpan` of
Defs/Nodes); a covariance of Lie algebra valued fields is a function of `(e, a)`, `(e', a')`, with
`a` an index of the orthonormal basis `lieBasis N` (`t_a`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder MatrixOrder

namespace YMFlow

variable {N : ℕ}

/-! ## Statement 4.15 (s:covariance, note:912-924) -/

namespace Covariance

/-- `Z_{m,j}(ω) = Σ_{i<j} J_{m,i} Z_{m+i}(ω)`, with `Z i` standing for `Z_{m+i}`. -/
def Zsum (p : BlockParams) (m : ℕ) {j : ℕ} {Ω₀ : Type} (Z : Fin j → Ω₀ → Field ℤ (Lie N)) (ω : Ω₀) :
    Field ℤ (Lie N) :=
  fun e => ∑ i : Fin j, (Jmulti p m i).act (Z i ω) e

/-- `⟨f, X^a⟩ = Σ_e f_e ⟨t_a, X_e⟩`, the component `a` of a Lie algebra valued field tested on a real
field `f`. -/
def testCoord (f : Field ℤ ℝ) (a : LieIdx N) (X : Field ℤ (Lie N)) : ℝ :=
  ∑' e, f e * inner ℝ (lieBasis N a) (X e)

/-- A realization of `Z_m, …, Z_{m+j-1}`: a probability space carrying independent centred Gaussian
fields `Z i` with the covariances `Γ_{m+i}(e,e')δ_{ab}` (note, Definition 4.1, Realization (a)). -/
def Realization (p : BlockParams) (m j : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : Fin j → Ω₀ → Field ℤ (Lie N)) : Prop :=
  IsProbabilityMeasure P ∧ IsIndepGaussianFamily P Z (fun i => Gseq p (m + i))

/-- The conclusions of Statement 4.15 for `m`, `j`, the constant `C` and a realization `(P, Z)`. -/
def Body (p : BlockParams) (C : ℝ) (m j : ℕ) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : Fin j → Ω₀ → Field ℤ (Lie N)) : Prop :=
  let Zmj : Ω₀ → Field ℤ (Lie N) := Zsum p m Z
  let Jt : Kern := (Jmulti p m j).transpose
  -- the series `J_{m,i} Z_{m+i}` converge absolutely almost surely
  (∀ᵐ ω ∂P, ∀ (i : Fin j) (e : Link ℤ), Summable fun f => |Jmulti p m i e f| * ‖Z i ω f‖) ∧
  -- `Z_{m,j}` is the centred Gaussian field with the covariance `Σ_{i<j} J_{m,i}Γ_{m+i}J_{m,i}^*`
  IsCentredGaussianField P Zmj (scalarCov (covMulti p m j)) ∧
  -- the variance identity, for every test field and every component
  (∀ f : Field ℤ ℝ, IsTestField f → IsTestField (Jt.act f) ∧ ∀ a : LieIdx N,
    (∀ᵐ ω ∂P, Summable fun e => f e * inner ℝ (lieBasis N a) (Zmj ω e)) ∧
    MemLp (fun ω => testCoord f a (Zmj ω)) 2 P ∧
    ∫ ω, testCoord f a (Zmj ω) ∂P = 0 ∧
    fourierPair (Kseq p m).transInv f f =
      (∫ ω, testCoord f a (Zmj ω) ^ 2 ∂P) +
        fourierPair (Kseq p (m + j)).transInv (Jt.act f) (Jt.act f)) ∧
  -- the field `Z̃_{m,j}`
  ∃ (Zt : Ω₀ → Field ℤ (Lie N)) (Γt : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ),
    IsCentredGaussianField P Zt Γt ∧ IsMeanSquareSpan P Z Zt ∧
    (∀ᵐ ω ∂P, ∃ ψ : Pt ℤ → Lie N, Zmj ω = Zt ω + grad ψ) ∧
    (∀ (e : Link ℤ) (a : LieIdx N), Γt (e, a) (e, a) ≤ C) ∧
    ∀ (g : Link ℤ →₀ ℝ) (a : LieIdx N),
      ∑ e ∈ g.support, ∑ e' ∈ g.support, g e * g e' * Γt (e, a) (e', a) ≤
        fourierPair (Kseq p m).transInv g g

/-- **Statement 4.15** (s:covariance, l.covariance, note:912-924). There is `C`, depending only on the
construction, such that for all `m, j ≥ 0`: a realization of independent `Z_m, …, Z_{m+j-1}` exists;
and for every realization, the series `J_{m,i}Z_{m+i}` converge absolutely almost surely,
`Z_{m,j} = Σ_{i<j} J_{m,i}Z_{m+i}` is the centred Gaussian field with covariance
`Σ_{i<j} J_{m,i}Γ_{m+i}J_{m,i}^*` (`covMulti`), and for every test field `f` and component `a`:
`J_{m,j}^*f` is a test field, `⟨f, Z^a_{m,j}⟩` converges almost surely, is centred and square
integrable, and `⟨f,C_mf⟩ = Var[⟨f,Z^a_{m,j}⟩] + ⟨J_{m,j}^*f, C_{m+j}J_{m,j}^*f⟩`. There is a centred
Gaussian field `Z̃_{m,j}` on the same space with a covariance `Γ̃`, whose values are mean-square limits
of finite combinations of values of the `Z_{m+i}`, which differs from `Z_{m,j}` by a gradient almost
surely, whose values have variance at most `C`, and with `Var[⟨g, Z̃^a⟩] ≤ ⟨g,C_mg⟩` for every
finitely supported `g`.

Differences from the note, with reasons:
* The existence of a realization is added: the note constructs it in Definition 4.1(a) (note:649,
  "The fields `Z_m` are realized in this way … with independent families `g`"); in Lean nothing
  constructs it, and the consumers (8.5, 8.8) need one. Mathlib has `Measure.infinitePi`.
* The law of `Z_{m,j}` (`covMulti`) is added: 8.5 uses `Jexp`, which is defined with `covMulti`, and
  the variances of the values of `Z_{m',i}` (note:1844, (1)). It is the note's "the Gaussian field
  `Z_{m,j}`" made explicit.
* The almost sure absolute convergence (source of 4.15, note:923) and the facts that `⟨f,Z^a⟩`
  converges, is centred and in `L²` are stated, so that neither the field nor the variance is a
  default value; `Var` is written `E[X²]` with `E[X] = 0`. `J^*_{m,j}f` is a test field (from 4.14),
  which makes the last pairing meaningful.
* `Z̃` comes with its covariance `Γ̃`, so that "variance" is `Γ̃(e,a;e,a)`; the gradient is per
  sample, `Z_{m,j}(ω) - Z̃(ω) = ∇ψ_ω`.

Uses: Definition 4.1; 4.4 (for `K_m`, `K_{m+j}`), 4.9 ((i): `Inverse`, `Variational`, (e.square)),
4.10, 4.14; `Facts.Fourier.Stmt`, `Facts.Gauss.LimitStmt`, `Facts.Gauss.MomentStmt`; Mathlib
`Measure.infinitePi`, `iIndepFun`. Consumers: 8.5, 8.8. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m j : ℕ,
    (∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (Z : Fin j → Ω₀ → Field ℤ (Lie N)),
      Realization K.params m j P Z) ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Fin j → Ω₀ → Field ℤ (Lie N)),
      Realization K.params m j P Z → Body K.params C m j P Z

end Covariance

/-! ## Statement 4.16 (s:lift, note:926-943) -/

namespace Lift

/-- The right side of (e.longlift): `C_m(k) T̂_j(k)* K̂_{m+j}(ℓ_jk) B̂(ℓ_jk)`. -/
def longlift (p : BlockParams) (m j : ℕ) (B : Field ℤ ℝ) (k : Dir → ℝ) : Dir → ℂ :=
  (Kseq p m).transInv k *ᵥ ((That p.b p.r j (realK k))ᴴ *ᵥ
    ((Kseq p (m + j)).symbolK (((p.b : ℝ) ^ j) • k) *ᵥ fourierField B (((p.b : ℝ) ^ j) • k)))

/-- The conclusions of Statement 4.16 for `m`, `j` with the constants `c`, `C`. -/
def Body (p : BlockParams) (c C : ℝ) (m j : ℕ) : Prop :=
  (∀ B : Link ℤ →₀ ℝ, ∃ (A : Field ℤ ℝ) (ψ : Pt ℤ → ℝ),
    -- (i): `A = ΠJ_{m,j}B`, the square summable transverse part, and (e.longlift)
    Memℓ2 A ∧ (∀ φ : Pt ℤ →₀ ℝ, l2inner A (gradFin φ) = 0) ∧
    (Jmulti p m j).act ⇑B = A + grad ψ ∧
    (∀ i : Dir, IntegrableOn (fun k => longlift p m j B k i) kbox) ∧
    (∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ *
      (∫ k in kbox, ewave k e.1 * longlift p m j B k e.2).re) ∧
    -- (ii)
    (∀ e : Link ℤ, |A e| ≤ C * ((p.b : ℝ)⁻¹) ^ j * ∑ f ∈ B.support, |B f|) ∧
    ∀ (x : Pt ℤ) (i i' : Dir),
      |A (x + unit i', i) - A (x, i)| ≤ C * ((p.b : ℝ)⁻¹) ^ (2 * j) * ∑ f ∈ B.support, |B f|) ∧
  -- (iii)
  ∀ e f : Link ℤ, |Jmulti p m j e f| ≤
    C ^ j * Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / (p.b : ℝ) ^ j))

/-- **Statement 4.16** (s:lift, l.lift for finite `m`, note:926-943). There are `c > 0` and `C`,
depending only on the construction, such that for all `m, j ≥ 0` and every finitely supported coarse
field `B`: (i) the field `A = ΠJ_{m,j}B` (square summable, orthogonal to the gradients) differs from
`J_{m,j}B` by a gradient, and `Â(k) = C_m(k)T̂_j(k)*K̂_{m+j}(ℓ_jk)B̂(ℓ_jk)` (e.longlift); (ii)
`sup_e|A_e| ≤ Cb^{-j}Σ_e|B_e|` and `sup_{x,i,i'}|A_{(x+e_{i'},i)} - A_{(x,i)}| ≤ Cb^{-2j}Σ_e|B_e|`;
(iii) `|J_{m,j}(e,f)| ≤ C^j exp(-c|e - ℓ_jf|/ℓ_j)`.

Differences from the note, with reasons:
* `A = ΠJ_{m,j}B` is given by its properties: square summable, orthogonal to the gradients of the
  finitely supported functions, `J_{m,j}B - A` a gradient. (e.longlift) is stated as the Fourier
  inversion formula `A_e = (2π)⁻⁴ ∫ e^{ik·x} Â(k)_i dk` with the right side of (e.longlift), whose
  entries are stated integrable on `[-π,π]⁴`: `A` decays only like `|x|⁻⁴` and need not be summable,
  so `fourierField A` (a `tsum`) could be a default value. The inversion formula determines `A`.
* (iii) holds for all `m, j` as stated; the composed kernels `J_{m,j}` (`Jmulti`, `tsum`s) are
  absolutely convergent by (iii) at `j` and 4.14, so (iii) is not a statement about default values.

Uses: 4.4 (`C_mK̂_m = Π`, used for `j = 0`, note:942), 4.5 (`Proj`, `Alias`,
`PlaneWave`), 4.9 ((iv), (e.pij) = `PartIII`), 4.10, 4.14; `Facts.Fourier.Stmt`. Consumers: 4.17
((i), (ii)), 8.5 ((iii)). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m j : ℕ, Body K.params c C m j

end Lift

/-! ## Statement 4.17 (s:scaling, note:945-974) -/

namespace Scaling

/-- **Statement 4.17** (s:scaling, l.scaling(iii) for finite `m`, note:945-974). For `l ≥ 1` and
`ν > 0` there are `c, ν' > 0` and `C`, depending only on `N`, `l`, `ν` (and the construction), such
that for all `m, j ≥ 0` and every form `F` of degree `l` which vanishes on gradients with
`Σ exp(ν max_i|e_i|)|F(e_1,…,e_l)| ≤ 1`: `|J^*_{m,j}F(f_1,…,f_l)| ≤ Cb^{-jl}` and
`Σ exp(ν' max_i|f_i|)|J^*_{m,j}F(f_1,…,f_l)| ≤ Ce^{-cj}`; and the series of the coefficients of
`J^*_{m,j}F` converge absolutely for every `F` with a finite weighted sum. All of it is
`ScalingConst N K.params l ν c` (Defs/Cstar).

Differences from the note: the absolute convergence of the coefficient series (`Form.pullJ` is a
`tsum`) is added, so that the bounds are not about default values (pitfall 1); it follows from
4.16(iii). This clause is part of `ScalingConst`, so that `IsCstar` (Definition 8.6)
and the consumers 8.5, 8.8 receive it with the constant `c_*`.

Uses: 4.14, 4.16 ((i), (ii), (iii)); summation along paths (no item). Consumers: Definition 8.6
(`IsCstar`, with `l = 1`, `ν = 1`), 8.5, 8.8. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ ν : ℝ, 0 < ν → ∃ c : ℝ, 0 < c ∧ ScalingConst N K.params l ν c

end Scaling

/-! ## Statement 4.18 (s:maxwell, note:976-1038) -/

namespace Maxwell

/-- **Statement 4.18** (s:maxwell, l.maxwell, note:976-1038). There is `C`, depending only on the
construction, such that for every `m ≥ 0`, every integer `R ≥ 1` and every plaquette `p` in the plane
of `e_1` and `e_2`, with `p' = p + Re_4`: the covariance `E[(curl a)(p)(curl a)(p')]` of the real
component `a` of the Gaussian field with energy `½⟨A,K_mA⟩` (covariance kernel of `C_m`,
Definition 4.1(b)) equals the Fourier pairing `⟨curl*1_p, C_m curl*1_{p'}⟩`, and
`|E[(curl a)(p)(curl a)(p')] - 1/(π²R⁴)| ≤ C/R⁵`.

Differences from the note: the expectation is written as the deterministic sum `curlCov` (Defs/Common,
the same object as in `gammaM` of 8.9) of the covariance kernel `covKernel C_m` over the links of the
two plaquettes; it is the expectation for every
centred Gaussian field with this covariance (`IsCentredGaussianField`, coordinates of four links).
The identity with the Fourier pairing (Step 1 of the proof, note:991) is stated, so that consumers
which write the covariance either way (8.9 defines `γ_m(j)` by the expectation) may use it.

Uses: Definition 4.1; 4.4 (`C_m` integrable, for the kernel), 4.10 (`C_m = ΠĜ_mΠ`), 4.11 (parts (a),
(b), (e)); Fact 2.4(a),(b) (Mathlib `integral_prod`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`),
`Facts.Holo.CauchyStmt` (2.2(a)), `Facts.Gauss.ModelIntegralStmt` (the one-dimensional integrals,
note:1002), Mathlib `integral_cexp_quadratic`. Consumer: 9.7 (`C₂`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m R : ℕ), 1 ≤ R → ∀ x : Pt ℤ,
    let p : Plaq ℤ := (x, plane12)
    let p' : Plaq ℤ := (x + (R : ℤ) • unit (3 : Dir), plane12)
    let Cm := (Kseq K.params m).transInv
    curlCov (covKernel Cm) p p' = fourierPair Cm (curlTest p) (curlTest p') ∧
    |curlCov (covKernel Cm) p p' - 1 / (Real.pi ^ 2 * (R : ℝ) ^ 4)| ≤ C / (R : ℝ) ^ 5

/-- The form in which 9.7 (Step 1) uses 4.18, with `γ_m(R)` of 8.9 (`gammaM`): Statement 4.18 at
`x = 0` gives `|γ_m(R) - 1/(π²R⁴)| ≤ C/R⁵` (proved; `plaqJ 0 = (0, plane12)`,
`plaqJ R = (0 + R e_4, plane12)`). -/
theorem gammaM_bound {N : ℕ} {ε : ℝ} {K : Construction N ε} (h : Stmt N ε K) :
    ∃ C : ℝ, 0 < C ∧ ∀ m R : ℕ, 1 ≤ R →
      |gammaM K.params m R - 1 / (Real.pi ^ 2 * (R : ℝ) ^ 4)| ≤ C / (R : ℝ) ^ 5 := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun m R hR => ?_⟩
  have := (hb m R hR 0).2
  simpa [gammaM, plaqJ] using this

end Maxwell

/-! ## Statement 4.19 (s:gausscompare, note:1040-1056) -/

namespace GaussCompare

/-- `E[P(X)]` is the expectation of the absolutely convergent series `P(X)` for every realization of
the Gaussian field: on every probability space, for every field `X` with `X - μ` a centred Gaussian
field with covariance `Γ`, the series `P(X)` converges absolutely almost surely, `P(X)` is integrable,
and its integral is `gaussPolyExpGen P μ Γ` (the note's "so the expectations `E[P(X)]`, `E[P(X')]` are
the integrals of the absolutely convergent series"). -/
def Realized {d : ℕ} (P : Poly N d) (μ : Field ℤ (Lie N))
    (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (X : Ω → Field ℤ (Lie N)),
    IsCentredGaussianField Q (fun ω => X ω - μ) Γ →
      (∀ᵐ ω ∂Q, P.AbsConv (X ω)) ∧ Integrable (fun ω => P.eval (X ω)) Q ∧
        (∫ ω, P.eval (X ω) ∂Q) = gaussPolyExpGen P μ Γ

/-- **Statement 4.19** (s:gausscompare, note:1040-1056). There is `C = C(N)` such that for
`d ∈ {1,2,3,4}`, `r_μ, C_0 ≥ 1`, `δ ≥ 0`, `κ' ≥ 0`, `ν ≥ 2κ'`, means `μ, μ'` and covariances
`Γ, Γ'` (positive semidefinite on every finite family of coordinates) with `|μ_e|, |μ'_e| ≤ r_μ`,
`|Γ|, |Γ'| ≤ C_0`, `|μ_e - μ'_e| ≤ δe^{κ'|e|}`, `|Γ(e,a;e',a') - Γ'(e,a;e',a')| ≤ δe^{κ'(|e|+|e'|)}`,
and every polynomial `P` of degree at most `d` with `‖P‖°_ν < ∞`: the sums of the coefficients of `P`
times the absolute moments converge for both fields (`GaussPolyAbsConv`), `|E[P(X)]| ≤
C(r_μ+C_0)^d‖P‖°_0`, `|E[P(X)] - E[P(X')]| ≤ C(r_μ+C_0)^{d-1}δ‖P‖°_ν`, and for both fields `E[P(X)]`
is the integral of the absolutely convergent series `P(X)` for every realization (`Realized`).

Differences from the note: the Gaussian fields enter only through their means and covariances
(`gaussPolyExpGen`, Definition 4.1(c)); "Gaussian field with covariance `Γ`" is the hypothesis that
`Γ` is positive semidefinite on every finite family of coordinates, without which Mathlib's law would
be a Dirac mass. `C` is chosen before `d, r_μ, C_0, δ, κ', ν`, as the note's `C(N)` says. `|e|` is
`pdist e.1 0`; `|μ_e|` is the norm of the Lie algebra.

Uses: Definitions 4.1, 4.2; `Facts.Gauss.MomentStmt` (Fact 2.3(a)); Mathlib
`integral_id_multivariateGaussian`, `covariance_eval_multivariateGaussian`, Hölder's inequality,
Fubini (Fact 2.4(a), for `Realized`).
Consumer: 8.7 (with `d = 4`, `κ' = 0`). -/
def Stmt (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → d ≤ 4 →
    ∀ rμ C0 δ κ' ν : ℝ, 1 ≤ rμ → 1 ≤ C0 → 0 ≤ δ → 0 ≤ κ' → 2 * κ' ≤ ν →
    ∀ (μ μ' : Field ℤ (Lie N)) (Γ Γ' : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ),
      (∀ (l : ℕ) (es : Fin l → Link ℤ), (covMatGen Γ es).PosSemidef ∧ (covMatGen Γ' es).PosSemidef) →
      (∀ e, ‖μ e‖ ≤ rμ ∧ ‖μ' e‖ ≤ rμ) →
      (∀ q q', |Γ q q'| ≤ C0 ∧ |Γ' q q'| ≤ C0) →
      (∀ e, ‖μ e - μ' e‖ ≤ δ * Real.exp (κ' * (pdist e.1 0 : ℝ))) →
      (∀ q q', |Γ q q' - Γ' q q'| ≤ δ * Real.exp (κ' * ((pdist q.1.1 0 : ℝ) + (pdist q'.1.1 0 : ℝ)))) →
      ∀ P : Poly N d, P.wnorm ν ≠ ⊤ →
        GaussPolyAbsConv P μ Γ ∧ GaussPolyAbsConv P μ' Γ' ∧
        |gaussPolyExpGen P μ Γ| ≤ C * (rμ + C0) ^ d * (P.wnorm 0).toReal ∧
        |gaussPolyExpGen P μ Γ - gaussPolyExpGen P μ' Γ'| ≤
          C * (rμ + C0) ^ (d - 1) * δ * (P.wnorm ν).toReal ∧
        Realized P μ Γ ∧ Realized P μ' Γ'

end GaussCompare

end YMFlow
