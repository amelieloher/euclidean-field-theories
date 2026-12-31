module

public import Phi44.Defs.S7b.JointCumulant
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Background: cumulants (paper, Sections 7.3–7.7)

Joint cumulants are `Phi44.jointCumulant` (`Phi44.Defs.S7b.JointCumulant`: the sum over the partitions of the index set,
lines 1236 and 1345). The paper uses the following general facts without proof.

The partition sum is a total formula: for an empty family it is `1` (one partition, with no parts), and a moment that is not
integrable is `0`. Every statement below that reads `jointCumulant` at an argument asserts there, or has as a
hypothesis, a nonempty index set and `HasJointMoments` (the integrability of the products of the factors), as
`Phi44.Defs.S7b.JointCumulant` prescribes.

* `LogLaplace.cumulant.Stmt`: the derivatives of the logarithm of a Laplace transform are the joint cumulants under the tilted
  law (line 919: `v'' = 64 - 64² cum_2(s)`, `v^{(k)} = -64^k cum_k(s)`; line 1421: `∂^kH'(z') = δ_{k2}I - cum(Ω^k | z')`;
  line 1534: the image `H'` is smooth).
* `JointCumulant.hasDerivWithinAt_family.Stmt`: "derivatives in the parameters of a cumulant add a factor", for factors that do
  not depend on the parameter (lines 1421–1425; also lines 928, 1453, 1460–1462, and in Sections 8, 11, 12).
* `TiltedMean.hasDerivWithinAt_family.Stmt`: the derivative of a mean in a parameter on which both the law and the observable
  depend (line 1604).
* `JointCumulant.multilinear.Stmt`, `JointCumulant.reindex.Stmt`: multilinearity and symmetry (line 1368: "By multilinearity
  the contracted cumulant …").
* `PartitionCumulant.eq_zero_of_split.Stmt`: the partition sum of moments that factorise over two groups vanishes ("the joint
  cumulant of two independent families", line 1349; a constant factor, line 1359). It is stated for the partition sum
  `partitionCumulant m` of an arbitrary function `m` of the sets of indices, which is how the proof of Proposition 7.11 uses it.
* `LeonovShiryaev.Stmt`: the formula of Leonov and Shiryaev [LS, (IV.d)] (lines 928, 1453, 1465, 3519).
* `GaussianCumulants.Stmt`: the joint cumulants of the coordinates of a Gaussian vector (with the Leonov–Shiryaev formula:
  "a sum over the pairings … which connect the factors", lines 928, 1453, 1480).
* `SubGaussian.ofTiltedVariance.Stmt`: a bound on the variance under every exponential tilt gives a sub-Gaussian moment
  generating function (line 1273: "So the second derivative in `s` of `log E_V[e^{sφ(x)} | φ']` is at most `C`, and we
  integrate twice").
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ContDiff

namespace Phi44

/-- Background (derivatives of a log-Laplace transform are joint cumulants; paper lines 919, 1421, 1534).

Let `μ` be a nonzero finite measure and `Y_j`, `j ∈ J`, finitely many random variables with all exponential moments. Then
`K(θ) = log ∫ exp(∑_j θ_j Y_j) dμ` is smooth on `ℝ^J`, and for `k ≥ 1` its `k`-th derivative at `θ` in the directions
`e_{j_1}, …, e_{j_k}` is the joint cumulant of `Y_{j_1}, …, Y_{j_k}` under the tilted law `∝ e^{θ·Y} μ`. At every `θ ∈ ℝ^J`
the integrand `e^{θ·Y}` is integrable and its integral is positive (asserted first, D8: the logarithm read on the whole
parameter space, where its smoothness is claimed, is the paper's `K`, also for `J` empty), and the moments exist
(`HasJointMoments`: the products `∏_{i ∈ Q} Y_{j_i}` are integrable under the tilted law), so the cumulant is the paper's
object.
Uses: `J` a single point and `μ = e^{-U(s)}ds` for the spin of line 919; `μ` the law `∝ e^{-W}` and `Y = Tφ` for the step
(line 1421, with `W = H + ½|Tφ|²`, as `½|Tφ - φ'|² = ½|Tφ|² - ⟨Tφ, φ'⟩ + ½|φ'|²`). No difference of form (the integrability
of the moments is added to the conclusion). -/
def LogLaplace.cumulant.Stmt : Prop :=
  ∀ (Ω J : Type) [MeasurableSpace Ω] [Fintype J] [DecidableEq J] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : J → Ω → ℝ), μ ≠ 0 → (∀ j, Measurable (Y j)) →
    (∀ a : ℝ, Integrable (fun x => Real.exp (a * ∑ j, |Y j x|)) μ) →
    (∀ θ : J → ℝ,
      Integrable (fun x => Real.exp (∑ j, θ j * Y j x)) μ ∧
        0 < ∫ x, Real.exp (∑ j, θ j * Y j x) ∂μ) ∧
    ContDiff ℝ ∞ (fun θ : J → ℝ => Real.log (∫ x, Real.exp (∑ j, θ j * Y j x) ∂μ)) ∧
    ∀ (k : ℕ) (θ : J → ℝ) (js : Fin k → J), 1 ≤ k →
      HasJointMoments (μ.tilted fun x => ∑ j, θ j * Y j x) (fun i => Y (js i)) ∧
      iteratedFDeriv ℝ k (fun θ : J → ℝ => Real.log (∫ x, Real.exp (∑ j, θ j * Y j x) ∂μ)) θ
          (fun i => Pi.single (js i) 1) =
        jointCumulant (μ.tilted fun x => ∑ j, θ j * Y j x) (fun i => Y (js i))

/-- Background (the derivative of a joint cumulant in a parameter of the law adds a factor; paper lines 1421–1425: "derivatives
in the parameters of a cumulant add a factor: for every family `F` of factors that do not depend on them, … `∂_u cum_{s,u}(F|z')
= -cum_{s,u}(H^e, F|z')`, and `∂_s` adds the factor `-H^o` in the same way"; also line 928 (derivatives in `√g` of the cumulants
of one spin, at `g = 0` from the right), line 1453 ("`∂_τ` of a cumulant of their laws adds the factor `-N_{s,u}`"),
lines 1460–1462 ("`∂_{z'}` of a cumulant adds a factor `Ω`"), and Sections 8, 11, 12).

For a family of laws `μ_t ∝ e^{-Φ_t} μ`, `t` in a convex set `U` of parameters, with `t ↦ Φ_t(x)` differentiable (within `U`)
with derivative `Φ'_t(x)`, and `l ≥ 1` random variables `F_1, …, F_l` that do not depend on `t`:
`d/dt cum_t(F_1, …, F_l) = -cum_t(Φ'_t, F_1, …, F_l)` (within `U`), provided that near `t` the functions
`e^{-Φ_s}(1 + |Φ'_s|) ∏_{i ∈ Q} |F_i|` have an integrable majorant for every set `Q` of indices. For every `s ∈ U` near `t`
the normaliser `∫ e^{-Φ_s} dμ` is finite and positive and the moments of `F` under the law at `s` exist (asserted first: the
derivative within `U` reads the cumulant along `s → t` in `U`), and the moments of `(Φ'_t, F)` at `t` exist and the
normaliser at `t` is finite and positive (asserted, also for an isolated point `t` of `U`); so every cumulant read is the
paper's object.
Differences of form: the paper does not state integrability; the majorant is what differentiation under the integral needs.
The base measure `μ` is σ-finite, so that Lebesgue measure is allowed (the laws `gibbsLaw W = volume.tilted (-W)` of the paper
are `μ.tilted (-Φ)` with `μ = volume`, `Φ = W`). The paper's linear tilts are `Φ_t = Φ_0 + tV`; a tilt by `+tW` (the field `z'`
at line 1462) is `Φ_t = Φ_0 - tW`. The derivative is taken within `U` so that closed parameter intervals (`s, u, τ ∈ [0, 1]`,
`√g ∈ [0, 1]`) are allowed. The paper's families are nonempty; `1 ≤ l` excludes the empty family, for which the partition sum
is the constant `1` and the formula would be false. Factors that depend on the parameter (line 1604) are the subject of
`TiltedMean.hasDerivWithinAt_family.Stmt`. -/
def JointCumulant.hasDerivWithinAt_family.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (l : ℕ) (Φ Φ' : ℝ → Ω → ℝ) (F : Fin l → Ω → ℝ)
    (U : Set ℝ) (t : ℝ), 1 ≤ l → μ ≠ 0 → Convex ℝ U → t ∈ U → (∀ s, Measurable (Φ s)) → (∀ s, Measurable (Φ' s)) →
    (∀ i, Measurable (F i)) → (∀ x, ∀ s ∈ U, HasDerivWithinAt (fun s' => Φ s' x) (Φ' s x) U s) →
    (∃ ε > 0, ∀ Q : Finset (Fin l), ∃ G : Ω → ℝ, Integrable G μ ∧
      ∀ s ∈ U, |s - t| < ε → ∀ x, Real.exp (-Φ s x) * (1 + |Φ' s x|) * ∏ i ∈ Q, |F i x| ≤ G x) →
    (∀ᶠ s in nhdsWithin t U,
      (Integrable (fun x => Real.exp (-Φ s x)) μ ∧ 0 < ∫ x, Real.exp (-Φ s x) ∂μ) ∧
        HasJointMoments (μ.tilted fun x => -Φ s x) F) ∧
    (Integrable (fun x => Real.exp (-Φ t x)) μ ∧ 0 < ∫ x, Real.exp (-Φ t x) ∂μ) ∧
    HasJointMoments (μ.tilted fun x => -Φ t x) (Fin.cons (Φ' t) F : Fin (l + 1) → Ω → ℝ) ∧
    HasDerivWithinAt (fun s => jointCumulant (μ.tilted fun x => -Φ s x) F)
      (-jointCumulant (μ.tilted fun x => -Φ t x) (Fin.cons (Φ' t) F : Fin (l + 1) → Ω → ℝ)) U t

/-- Background (the derivative of a mean when the law and the observable both depend on the parameter; paper line 1604:
"The derivative of `Q̃` is `∂_αQ̃ = -cov_{s,u}(V̇, 𝒥*Q𝒥 | z') + E_{s,u}[(∂_α𝒥)*Q𝒥 + 𝒥*Q ∂_α𝒥 | z']`").

For a family of laws `μ_t ∝ e^{-Φ_t} μ`, `t` in a convex set `U`, and observables `F_t` with `t ↦ Φ_t(x)` and `t ↦ F_t(x)`
differentiable (within `U`) with derivatives `Φ'_t(x)`, `F'_t(x)`:
`d/dt E_t[F_t] = E_t[F'_t] - cov_t(Φ'_t, F_t)` (within `U`), with `cov_t(Φ'_t, F_t) = cum_t(Φ'_t, F_t)`, provided that near `t`
the functions `e^{-Φ_s}((1 + |Φ'_s|)(1 + |F_s|) + |F'_s|)` have an integrable majorant. For every `s ∈ U` near `t` the
normaliser `∫ e^{-Φ_s} dμ` is finite and positive and `F_s` is integrable under the law at `s` (asserted first: the
derivative within `U` reads the mean along `s → t` in `U`); the moments of `(Φ'_t, F_t)` and the mean of `F'_t` at `t` exist,
and the normaliser at `t` is finite and positive (asserted).
Differences of form: as for `JointCumulant.hasDerivWithinAt_family.Stmt` (integrable majorant, σ-finite base measure,
derivative within `U`). At line 1604 the parameter is `α ∈ {u, s}` (one at a time, along `(0,0) → (0,1) → (1,1)`),
`μ = volume`, `Φ_α = H_{s,u} + ½|Tz - z'|²`, and `F_α` an entry of `𝒥_{s,u}*Q𝒥_{s,u}`. -/
def TiltedMean.hasDerivWithinAt_family.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (Φ Φ' F F' : ℝ → Ω → ℝ) (U : Set ℝ) (t : ℝ),
    μ ≠ 0 → Convex ℝ U → t ∈ U →
    (∀ s, Measurable (Φ s)) → (∀ s, Measurable (Φ' s)) → (∀ s, Measurable (F s)) → (∀ s, Measurable (F' s)) →
    (∀ x, ∀ s ∈ U, HasDerivWithinAt (fun s' => Φ s' x) (Φ' s x) U s) →
    (∀ x, ∀ s ∈ U, HasDerivWithinAt (fun s' => F s' x) (F' s x) U s) →
    (∃ ε > 0, ∃ G : Ω → ℝ, Integrable G μ ∧ ∀ s ∈ U, |s - t| < ε → ∀ x,
      Real.exp (-Φ s x) * ((1 + |Φ' s x|) * (1 + |F s x|) + |F' s x|) ≤ G x) →
    (∀ᶠ s in nhdsWithin t U,
      (Integrable (fun x => Real.exp (-Φ s x)) μ ∧ 0 < ∫ x, Real.exp (-Φ s x) ∂μ) ∧
        Integrable (F s) (μ.tilted fun x => -Φ s x)) ∧
    (Integrable (fun x => Real.exp (-Φ t x)) μ ∧ 0 < ∫ x, Real.exp (-Φ t x) ∂μ) ∧
    Integrable (F' t) (μ.tilted fun x => -Φ t x) ∧
    HasJointMoments (μ.tilted fun x => -Φ t x) (![Φ' t, F t] : Fin 2 → Ω → ℝ) ∧
    HasDerivWithinAt (fun s => ∫ x, F s x ∂(μ.tilted fun x => -Φ s x))
      ((∫ x, F' t x ∂(μ.tilted fun x => -Φ t x)) -
        jointCumulant (μ.tilted fun x => -Φ t x) (![Φ' t, F t] : Fin 2 → Ω → ℝ)) U t

/-- Background (multilinearity of joint cumulants; paper line 1368, and every expansion of a cumulant in Sections 7, 8 and 11).

For random variables with all moments under a probability measure, the joint cumulant is linear in each argument:
replacing the `i`-th variable by `aG + G'` gives `a cum(…, G, …) + cum(…, G', …)`. No difference of form. The family is
nonempty (there is an index `i`), and the moment hypotheses give the integrability of every product of the factors (Hölder),
so every cumulant read here is the paper's object. -/
def JointCumulant.multilinear.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (l : ℕ) (F : Fin l → Ω → ℝ) (i : Fin l)
    (G G' : Ω → ℝ) (a : ℝ),
    (∀ j, ∀ p : ℝ≥0, MemLp (F j) p μ) → (∀ p : ℝ≥0, MemLp G p μ) → (∀ p : ℝ≥0, MemLp G' p μ) →
    jointCumulant μ (Function.update F i fun x => a * G x + G' x) =
      a * jointCumulant μ (Function.update F i G) + jointCumulant μ (Function.update F i G')

/-- Background (joint cumulants do not depend on the order or the names of the variables).

For an equivalence `e : κ ≃ ι` of finite index sets, `cum((F_{e(k)})_k) = cum((F_i)_i)`, for a nonempty family with moments
under a probability measure.
Difference of form: the identity holds for the partition sum without any hypothesis (the sum over partitions is carried by `e`
to itself); the probability measure, the nonempty index set and the integrability of the products are hypotheses only so
that both sides are the paper's cumulants (D8: under an unnormalised measure the partition sum is not a cumulant, e.g. two
copies of the constant `1` under `2δ` give `-2`). Every use has them (the paper's cumulants are under conditional laws). -/
def JointCumulant.reindex.Stmt : Prop :=
  ∀ (Ω ι κ : Type) [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ι → Ω → ℝ) (e : κ ≃ ι),
    Nonempty ι → HasJointMoments μ F →
    jointCumulant μ (fun k => F (e k)) = jointCumulant μ F

/-- The partition sum `∑_π c_π ∏_{Q ∈ π} m(Q)`, `c_π = (-1)^{|π|-1} (|π|-1)!`, of a function `m` of the sets of indices (paper
line 1347 with `m(Q) = E[f_Q]`; line 1349 replaces `m(Q)` by `E[f_{Q∩S}]E[f_{Q∖S}]`). `jointCumulant μ F` is the partition sum
of the moments `m(Q) = ∫ ∏_{i ∈ Q} F_i dμ` (`jointCumulant_eq_partitionCumulant`). -/
noncomputable def partitionCumulant {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Finset ι → ℝ) : ℝ :=
  ∑ π : Finpartition (univ : Finset ι), (-1 : ℝ) ^ (#π.parts - 1) * (#π.parts - 1).factorial * ∏ Q ∈ π.parts, m Q

/-- Background (the joint cumulant of two independent families vanishes; paper line 1349: "Replacing every `E[f_Q]` by
`E[f_{Q∩S}]E[f_{Q∖S}]` gives the joint cumulant of two independent families, which vanishes"; also line 1359: a constant
`F_j(0)` drops out of a cumulant of order at least two).

If `S` is a nonempty proper set of indices, `m(∅) = 1` and `m(Q) = m(Q ∩ S) m(Q ∖ S)` for every set `Q` of indices, then the
partition sum of `m` vanishes.
Difference of form: the statement is about the partition sum of an arbitrary function `m` (a formal identity of the Möbius
function of the partition lattice), which is how line 1349 uses it: the replaced sum `∑_π c_π ∏_Q E[f_{Q∩S}]E[f_{Q∖S}]` is the
partition sum of `m(Q) = E[f_{Q∩S}]E[f_{Q∖S}]`, which satisfies both hypotheses (`E[f_∅] = 1`). For a constant factor `F_j = a`
under a probability measure (line 1359), `m(Q) = ∫ ∏_{i ∈ Q} F_i` and `S = {j}` satisfy them (`∫ a g = a ∫ g`), and the
partition sum is `jointCumulant` (`jointCumulant_eq_partitionCumulant`). No cumulant is read, so no integrability is needed. -/
def PartitionCumulant.eq_zero_of_split.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : Finset ι → ℝ) (S : Finset ι), S.Nonempty → S ≠ univ → m ∅ = 1 →
    (∀ Q : Finset ι, m Q = m (Q ∩ S) * m (Q \ S)) → partitionCumulant m = 0

/-- A partition `π` of the variables `1, …, n` *connects* the groups given by `β : Fin n → Fin l` (the group of each variable) if
no nonempty proper set `G` of groups is closed under `π`, i.e. such that every part of `π` lies entirely inside the groups of `G`
or entirely outside them (paper lines 928, 1453, 3519: "the partitions … which connect the groups"). Equivalently, the graph on
the groups in which two groups are joined if a part meets both is connected. -/
def ConnectsGroups {n l : ℕ} (β : Fin n → Fin l) (π : Finpartition (univ : Finset (Fin n))) : Prop :=
  ∀ G : Finset (Fin l), (∀ P ∈ π.parts, (∀ i ∈ P, β i ∈ G) ∨ (∀ i ∈ P, β i ∉ G)) → G = ∅ ∨ G = univ

open Classical in
/-- Background (the formula of Leonov and Shiryaev [LS, (IV.d)]; paper line 928 ("Such a cumulant is a sum over the pairings of
their variables which connect the `k + i + l` factors"), lines 1453–1455 (the degree rule), 3449).

For random variables `X_1, …, X_n` with all moments, grouped into `l` groups by `β`, the joint cumulant of the `l` products
`∏_{β(i) = j} X_i` is the sum, over the partitions `π` of the variables that connect the groups, of `∏_{P ∈ π} cum((X_i)_{i ∈ P})`.
No difference of form (the general formula; the paper's uses are Gaussian, where only blocks of two survive by
`GaussianCumulants.Stmt`). There is at least one group (`1 ≤ l`, D8: the empty family is not a cumulant of the paper); the
parts of a partition are nonempty, and the moment hypotheses give the integrability of every product (Hölder), so every
cumulant read here is the paper's object. -/
def LeonovShiryaev.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n l : ℕ) (X : Fin n → Ω → ℝ)
    (β : Fin n → Fin l), 1 ≤ l → (∀ i, ∀ p : ℝ≥0, MemLp (X i) p μ) →
    jointCumulant μ (fun j : Fin l => fun x => ∏ i ∈ univ.filter (fun i => β i = j), X i x) =
      ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin n)))).filter (fun π => ConnectsGroups β π),
        ∏ P ∈ π.parts, jointCumulant μ (fun i : P => X i)

/-- Background (joint cumulants of a Gaussian vector; paper lines 928, 1453, 1480).

For the Gaussian law on `X → ℝ` with mean `m` and positive semidefinite covariance `S` (Mathlib's `multivariateGaussian`,
transported by `WithLp.ofLp`), the joint cumulant of the coordinates `φ(a_1), …, φ(a_k)` is `m(a_1)` if `k = 1`,
`S(a_1, a_2)` if `k = 2`, and `0` if `k ≥ 3`; all the moments exist (asserted first: every product of coordinates is
integrable, so the cumulants are the paper's objects). No difference of form. -/
def GaussianCumulants.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (m : X → ℝ) (S : Matrix X X ℝ), S.PosSemidef →
    (∀ (k : ℕ) (a : Fin k → X),
      HasJointMoments ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp) (fun i (φ : X → ℝ) => φ (a i))) ∧
    (∀ a : Fin 1 → X, jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
        (fun i φ => φ (a i)) = m (a 0)) ∧
    (∀ a : Fin 2 → X, jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
        (fun i φ => φ (a i)) = S (a 0) (a 1)) ∧
    ∀ (k : ℕ) (a : Fin k → X), 3 ≤ k →
      jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp) (fun i φ => φ (a i)) = 0

/-- Background (a sub-Gaussian bound from the variances of the tilted laws; paper line 1273).

If `F` has all exponential moments and mean zero under a probability measure `μ`, and its variance under every tilted law
`∝ e^{sF} μ` is at most `C`, then `E[e^{sF}] ≤ e^{Cs²/2}` for every real `s`.
Difference of form: the paper's conclusion is `E[e^{sF}] ≤ e^{Cs²}` (Proposition 7.9 (ii)); this is stronger. The paper's
hypothesis concerns the law tilted by `e^{sφ(x)}`, which is the law tilted by `e^{sF}` for `F = φ(x) - E[φ(x)]`. -/
def SubGaussian.ofTiltedVariance.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) (C : ℝ),
    Measurable F → (∀ s : ℝ, Integrable (fun x => Real.exp (s * F x)) μ) → ∫ x, F x ∂μ = 0 →
    (∀ s : ℝ, variance F (μ.tilted fun x => s * F x) ≤ C) →
    ∀ s : ℝ, ∫ x, Real.exp (s * F x) ∂μ ≤ Real.exp (C * s ^ 2 / 2)

/-- Check of `partitionCumulant`: the joint cumulant is the partition sum of the moments. The identity is definitional; it is
stated only where `jointCumulant` is the paper's cumulant (D8: a probability measure, a nonempty family, `HasJointMoments`),
which is how the proof of Proposition 7.11 (lines 1343–1349) uses it. -/
theorem jointCumulant_eq_partitionCumulant {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ι → Ω → ℝ) (_ : Nonempty ι) (_ : HasJointMoments μ F) :
    jointCumulant μ F = partitionCumulant (fun Q => ∫ x, ∏ i ∈ Q, F i x ∂μ) := rfl

/-- Check of `ConnectsGroups`: with a single group every partition connects it. -/
theorem connectsGroups_of_one {n : ℕ} (β : Fin n → Fin 1) (π : Finpartition (univ : Finset (Fin n))) :
    ConnectsGroups β π := by
  intro G _
  rcases G.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  · right
    ext j
    simp only [mem_univ, iff_true]
    rwa [Subsingleton.elim j a]

/-- Check of `ConnectsGroups`: the partition into single variables does not connect two groups of one variable each. -/
theorem not_connectsGroups_bot :
    ¬ ConnectsGroups (id : Fin 2 → Fin 2) (⊥ : Finpartition (univ : Finset (Fin 2))) := by
  intro h
  have h' : (⊥ : Finpartition (univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  rcases h {0} (by
    intro P hP
    rw [h'] at hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> simp) with h0 | h0
  · simp at h0
  · have : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by rw [h0]; exact mem_univ _
    simp at this

end Phi44
