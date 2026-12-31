module

public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Joint
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# One step of a flow: the setting, the event, the averages and local polynomials

the working note for M1, Definition 6.2 (the setting of one step), Definition 6.6 (event, gauges, fields and
conditional averages) and Definition 6.12 (local polynomials), for a flow `F`, a level `m` with
`U_{m+1}` defined, `α = β_m` and `s = α^{-1/2}`.

* `Flow.Qf`, `Flow.Phi`, `Flow.Ys`, `Flow.Y0`: `Q_f(U) = q_i(sh_{by} per U)`, `Φ`, `Y^s`, `Y_0` (6.2),
  all with the successor guard `F.Def (m + 1)`; `Flow.YsDomain`, the domain of `Y^s` (chart guard).
  The exponential chart (`HaarChart`, Fact 2.5(c)) is a parameter of `Y^s`.
* `Flow.condLaw`: the probability measure `P̃_V` on the pairs `(U, ω)` with density proportional to
  `e^{-H_m(U) - ℓ(Q(U,ω),V)}` (6.6).
* `EventSetting`: the data `D, o, R_Y, 𝒰, g, X_*, χ₀` of Definition 6.6 with the conditions
  (e.event); `EventSetting.Bfld`, `.gPrime`, `.Afld`, `.chi`, `.avg`, `.norm1U`, `.bad`: the fields
  `B(V)`, `g'(U,V)`, `A(U,V)`, the cut-off `χ`, the average `⟨f⟩(V)`, `‖Z‖_{1,𝒰}` and the bad event.
* `IsLocalAt`: local polynomials (6.12), as `MvPolynomial`s in the basis coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## The exponential chart of Haar measure (Fact 2.5(c)) -/

open scoped Matrix.Norms.Frobenius in
/-- **The exponential chart of Haar measure** (note, Fact 2.5(c)), as data: a radius
`r₀ = r > 0` such that `exp` maps the ball `{|X| < r}` of `su(N)` diffeomorphically onto an open
neighbourhood `O` of `1` (open image, a `C^∞` inverse `inv` on `O`), a `C^∞` positive density `J` on
the ball with `∫ f dU = ∫_{|X|<r} f(exp X) J(X) dX` for every Haar integrable `f` vanishing outside
`O` (`dX` the Lebesgue measure of the inner product of `su(N)`), and the bounds `J ≥ c`,
`|∇ log J| ≤ C` on `|X| ≤ r/2`. Smoothness is `C^∞`, `((⊤ : ℕ∞) : WithTop ℕ∞)`, as in the note
("diffeomorphically", "smooth"); `J` and `inv` are also real analytic, which is not used. That such
data exist is `Facts.Haar.ChartStmt`. -/
structure HaarChart (N : ℕ) where
  r : ℝ
  r_pos : 0 < r
  J : Lie N → ℝ
  J_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J (Metric.ball 0 r)
  J_pos : ∀ X ∈ Metric.ball (0 : Lie N) r, 0 < J X
  image_open : IsOpen (expSU '' Metric.ball (0 : Lie N) r)
  inv : Matrix (Fin N) (Fin N) ℂ → Lie N
  inv_left : ∀ X ∈ Metric.ball (0 : Lie N) r, inv (expSU X : Matrix (Fin N) (Fin N) ℂ) = X
  inv_smooth : ∀ X ∈ Metric.ball (0 : Lie N) r,
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) inv (expSU X : Matrix (Fin N) (Fin N) ℂ)
  changeVariables : ∀ f : SU N → ℝ, Integrable f (haarSU N) →
    (∀ V, V ∉ expSU '' Metric.ball (0 : Lie N) r → f V = 0) →
    ∫ V, f V ∂(haarSU N) = ∫ X in Metric.ball (0 : Lie N) r, f (expSU X) * J X
  bounds : ∃ c C : ℝ, 0 < c ∧ ∀ X : Lie N, ‖X‖ ≤ r / 2 →
    c ≤ J X ∧ ‖fderiv ℝ (fun Y => Real.log (J Y)) X‖ ≤ C

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-! ## The setting of one step (Definition 6.2)

Every object of the setting takes the proof `hm1 : F.Def (m + 1)` that `U_{m+1}` is defined
(note:1317, "Let `U_{m+1}` be defined"): without it the side of the
coarse torus and the relation `L_m = b L_{m+1}` are not available. -/

/-- `Q_f(U) = q_i(sh_{by} per U)` for a coarse link `f = (y, i)` (note, Definition 6.2). -/
def Qf (m : ℕ) (_hm1 : F.Def (m + 1)) (U : Field (Torus (F.side m)) (SU N))
    (f : Link (Torus (F.side (m + 1)))) : SU N :=
  K.q f.2 (translate (coarseZ K.b (liftPt f.1)) (periodic (F.side m) U))

/-- `Φ(U, V) = W_0^Λ(U) + Σ_f ρ(V_f Q_f(U)⁻¹)`, with `W_0 = W̃_m` (note, Definition 6.2). -/
def Phi (m : ℕ) (hm1 : F.Def (m + 1)) (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  F.Wt m hm1.prev U + ∑ f, rho (V f * (F.Qf m hm1 U f)⁻¹)

/-- The domain of the formula `Y^s` (note, Definition 6.2: "for `s > 0`, a fine field `A` which vanishes
on `𝒯` and has `|sA_e| < r_0` at every link"), for the chart `H`. Statements
about `Ys`, or about its derivatives at `(A, B)`, assume `YsDomain` at `A` (the set is open in the free
coordinates, so the derivatives there are those of the formula). -/
def YsDomain (m : ℕ) (H : HaarChart N) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N)) : Prop :=
  0 < s ∧ (∀ e, inTreeT K.b e → A e = 0) ∧ ∀ e, ‖s • A e‖ < H.r

/-- `Y^s(A, B) = s^{-2} Φ(exp(sA), exp(sB)) - Σ_{e∉𝒯} log υ(sA_e)` (note, Definition 6.2), with the
exponential chart `H` of Fact 2.5(c) as data and `υ = J/J(0)` its normalised density (
the chart is no longer an arbitrary function). The formula is evaluated at every field (an ambient
function, convenient for derivatives); it has its meaning on `F.YsDomain m H s A`, which the
statements assume. -/
def Ys (m : ℕ) (hm1 : F.Def (m + 1)) (H : HaarChart N) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  s⁻¹ ^ 2 * F.Phi m hm1 (expField (s • A)) (expField (s • B)) -
    ∑ e : FreeT K.b (F.side m), Real.log (H.J (s • A e.1) / H.J 0)

/-- `(T̄A)_f = Σ_e T̄^Λ(f,e) A_e` for a fine Lie field (the periodic kernel of `T̄`, note 6.2). -/
def TbarT (m : ℕ) (_hm1 : F.Def (m + 1)) (A : Field (Torus (F.side m)) (Lie N)) :
    Field (Torus (F.side (m + 1))) (Lie N) :=
  fun f => ∑ e, TbT K.params (F.side (m + 1)) (F.side m) f e • A e

/-- `Y_0(A, B) = ½⟨A, K^Λ A⟩ + ½‖B - T̄A‖²` with `K = K̃_m` (note, Definition 6.2). -/
def Y0 (m : ℕ) (hm1 : F.Def (m + 1)) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  (∑ e, ∑ e', perKern (F.side m) (F.side m) (F.Kt m hm1.prev) e e' * inner ℝ (A e) (A e')) / 2 +
    (∑ f, ‖B f - F.TbarT m hm1 A f‖ ^ 2) / 2

/-- `Γ^Λ` for `K = K̃_m` on the fine torus (note, Definition 6.2; Statement 4.9(vi)). -/
def GammaL (m : ℕ) (hm1 : F.Def (m + 1)) : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ :=
  gammaT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)

/-- `J^Λ` for `K = K̃_m`, acting on coarse Lie fields (note, Definition 6.2). -/
def JL (m : ℕ) (hm1 : F.Def (m + 1)) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    Field (Torus (F.side m)) (Lie N) :=
  fun e => ∑ f, jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e f • B f

/-! ## The measure `P̃_V` (Definition 6.6) -/

/-- The density `e^{-H_m(U) - β_m Σ_e ρ(V_e Q_e(U,ω)⁻¹)}` (note, Definition 6.6). -/
def condDensity (m : ℕ) (hm1 : F.Def (m + 1)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(F.energyAt m hm1.prev p.1) -
    F.βs m * ∑ e, rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹)))

/-- `P̃_V`: product Haar measure times `omegaLaw`, with the density `condDensity`, normalised
(note, Definition 6.6). -/
def condLaw (m : ℕ) (hm1 : F.Def (m + 1)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1))) :=
  (((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))).withDensity (F.condDensity m hm1 V)
      Set.univ)⁻¹ •
    ((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))).withDensity (F.condDensity m hm1 V)

/-- `𝓔_V[f]` for a function with values in `[0, ∞]` (note, Definition 6.6: "also for functions with
values in `[0,∞]`"), defined before any integrability is known. -/
def condAvgNN (m : ℕ) (hm1 : F.Def (m + 1)) (f : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) → ℝ≥0∞)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ≥0∞ :=
  ∫⁻ p, f p ∂(F.condLaw m hm1 V)

end Flow

/-- Product Haar measure on the links outside the tree, on the fields which are one on the tree (note,
Statement 6.7(d): "the integrals are over the fields `U'` which are one on `𝒯`, against product Haar
measure on the other links"). -/
def treeHaar (b : ℕ) (L : ℕ+) : Measure (Field (Torus L) (SU N)) :=
  (Measure.pi fun _ : FreeT b L => haarSU N).map
    fun x e => if h : inTreeT b e then 1 else x ⟨e, h⟩

/-! ## Cubes in the coarse torus and their cells -/

/-- The cube `Y = {o + z : |z_α| ≤ R}` of a torus (note, Definition 6.6). -/
def InCubeT {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (x : Pt (Torus L)) : Prop :=
  ∃ z : Pt ℤ, (∀ α, |z α| ≤ (R : ℤ)) ∧ x = o + proj L z

/-- A link of the cube: both endpoints in the cube. -/
def LinkOfCubeT {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (e : Link (Torus L)) : Prop :=
  InCubeT o R e.1 ∧ InCubeT o R e.tgt

/-- The union `bY` of the cells `by + {0,…,b-1}⁴`, `y ∈ Y` (note, Definition 6.6). -/
def InCellsT {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (o : Pt (Torus Lc)) (R : ℕ)
    (x : Pt (Torus Lf)) : Prop :=
  ∃ y, InCubeT o R y ∧ ∃ r : Pt ℕ, (∀ α, r α < b) ∧ x = coarsePt h y + fun α => (r α : Torus Lf)

/-- A link of `bY`: both endpoints in `bY`. -/
def LinkOfCellsT {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (o : Pt (Torus Lc)) (R : ℕ)
    (e : Link (Torus Lf)) : Prop :=
  InCellsT h o R e.1 ∧ InCellsT h o R e.tgt

/-- The coarse point `y` of the cell `by + {0,…,b-1}⁴` which contains the fine point `x`. -/
def cellBase (b : ℕ) {Lc Lf : ℕ+} (x : Pt (Torus Lf)) : Pt (Torus Lc) :=
  fun α => (((x α).val / b : ℕ) : Torus Lc)

/-- The offset `r = x - by ∈ {0,…,b-1}⁴` of the fine point `x` in its cell. -/
def cellOff (b : ℕ) {Lf : ℕ+} (x : Pt (Torus Lf)) : Pt ℤ := fun α => (((x α).val % b : ℕ) : ℤ)

/-- The cut-off function of Definition 6.6: `C^∞` (`((⊤ : ℕ∞) : WithTop ℕ∞)`; with `⊤ : WithTop ℕ∞`,
real analyticity, no such function exists, `Tests.not_analytic_cutoff`), with values in `[0,1]`, `1`
on `[0,1]` and `0` on `[2,∞)`. The note fixes one such function; the statements quantify over it
before their thresholds. `exists_cutoffSpec` proves that one exists. -/
def CutoffSpec (χ₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₀ ∧ (∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) ∧
    (∀ t, 0 ≤ t → t ≤ 1 → χ₀ t = 1) ∧ ∀ t, 2 ≤ t → χ₀ t = 0

/-- **A cut-off function exists**: `t ↦ smoothTransition (2 - t)`. -/
theorem exists_cutoffSpec : ∃ χ₀ : ℝ → ℝ, CutoffSpec χ₀ := by
  refine ⟨fun t => Real.smoothTransition (2 - t), ?_, fun t => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun t _ ht => Real.smoothTransition.one_of_one_le (by linarith),
    fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The data of Definition 6.6 for a flow, a level `m` with `U_{m+1}` defined, the radius `c₁` of
Statement 2.8, the fixed cut-off function `χ₀` and the real exponent `D` (`D` is real,
`χ₀` is fixed before the thresholds): `D ≥ 6`, the centre `o`, the positive radius `R_Y`, the event `𝒰`
and the gauge map `g` with the conditions (e.event), and the unit vector `X_*`. -/
structure EventSetting {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ) where
  six_le_D : 6 ≤ D
  o : Pt (Torus (F.side (m + 1)))
  RY : ℕ
  RY_pos : 0 < RY
  RY_lo : Real.log (F.βs m) ^ 6 ≤ 2 * (RY : ℝ) + 1
  RY_hi : 2 * (RY : ℝ) + 1 ≤ Real.log (F.βs m) ^ D
  RY_side : 2 * RY + 1 < (F.side (m + 1) : ℕ)
  𝒰 : Set (Field (Torus (F.side (m + 1))) (SU N))
  𝒰_meas : MeasurableSet 𝒰
  g : Field (Torus (F.side (m + 1))) (SU N) → Gauge (Torus (F.side (m + 1))) N
  g_meas : Measurable g
  prob : Real.exp (-(Real.log (F.βs m) ^ D)) ≤ (F.law (m + 1) hm1 𝒰).toReal
  event : ∀ V ∈ 𝒰, ∀ e, LinkOfCubeT o RY e →
    absSU (gaugeAct (g V) V e) < c₁ ∧
      ‖logSU (gaugeAct (g V) V e)‖ ≤ (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ D
  Xstar : Lie N
  Xstar_norm : ‖Xstar‖ = 1

namespace EventSetting

variable {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ}
  {D : ℝ}
variable (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `s = α^{-1/2}`. -/
def s (_S : EventSetting F m hm1 c₁ χ₀ D) : ℝ := (F.βs m) ^ (-(1 / 2 : ℝ))

open Classical in
/-- `B(V)_e = s⁻¹ log(g(V)V)_e` on the links of `Y` if `V ∈ 𝒰`, and `0` otherwise (note, 6.6). -/
def Bfld (V : Field (Torus (F.side (m + 1))) (SU N)) : Field (Torus (F.side (m + 1))) (Lie N) :=
  fun e => if V ∈ S.𝒰 ∧ LinkOfCubeT S.o S.RY e then S.s⁻¹ • logSU (gaugeAct (S.g V) V e) else 0

/-- `g'(U,V)(x) = g(V)(y) U(π_x)` for `x` in the cell of `by`, with `π_x` the path in the tree of the
cell from `by` to `x` (the path changing the coordinates in order, note 6.6 and Definition 4.1). -/
def gPrime (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Gauge (Torus (F.side m)) N := fun x =>
  S.g V (cellBase K.b x) *
    pathProd U (coarsePt (F.side_succ hm1) (cellBase K.b x)) (cellOff K.b x)

open Classical in
/-- `A(U,V)_e = s⁻¹ log U'_e` on the links of `bY` with `|U'_e| < c₁`, `s⁻¹ X_*` on the other links
of `bY`, `0` elsewhere, with `U' = g'U` (note, 6.6). -/
def Afld (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Field (Torus (F.side m)) (Lie N) := fun e =>
  if LinkOfCellsT (F.side_succ hm1) S.o S.RY e then
    (if absSU (gaugeAct (S.gPrime U V) U e) < c₁ then S.s⁻¹ • logSU (gaugeAct (S.gPrime U V) U e)
      else S.s⁻¹ • S.Xstar)
  else 0

open Classical in
/-- `χ = Π_e χ₀(|A_e|/(log α)^{2D+7})` over the links of `bY` (note, 6.6). -/
def chi (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  ∏ e ∈ Finset.univ.filter (LinkOfCellsT (F.side_succ hm1) S.o S.RY),
    χ₀ (‖S.Afld U V e‖ / Real.log (F.βs m) ^ (2 * D + 7))

/-- `⟨f⟩(V) = 𝓔_V[χ(·,V) f(A(·,V), B(V))]` (note, 6.6), for `f` with values in a real Banach space
(componentwise for `su(N)`-valued `f`). -/
def avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → E)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : E :=
  ∫ p, S.chi p.1 V • f (S.Afld p.1 V) (S.Bfld V) ∂(F.condLaw m hm1 V)

/-- `‖Z‖_{1,𝒰} = E[|Z(U_{m+1})| 1_𝒰] / P[𝒰]` (note, 6.6), in `[0, ∞]`. -/
def norm1U {E : Type} [NormedAddCommGroup E] (Z : Field (Torus (F.side (m + 1))) (SU N) → E) :
    ℝ≥0∞ :=
  (∫⁻ V in S.𝒰, ‖Z V‖ₑ ∂(F.law (m + 1) hm1)) / F.law (m + 1) hm1 S.𝒰

/-- `‖Z‖_{1,𝒰}` for `Z` with values in `[0, ∞]` (note, Definition 6.6 and Statement 6.9).
R5). -/
def mean1U (Z : Field (Torus (F.side (m + 1))) (SU N) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ V in S.𝒰, Z V ∂(F.law (m + 1) hm1)) / F.law (m + 1) hm1 S.𝒰

/-- `⟨f⟩(V) = 𝓔_V[χ f(A, B)]` for `f` with values in `[0, ∞]` (note, Definition 6.6). -/
def avgNN (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ≥0∞)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (S.chi p.1 V) * f (S.Afld p.1 V) (S.Bfld V) ∂(F.condLaw m hm1 V)

/-- The bad event: `V ∈ 𝒰` and `|A_e| > (log α)^{2D+7}` for some link `e` of `bY`, as a set of pairs
`(U_m, U_{m+1})` (note, 6.6). -/
def bad : Set (Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N)) :=
  {p | p.2 ∈ S.𝒰 ∧ ∃ e, LinkOfCellsT (F.side_succ hm1) S.o S.RY e ∧
    Real.log (F.βs m) ^ (2 * D + 7) < ‖S.Afld p.1 p.2 e‖}

end EventSetting

/-! ## Local polynomials (Definition 6.12) -/

/-- The variables of a local polynomial: the basis coordinates of the fine field at the links outside
the tree, and those of the coarse field. -/
abbrev LocalVar (b : ℕ) (Lc Lf : ℕ+) (N : ℕ) : Type :=
  (FreeT b Lf × LieIdx N) ⊕ (Link (Torus Lc) × LieIdx N)

/-- The distance of a variable from `b𝒴` in the fine lattice: `min_{y∈𝒴} |x - by|` for a fine link
`(x,i)`, `min_{y∈𝒴} |by' - by|` for a coarse link `(y',i)` (note, Definition 6.12). -/
def LocalVar.dist {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc)))
    (v : LocalVar b Lc Lf N) : ℕ :=
  match v with
  | .inl p => ((𝒴.image fun y => pdist p.1.1.1 (coarsePt h y)).min).untopD 0
  | .inr p => ((𝒴.image fun y => pdist (coarsePt h p.1.1) (coarsePt h y)).min).untopD 0

/-- `f` is local at `𝒴` with rate `ν`: `Σ_monomials e^{ν r} |coefficient| ≤ 1`, with `r` the largest
distance of a variable of the monomial from `b𝒴` (`0` for the empty monomial) (note, 6.12). -/
def IsLocalAt {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (f : MvPolynomial (LocalVar b Lc Lf N) ℝ)
    (𝒴 : Finset (Pt (Torus Lc))) (ν : ℝ) : Prop :=
  ∑ s ∈ f.support, Real.exp (ν * (s.support.sup fun v => LocalVar.dist h 𝒴 v : ℕ)) *
    |MvPolynomial.coeff s f| ≤ 1

/-- The admissible sets `𝒴` of Definition 6.12: nonempty, at most three points of `Y` with
`|y - o| ≤ (log α)^4`. -/
def AdmissibleCentres {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (α : ℝ) (𝒴 : Finset (Pt (Torus L))) :
    Prop :=
  𝒴.Nonempty ∧ 𝒴.card ≤ 3 ∧ ∀ y ∈ 𝒴, InCubeT o R y ∧ (pdist y o : ℝ) ≤ Real.log α ^ 4

end YMFlow
