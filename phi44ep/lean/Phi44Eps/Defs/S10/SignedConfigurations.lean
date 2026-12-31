module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Defs.S1112.SignedMeasures
public import Phi44Eps.Defs.S1112.ContinuumKernels

/-!
# Signed measures on configurations: their forms, norms, contacts, joins and trees

Paper `paper/phi44eps.tex`, lines 3410–3420 (the form e.fix.form and the norms `‖μ‖`, `‖μ‖₁`), 3546–3560 (contact and join in the continuum), 3590 (trees).

A signed measure on configurations `[z₁,…,z_m]` modulo translations is given by a `SignedMeasure (Fin m → Space)`, a law of representatives. The representative with the first point at the origin
(`Core/Running.lean`) is one of them. The form e.fix.form and the diameter do not change if a configuration is translated, so everything below depends only on the measure modulo translations; the
statements hold for every choice of the representatives.

* `configForm μ` is the form `μ[q₁,…,q_m]`, `configNorm μ` is `‖μ‖` (the norm e.src.norm of this form), `configNormOne μ` is `‖μ‖₁` for a positive measure; for a signed one it is
  `configNormOne μ.variation`.
* A signed measure on `ℝ³` is regarded as one on configurations of two points, with `z₂ - z₁` as the variable: `displacementConfig v = (0, v)`. Its norms are `displacementNorm`, `displacementNormOne`.
* `latticeMeasure R w` is the signed measure `∑ₓ w(x) δ_{[x/R]}` of Section 7 (`S7/Shapes.lean`), which is given there by its weights.
* `heatLaw` is the measure `K` with the density `k` (line 3380). `measureJoin`, `signedJoin` are the join `𝒥_B`, with the law `K` or another one; the contact is `configTrace (spaceHeatKernel 1)`, `signedConfigTrace (spaceHeatKernel 1)`
  of Section 12, which joins the last two points by `k` and forgets them. `treeMeasure` is the law of labelled points on a tree.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-! ### Forms and norms (lines 3410–3420) -/

/-- The form `μ[q₁,…,q_m] = ∫ ∫_{ℝ³} ∏_i q_i(a + z_i) da dμ(z)` of a signed measure on configurations (e.fix.form, line 3413). For `m ≥ 1` and continuous `q_i` with compact support the inner integral is a
bounded continuous function of `z`, so the outer one converges. -/
def configForm {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (q : Fin m → Space → ℝ) : ℝ := ∫ᵛ z, (∫ a : Space, ∏ i, q i (a + z i)) ∂•μ

/-- `‖μ‖`, the norm e.src.norm of the form `μ[q₁,…,q_m]` (line 3416). The form does not depend on the source, so the supremum over the sources is attained at zero. -/
def configNorm {m : ℕ} (μ : SignedMeasure (Fin m → Space)) : ℝ≥0∞ := formNorm fun _ q => configForm μ q

/-- `‖μ‖₁ = ∫ (1 + diam z)^400 dμ(z)` for a positive measure (line 3416). For a signed measure `μ` the paper's `‖μ‖₁` is `configNormOne μ.variation`. -/
def configNormOne {m : ℕ} (μ : Measure (Fin m → Space)) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal ((1 + configDiam z) ^ 400) ∂μ

/-- The configuration `(0, v)` of two points with `z₂ - z₁ = v` (line 3416). -/
def displacementConfig (v : Space) : Fin 2 → Space := ![0, v]

/-- `‖ν‖` for a signed measure on `ℝ³`, "regarded as a measure on configurations of two points, with the variable `z₂ - z₁`" (line 3416). -/
def displacementNorm (ν : SignedMeasure Space) : ℝ≥0∞ := configNorm (ν.map displacementConfig)

/-- `‖ν‖₁ = ∫ (1 + |v|)^400 dν(v)` for a positive measure on `ℝ³` (lines 3416). -/
def displacementNormOne (ν : Measure Space) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ 400) ∂ν

/-- The signed measure `∑ₓ w(x) δ_{[x/R]}` on configurations of `m` points with the weights `w` of Section 7 (line 1793), where `x` runs over the lattice configurations modulo translations. It is finite, and equal to this
sum, if `w` is absolutely summable over the families with first point `0`; otherwise it is `0` in Lean. -/
def latticeMeasure {m : ℕ} (R : ℝ) (w : (Fin m → Site) → ℝ) : SignedMeasure (Fin m → Space) :=
  signedDiff (Measure.sum fun x : PinnedFamily Site m => ENNReal.ofReal (w x.1) • Measure.dirac fun i => scaledSite R (x.1 i))
    (Measure.sum fun x : PinnedFamily Site m => ENNReal.ofReal (-w x.1) • Measure.dirac fun i => scaledSite R (x.1 i))

/-! ### The join (lines 1808, 3554–3559) -/

/-- The measure `K` on `ℝ³` with the density `k(z) = (4π)^{-3/2} e^{-|z|²/4}`, "the heat kernel at time one" (line 3380). -/
def heatLaw : Measure Space := volume.withDensity fun z => ENNReal.ofReal (spaceHeatKernel 1 z)

/-- The `k`-th point of a configuration, counted from `0`; the origin if there is no such point. -/
def pointAt {m : ℕ} (z : Fin m → Space) (k : ℕ) : Space := if h : k < m then z ⟨k, h⟩ else 0

/-- The points of the join (line 1808): `z = [(z_i)_{i ∈ B}, a]` and `z' = [(z_i)_{i ∉ B}, b]` are placed such that `a = 0` and `b = a + v`, and `a`, `b` are removed. The points of `z` with the labels in `B` are
listed in the order of the labels, and `a` is the last point of `z`; in the same way for `z'`. So the configurations have `|B| + 1` and `|Bᶜ| + 1` points. -/
def joinPoints {m m' n : ℕ} (B : Finset (Fin n)) (z : Fin m → Space) (z' : Fin m' → Space) (v : Space) : Fin n → Space := fun i =>
  if i ∈ B then pointAt z #{j ∈ B | j < i} - pointAt z (m - 1) else v + (pointAt z' #{j ∈ Bᶜ | j < i} - pointAt z' (m' - 1))

/-- The join `𝒥_B(μ,μ')` with the law `κ` of the displacement (line 1808), for positive measures: the image of the product of `μ`, `μ'` and `κ` under `joinPoints B`. In Section 10 (line 3554) `κ` is `K = heatLaw`; the
join of Section 7 has `κ = K_R`. -/
def measureJoin (κ : Measure Space) {m m' n : ℕ} (B : Finset (Fin n)) (μ : Measure (Fin m → Space)) (μ' : Measure (Fin m' → Space)) : Measure (Fin n → Space) :=
  ((μ.prod μ').prod κ).map fun p => joinPoints B p.1.1 p.1.2 p.2

/-- The join of two signed measures: the bilinear extension of `measureJoin`, written with the Jordan decompositions `μ = μ⁺ - μ⁻` and `μ' = μ'⁺ - μ'⁻`. -/
def signedJoin (κ : Measure Space) {m m' n : ℕ} (B : Finset (Fin n)) (μ : SignedMeasure (Fin m → Space)) (μ' : SignedMeasure (Fin m' → Space)) : SignedMeasure (Fin n → Space) :=
  signedDiff
    (measureJoin κ B μ.toJordanDecomposition.posPart μ'.toJordanDecomposition.posPart + measureJoin κ B μ.toJordanDecomposition.negPart μ'.toJordanDecomposition.negPart)
    (measureJoin κ B μ.toJordanDecomposition.posPart μ'.toJordanDecomposition.negPart + measureJoin κ B μ.toJordanDecomposition.negPart μ'.toJordanDecomposition.posPart)

/-! ### Trees (line 3572) -/

/-- The displacement `v` of all points with labels in `I`. -/
def edgeShift {m : ℕ} (I : Finset (Fin m)) (v : Space) : Fin m → Space := fun i => if i ∈ I then v else 0

/-- "The law of labelled points on a tree whose edges are independent displacements with the signed laws `η₁,…,η_n`" (line 3572). If `I e` is the set of the labels that the edge `e` separates from a root, then the point with the label
`i` is `z_i = ∑_{e : i ∈ I e} v_e`, relative to the root. So the configuration is the sum of the independent vectors `edgeShift (I e) v_e` of `(ℝ³)^m`, and its law is the convolution of their laws. -/
def treeMeasure {m n : ℕ} (I : Fin n → Finset (Fin m)) (η : Fin n → SignedMeasure Space) : SignedMeasure (Fin m → Space) :=
  (List.ofFn fun e => (η e).map (edgeShift (I e))).foldr signedConv (VectorMeasure.dirac 0 1)

/-! ### Checks -/

theorem measurable_displacementConfig : Measurable displacementConfig := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i <;> simp only [displacementConfig] <;> fun_prop

theorem measurable_pointAt {m : ℕ} (k : ℕ) : Measurable fun z : Fin m → Space => pointAt z k := by
  unfold pointAt
  split_ifs <;> fun_prop

theorem measurable_joinPoints {m m' n : ℕ} (B : Finset (Fin n)) :
    Measurable fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => joinPoints B p.1.1 p.1.2 p.2 := by
  refine Measurable.of_eval fun i => ?_
  have h1 (k : ℕ) : Measurable fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => pointAt p.1.1 k :=
    (measurable_pointAt k).comp (measurable_fst.comp measurable_fst)
  have h2 (k : ℕ) : Measurable fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => pointAt p.1.2 k :=
    (measurable_pointAt k).comp (measurable_snd.comp measurable_fst)
  unfold joinPoints
  split_ifs
  · exact (h1 _).sub (h1 _)
  · exact measurable_snd.add ((h2 _).sub (h2 _))

theorem measurable_edgeShift {m : ℕ} (I : Finset (Fin m)) : Measurable (edgeShift I) := by
  refine Measurable.of_eval fun i => ?_
  unfold edgeShift
  split_ifs <;> fun_prop

/-- The diameter of the configuration `(0, v)` is `|v|`, so the two forms of `‖ν‖₁` agree. -/
theorem displacementNormOne_eq (ν : Measure Space) : displacementNormOne ν = configNormOne (ν.map displacementConfig) := by
  have h (v : Space) : configDiam (displacementConfig v) = ‖v‖ := by
    simp [configDiam, displacementConfig, Matrix.range_cons, Metric.diam_pair, Set.pair_comm]
  have hc : Continuous fun z : Fin 2 → Space => ‖z 0 - z 1‖ := by fun_prop
  have hd : (fun z : Fin 2 → Space => configDiam z) = fun z => ‖z 0 - z 1‖ := by
    funext z
    have : Set.range z = {z 0, z 1} := by ext x; simp [Fin.exists_fin_two, eq_comm]
    rw [configDiam, this, Metric.diam_pair, dist_eq_norm]
  rw [configNormOne, lintegral_map _ measurable_displacementConfig]
  · simp only [h, displacementNormOne]
  · simp only [hd]
    exact ((continuous_const.add hc).pow 400).measurable.ennreal_ofReal

/-- The norms of the zero measure vanish. -/
theorem configNorm_zero {m : ℕ} : configNorm (0 : SignedMeasure (Fin m → Space)) = 0 := by
  simpa [configNorm, configForm] using formNorm_zero (l := m)

end Phi44Eps
