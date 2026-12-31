module

public import KPZ.Defs.Products
public import KPZ.Defs.Semigroup

/-!
# Foundations: regional versions of weights and masses, measurability of Feynman–Kac kernels

Three background statements.

* `BridgeWeightLocality`: the weight of a path in a closed tube has a version that is jointly
  measurable in the path and the noise near the tube, valid at every fixed path and along the
  bridges of every endpoint law, even one that depends on all of the noise.
* `DiskMassLocality`: the mass of the paths confined to a disk, as a function of the centre, the
  end points and the noise of the time slab, jointly measurable, so that it can be evaluated at
  centres chosen by the exterior noise (Step 1 of the proof of Proposition 9.17); its section at a
  fixed centre is a function of the noise near that disk.
* `FeynmanKacMeasurability`: the Feynman–Kac kernels of Lemma 8.4 are jointly measurable in time,
  drift and both end points.

`Foundations.Locality` (`Products.lean`) is a corollary of `BridgeWeightLocality`: integrate the
version over the bridges.

**Noise.** The first two statements assume a regular white noise (`IsRegularWhiteNoise`):
the endpoint laws are random, and for a white noise that is only jointly measurable the weight
along the bridges of a random endpoint law depends on the version of the noise (see the
counterexample in the docstring of `IsRegularWhiteNoise`). Every white noise has a regular version
(`Foundations.RegularVersion`). `FeynmanKacMeasurability` is deterministic.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Regional version of the weight in a tube.** For a regular white noise, a tube `(B_r)` of
closed sets and `J = I ∩ [s,t]`, the weight `1_T(X) 𝒲_J(X)` of the paths `X ∈ T` (in `B_r` at
every `r ∈ J`) has a version `G(X, ω)`, measurable for Borel(paths) ⊗ the σ-algebra of the noise
in the region `R` (times in `J`, within `d/8` of `B_r` modulo `l`). It equals the weight almost
surely at every fixed path, and, for every Markov kernel `ν` (which may depend on all of the
noise), almost surely at `ν_ω`-almost every end point pair and almost every bridge path.

Section 8.2: the restricted mass "uses only the noise at these times within distance
`d/8` of `B` modulo `l`". Used with Section 8.5 ("at each fixed path the weight from the
removed interval then integrates to one"), in Steps 1, 2 and 4 of the proof of Lemma 8.5 and in
Steps 2 and 4 of the proof of Lemma 9.10. `Locality` is its integral over the bridges.
Proof: `X ∈ T` puts `f_X` in `H_R = {h = 0 off R}`; `G = 1_T exp(ξ_R(f_X) - ½w(0)|J|)` with
`ξ_R(h) = lim ∑_k ⟨h,e_k⟩ξ(e_k)`, `(e_k)` orthonormal in `H_R`. Fixed paths: `ξ_R(h) = ξ(Π_R h)`
a.s. Bridges: for each centred bridge `b`, `ξ(f)`, `ξ((1-Π_R)f)`, `ξ_R(f)` (`f = f_{X(z,b)}`) are
a.s. continuous in `z`, so `ξ(f) = ξ_R(f)` at every `z` with `X(z,b) ∈ T` off one null set;
Tonelli over `b`, `ν_ω`, `P` as in `AdditivityAlongBridges`. -/
def BridgeWeightLocality.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ I : Set ℝ, MeasurableSet I → ∀ s t : ℝ, s < t →
    ∀ B : ℝ → Set Plane, (∀ r, IsClosed (B r)) →
      let J := I ∩ Set.Icc s t
      let T := {X : Path | ∀ r ∈ J, X r ∈ B r}
      let R := {p : ℝ × Plane | p.1 ∈ J ∧ ∃ b ∈ B p.1, torusNorm l (p.2 - b) ≤ d / 8}
      let W : Path → Ω → ℝ≥0∞ := fun X ω =>
        T.indicator (fun X' => ENNReal.ofReal (weight η d v ξ J X' ω)) X
      ∃ G : Path × Ω → ℝ≥0∞,
        Measurable[(inferInstance : MeasurableSpace Path).prod (noiseSigma ξ R)] G ∧
        (∀ X : Path, (fun ω => G (X, ω)) =ᵐ[P] W X) ∧
        ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
          ∀ᵐ ω ∂P, ∀ᵐ z ∂ν ω, ∀ᵐ X ∂bridge s t z.1 z.2, G (X, ω) = W X ω

/-- **Mass confined to a disk, jointly in the centre.** For a regular white noise,
`J = I ∩ [s,t]` and a radius `a`, let `m(c, z)` be the mass of the bridges from `z = (x, y)` that
stay in the closed disk `B̄(c, a)` at the times of `J`. There is a version `g((c, z), ω)`,
measurable for Borel ⊗ the σ-algebra of the noise in the slab `J × ℝ²`, with `g(u, ·) = m(u)` at
`ν_ω`-almost every `u = (c, z)` almost surely, for every Markov kernel `ν` (a centre chosen by the
noise, e.g. by the noise off the slab). For each fixed `c`, `g((c, ·), ·)` agrees, along every
endpoint kernel, with a function measurable for Borel ⊗ the noise of
`J × {y : |y - c|_l ≤ a + d/8}` (on the plane `J × B̄(c, a + d/8)`, by `torusNorm_top`).

Used in Step 1 of the proof of Proposition 9.17 (trials in disks about points chosen by `k` and
the exterior noise; Step 3 of the proof of Lemma 9.15: "the trials are independent") and in
Steps 1 to 4 of the proof of Lemma 9.22 (fixed lattice disks). `a ≥ 0` is not needed (for `a < 0`
and `J ≠ ∅` both sides vanish).
Proof: `G₀` of `BridgeWeightLocality` for `B_r = ℝ²` (region `J × ℝ²`); then
`g(u, ω) = ∫ 1[X_r ∈ B̄(u.1, a), r ∈ J] G₀(X, ω) P^{u.2}(dX)` is measurable (test `r` in a countable
dense subset of `J`); apply `G₀` to `ν.map snd`. Fixed `c`: `G_c` of `BridgeWeightLocality` for
`B_r = B̄(c, a)` (its region lies in the stated one: triangle inequality for `|·|_l`),
`g_c(z, ω) = ∫ G_c(X, ω) P^z(dX)`; compare both with `m(c, z)` along `ν` and `ν.map (c, ·)`. -/
def DiskMassLocality.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ I : Set ℝ, MeasurableSet I → ∀ s t : ℝ, s < t → ∀ a : ℝ,
      let J := I ∩ Set.Icc s t
      let m : Plane × (Plane × Plane) → Ω → ℝ≥0∞ := fun u ω =>
        (∫⁻ X, {X : Path | ∀ r ∈ J, X r ∈ Metric.closedBall u.1 a}.indicator
          (fun X' => ENNReal.ofReal (weight η d v ξ J X' ω)) X ∂bridge s t u.2.1 u.2.2)
      ∃ g : (Plane × (Plane × Plane)) × Ω → ℝ≥0∞,
        Measurable[(inferInstance : MeasurableSpace (Plane × (Plane × Plane))).prod
          (noiseSigma ξ (J ×ˢ Set.univ))] g ∧
        (∀ ν : Kernel Ω (Plane × (Plane × Plane)), IsMarkovKernel ν →
          ∀ᵐ ω ∂P, ∀ᵐ u ∂ν ω, g (u, ω) = m u ω) ∧
        ∀ c : Plane, ∃ gc : (Plane × Plane) × Ω → ℝ≥0∞,
          Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod
            (noiseSigma ξ {p : ℝ × Plane | p.1 ∈ J ∧ torusNorm l (p.2 - c) ≤ a + d / 8})] gc ∧
          ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
            ∀ᵐ ω ∂P, ∀ᵐ z ∂ν ω, g ((c, z), ω) = gc (z, ω)

/-- **Feynman–Kac kernels are jointly measurable.** For every measurable potential `V` on
`(ℝ²)^n`, `(t, α, x, y) ↦ k_t(x, y) = feynmanKacKernel V α t x y` is measurable.

Used in the proofs of Lemmas 8.4, 8.5 and 9.10 (the periodised kernel and the `L¹ + L²` norm of the
Duhamel integral, Step 4 of the proof of Lemma 8.4). This is stronger than needed there: there is no
bound on `V`, `t` is any real number (for `t ≤ 0` the formula still has a value), and the kernel is
measurable jointly in the drift (Step 2 of the proof of Lemma 8.5 takes `α = (a - z)/h` from the end
points). The proof writes the product of bridges as the image of `∏ stdBridge` under
`b ↦ (bridgePath 0 t (x i) (y i) (b i))ᵢ`, by `Measure.pi_map_pi`; the integrand is measurable in
`(t, x, y, b, r)`, hence so are its integrals, and the heat factors are measurable in
`(t, α, x, y)`. -/
def FeynmanKacMeasurability.Stmt : Prop :=
  ∀ (n : ℕ) (V : (Fin n → Plane) → ℝ), Measurable V →
    Measurable fun p : (ℝ × (Fin n → Plane)) × ((Fin n → Plane) × (Fin n → Plane)) =>
      feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2

end KPZ.Foundations
