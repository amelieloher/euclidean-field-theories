module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import SigmaModel.Defs.Gradient
public import SigmaModel.Defs.Scales

/-!
# Correlations in time, the stationary process and the field limit (paper, L225, L458–L529)

* `corrHarmonic μ l t x y` is `C_l(t;x,y)` of L462, by the semigroup `heat μ`; no process is used, so it is
  defined on the plane as on the tori. `harmonic l q` is the tensor `H_l(q)`: the normalised orthogonal
  projection of `q^{⊗l}` onto the symmetric traceless tensors.
* `IsLangevin β R P q`: `q` has continuous paths and the finite-dimensional laws of the stationary diffusion,
  written with the semigroup `heat μ_R`. So its law on path space is determined.
* `IsLimitData P E W`: `E` is uniform on the sphere and `W` is an independent standard `ℝ^n`-valued white
  noise on `ℝ × ℝ²`, given by its characteristic functional. `limitKernel` is the integrand of (e.limit).
* `H^{-ε}(ℝ²; ℂ^n)` is Mathlib's `BesselPotentialSpace` with exponent `2`. Convergence in
  `C([0,T₀], H^{-ε}_loc)` means convergence after multiplication by each smooth cutoff `χ` of compact
  support, which is the local topology of the paper (L8313).
* `CoupledWithin μ ν c`: the quadratic Wasserstein distance of two joint laws of a direction and a path is at
  most `c`, by a coupling (L504–L507).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ContDiff NNReal SchwartzMap

namespace SigmaModel

variable {n : ℕ}

/-! ### Spherical harmonics and correlations -/

/-- Real tensors of rank `l` over `ℝ^n`. -/
abbrev Tensor (n l : ℕ) : Type := EuclideanSpace ℝ (Fin l → Fin n)

/-- The symmetric tensors all of whose contractions of two indices vanish. -/
def symTraceless (n l : ℕ) : Submodule ℝ (Tensor n l) where
  carrier := {T | (∀ (σ : Equiv.Perm (Fin l)) (I : Fin l → Fin n), T (I ∘ σ) = T I) ∧
    ∀ (a b : Fin l), a ≠ b → ∀ I : Fin l → Fin n,
      ∑ k, T (Function.update (Function.update I a k) b k) = 0}
  add_mem' h h' := ⟨fun σ I => by simp [h.1 σ I, h'.1 σ I], fun a b hab I => by
    simp [Finset.sum_add_distrib, h.2 a b hab I, h'.2 a b hab I]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c T h := ⟨fun σ I => by simp [h.1 σ I], fun a b hab I => by
    simp [← Finset.mul_sum, h.2 a b hab I]⟩

/-- The tensor power `q^{⊗l}`. -/
noncomputable def tensorPow (l : ℕ) (v : Amb n) : Tensor n l := WithLp.toLp 2 fun I => ∏ a, v (I a)

/-- `H_l(q)` (L458): the symmetric traceless part of `q^{⊗l}` divided by its norm. -/
noncomputable def harmonic (l : ℕ) (v : Amb n) : Tensor n l :=
  ‖(symTraceless n l).starProjection (tensorPow l v)‖⁻¹ • (symTraceless n l).starProjection (tensorPow l v)

theorem norm_harmonic_le (l : ℕ) (v : Amb n) : ‖harmonic l v‖ ≤ 1 := by
  unfold harmonic
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

theorem continuous_tensorPow (l : ℕ) : Continuous (tensorPow l : Amb n → Tensor n l) := by
  unfold tensorPow
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => continuous_finsetProd _ fun a _ => ?_)
  fun_prop

theorem measurable_harmonic (l : ℕ) : Measurable (harmonic l : Amb n → Tensor n l) := by
  have h : Continuous fun v : Amb n => (symTraceless n l).starProjection (tensorPow l v) :=
    (ContinuousLinearMap.continuous _).comp (continuous_tensorPow l)
  unfold harmonic
  exact h.norm.measurable.inv.smul h.measurable

section

variable {ι : Type*}

theorem memLp_harmonic (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x : ι) (I : Fin l → Fin n) :
    MemLp (fun q : Config ι n => ((harmonic l (q x : Amb n) I : ℝ) : ℂ)) 2 μ := by
  refine MemLp.of_bound (C := 1) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun q : Config ι n => (q x : Amb n) := by fun_prop
    have h2 : Measurable fun T : Tensor n l => T I := by fun_prop
    exact Complex.measurable_ofReal.comp (h2.comp ((measurable_harmonic l).comp h1))
  · refine ae_of_all _ fun q => ?_
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le _ I).trans (norm_harmonic_le l _)

/-- One component of the spin tensor `H_l(q_x)` in `L²(μ)`. -/
noncomputable def harmonicL2 (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x : ι)
    (I : Fin l → Fin n) : FunL2 μ :=
  (memLp_harmonic μ l x I).toLp _

/-- The stationary correlation `C_l(t;x,y) = 𝔼[H_l(q_x(0)) · H_l(q_y(t))]` (L462) for `t ≥ 0`, all tensor
indices contracted. -/
noncomputable def corrHarmonic [MeasurableSpace ι] (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ)
    (t : ℝ) (x y : ι) : ℝ :=
  ∑ I : Fin l → Fin n, (inner ℂ (harmonicL2 μ l x I) (heat μ t (harmonicL2 μ l y I))).re

end

/-! ### The stationary process on a torus -/

/-- `f₁ · e^{-s₁ℒ}(f₂ · e^{-s₂ℒ}(f₃ ⋯))` as an element of `L²(μ)`. -/
noncomputable def iterHeat {ι : Type*} [Fintype ι] [MeasurableSpace ι] (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    List (ℝ≥0 × C(Config ι n, ℂ)) → FunL2 μ
  | [] => ContinuousMap.toLp (E := ℂ) 2 μ ℂ 1
  | (s, f) :: l => ContinuousMap.toLp (E := ℂ) ⊤ μ ℂ f • heat μ s (iterHeat μ l)

/-- `f₁(q_t) f₂(q_{t+s₁}) f₃(q_{t+s₁+s₂}) ⋯` along one path. -/
def pathProd {ι : Type*} (q : ℝ≥0 → Config ι n) : ℝ≥0 → List (ℝ≥0 × C(Config ι n, ℂ)) → ℂ
  | _, [] => 1
  | t, (s, f) :: l => f (q t) * pathProd q (t + s) l

/-- `q` is the stationary spin diffusion on the torus of side `R` (L225–L226): continuous paths, and the
finite-dimensional laws given by the semigroup `e^{-tℒ}` in the law `μ_R`. This contains stationarity and the
Markov property, and it determines the law on path space. No generator and no martingale is used. -/
structure IsLangevin (β : ℝ) (R : ℕ) [NeZero R] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℝ≥0 → Ω → Config (Site R R) n) : Prop where
  /-- measurability at each time -/
  measurable : ∀ t, Measurable (q t)
  /-- every path is continuous -/
  continuous : ∀ o, Continuous fun t => q t o
  /-- `𝔼[f₁(q_0) f₂(q_{s₁}) f₃(q_{s₁+s₂}) ⋯] = ∫ f₁ · e^{-s₁ℒ}(f₂ · e^{-s₂ℒ}(f₃ ⋯)) dμ_R` -/
  law : ∀ l : List (ℝ≥0 × C(Config (Site R R) n, ℂ)),
    ∫ o, pathProd (fun t => q t o) 0 l ∂P = ∫ x, iterHeat (torusLaw β R R n) l x ∂torusLaw β R R n

/-! ### The rescaled field and its limit -/

/-- The plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The site `⌊r x⌋` of the torus of side `R`: periodic extension of the spins (L488). -/
noncomputable def rescaledSite (R : ℕ) (r : ℝ) (x : E2) : Site R R :=
  ((⌊r * x 0⌋ : ZMod R), (⌊r * x 1⌋ : ZMod R))

/-- `𝖷_t(x) = √(β/θ(r)) q_{⌊rx⌋}(t r²/β)` of (e.anchor), L491, with `θ(r) = mobilityScale n β B`. -/
noncomputable def rescaledField {R : ℕ} (β r B : ℝ) (q : ℝ≥0 → Config (Site R R) n) (t : ℝ) (x : E2) : Amb n :=
  √(β / mobilityScale n β B) • (q (t * r ^ 2 / β).toNNReal (rescaledSite R r x) : Amb n)

/-- The anchor `𝖷_0(h)`. -/
noncomputable def anchor {R : ℕ} (β r B : ℝ) (h : E2 → ℝ) (q : ℝ≥0 → Config (Site R R) n) : Amb n :=
  ∫ x, h x • rescaledField β r B q 0 x

/-- The direction `E_0` of the anchor. It has norm one when the anchor is not zero. -/
noncomputable def anchorDir {R : ℕ} (β r B : ℝ) (h : E2 → ℝ) (q : ℝ≥0 → Config (Site R R) n) : Amb n :=
  ‖anchor β r B h q‖⁻¹ • anchor β r B h q

/-- `𝒳_t(x) = 𝖷_t(x) - 𝖷_0(h)`. -/
noncomputable def anchoredField {R : ℕ} (β r B : ℝ) (h : E2 → ℝ) (q : ℝ≥0 → Config (Site R R) n)
    (t : ℝ) (x : E2) : Amb n :=
  rescaledField β r B q t x - anchor β r B h q

/-- The weight `h` of the anchor (L487): smooth, nonnegative, supported in the unit disk, integral one. -/
structure IsAnchorWeight (h : E2 → ℝ) : Prop where
  /-- smooth -/
  smooth : ContDiff ℝ ∞ h
  /-- nonnegative -/
  nonneg : ∀ x, 0 ≤ h x
  /-- supported in the unit disk -/
  support : ∀ x, 1 < ‖x‖ → h x = 0
  /-- integral one -/
  integral : ∫ x, h x = 1

/-- The heat semigroup `𝖲_v` of the plane with diffusivity one (L498): `∂_v 𝖲_v f = Δ 𝖲_v f`. -/
noncomputable def planeHeat (v : ℝ) (f : E2 → ℝ) (x : E2) : ℝ :=
  if 0 < v then ∫ y, (4 * Real.pi * v)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * v)) * f y else f x

/-- The integrand of (e.limit), L501–L502, without the factor `√2 Π_E`. -/
noncomputable def limitKernel (h : E2 → ℝ) (t : ℝ) (f : E2 → ℝ) (z : ℝ × E2) : ℝ :=
  (if z.1 ≤ t then planeHeat (t - z.1) f z.2 else 0) -
    (∫ x, f x) * (if z.1 ≤ 0 then planeHeat (-z.1) h z.2 else 0)

/-- `E` is uniform on the sphere and `W` is a standard `ℝ^n`-valued white noise on `ℝ × ℝ²` independent of
`E` (L496–L497). `W a` is the integral of a square integrable `a`. The law is given by the characteristic
functional, tested also against functions of `E`. -/
structure IsLimitData {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) : Prop where
  /-- `E` is a random variable -/
  measurable_dir : Measurable E
  /-- `E` is uniform on the sphere -/
  uniform : P.map E = (sphUnif n).map Subtype.val
  /-- each integral is a random variable -/
  measurable_noise : ∀ a, MemLp a 2 (volume : Measure (ℝ × E2)) → Measurable (W a)
  /-- Gaussian with covariance `∫ a b` in each coordinate, independent of `E` -/
  charFun : ∀ (m : ℕ) (a : Fin m → ℝ × E2 → ℝ) (ξ : Fin m → Amb n) (φ : Amb n → ℂ),
    (∀ j, MemLp (a j) 2 (volume : Measure (ℝ × E2))) → Measurable φ → (∃ C, ∀ z, ‖φ z‖ ≤ C) →
    ∫ o, φ (E o) * Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P =
      (∫ o, φ (E o) ∂P) *
        Complex.exp ((-(1 / 2) * ∑ j, ∑ k, inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z : ℝ) : ℂ)

/-- `𝒵_t(f) = √2 Π_E W(limitKernel h t f)`, (e.limit), L499–L503. -/
noncomputable def limitField {Ω : Type*} (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n) (h : E2 → ℝ) (t : ℝ)
    (f : E2 → ℝ) (o : Ω) : Amb n :=
  √2 • (W (limitKernel h t f) o - inner ℝ (E o) (W (limitKernel h t f) o) • E o)

/-- The Sobolev space `H^{-ε}(ℝ²; ℂ^n)`. -/
abbrev HNeg (n : ℕ) (ε : ℝ) : Type := BesselPotentialSpace E2 (EuclideanSpace ℂ (Fin n)) (-ε) 2

/-- Paths `C([0,T₀], H^{-ε}(ℝ²; ℂ^n))` with the supremum norm. -/
abbrev PathSpace (n : ℕ) (ε T₀ : ℝ) : Type := C(Set.Icc (0 : ℝ) T₀, HNeg n ε)

/-- A real vector as a complex one. -/
noncomputable def toC (v : Amb n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i => (v i : ℂ)

/-- `y` is the path of the distributions `χ U_t`, for a locally bounded field `U`. -/
def IsCutoffPath {ε T₀ : ℝ} (χ : E2 → ℝ) (U : ℝ → E2 → Amb n) (y : PathSpace n ε T₀) : Prop :=
  ∀ (t : Set.Icc (0 : ℝ) T₀) (g : 𝓢(E2, ℂ)), (y t).toDistr g = ∫ x, (g x * (χ x : ℂ)) • toC (U t x)

/-- `Y` is a version with continuous paths of the distributions `χ 𝒵_t`. -/
def IsLimitPath {ε T₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (h χ : E2 → ℝ) (Y : Ω → PathSpace n ε T₀) : Prop :=
  ∀ (t : Set.Icc (0 : ℝ) T₀) (g : 𝓢(E2, ℂ)), ∀ᵐ o ∂P,
    (Y o t).toDistr g = toC (limitField E W h t (fun x => (g x).re * χ x) o) +
      Complex.I • toC (limitField E W h t (fun x => (g x).im * χ x) o)

/-! ### Rates -/

/-- `W₂(μ, ν) ≤ c` for joint laws of a direction and a path (L504–L507): a coupling whose cost, squared distance
of the directions plus squared distance of the paths, has mean at most `c²`. Existence of the coupling is as
strong as the bound for the infimum up to a factor in `c`. The cost is bounded by a measurable function, so that
the statement does not depend on its measurability. -/
def CoupledWithin {A S : Type*} [PseudoEMetricSpace A] [MeasurableSpace A] [PseudoEMetricSpace S]
    [MeasurableSpace S] (μ ν : Measure (A × S)) (c : ℝ) : Prop :=
  ∃ (π : Measure ((A × S) × (A × S))) (D : (A × S) × (A × S) → ENNReal),
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧ Measurable D ∧
    (∀ᵐ p ∂π, edist p.1.1 p.2.1 ^ 2 + edist p.1.2 p.2.2 ^ 2 ≤ D p) ∧ ∫⁻ p, D p ∂π ≤ ENNReal.ofReal (c ^ 2)

/-- Paths in `C([0,T₀], (ℝ^n)^k)`: the values at `k` test functions, with Euclidean norms (L8250–L8254). -/
abbrev ProfilePath (n k : ℕ) (T₀ : ℝ) : Type := C(Set.Icc (0 : ℝ) T₀, EuclideanSpace ℝ (Fin k × Fin n))

end SigmaModel
