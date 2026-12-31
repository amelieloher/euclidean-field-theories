module

public import Phi44.Defs.S7.Torus

/-!
# The block average and the Gaussian reference (paper, Section 7.1, lines 586–611 and 718–727)

Levels and sides. The number `b ≥ 3` is odd and `ℓ_m = b^m`. A level `m` of a torus is given by its side `N` (the torus of
side `L` at level `m` has side `N = L/ℓ_m`); its level `0` then has side `b^m * N`, and its level `i ≤ m` side
`b^(m-i) * N`. A matrix of the reference at level `m` is a function of `(b, m, N)`. The "primed" objects of the paper (line 727:
level `m - 1` of the torus of side `L/b`, at the same `ν` and `t`) are the same functions at `(b, m - 1, N)`.

* `inBlock b y x`: `|x - b y|_∞ < b/2`, the block `□_y` of a site `y` at the next level (line 280, 1015).
* `blockAvg s N`: `(T_s φ)(y) = s⁻³ ∑_{|x - s y|_∞ < s/2} φ(x)`, the block average over blocks of side `s` times `s`; `T = T_b`
  (lines 280, 588) and `T^m = T_{b^m}`, as `b` is odd and the blocks nest (line 641).
* `tau b m = τ_m = ∑_{h<m} b^{-2h}` (line 598).
* `refEnergy b m N ν t = ν(-Δ)B⁻¹ + t ℓ_m⁻²` on the torus of side `b^m N`, the energy matrix of `φ_0` (line 592).
* `refCov b m N ν t = C_m(ν, t) = T^m (refEnergy)⁻¹ T^m* + τ_m I`, the covariance of `φ_m` in the Gaussian chain in which `φ_0`
  has the energy matrix `refEnergy` and `φ_{j+1} = Tφ_j + ξ_{j+1}` with independent standard Gaussian noises (line 592). The
  formula is the paper's (lines 643, 645): `φ_m = T^m φ_0 + ∑_j T^{m-j} ξ_j` and `T^h T^h* = b^{-2h} I`.
* `refGamma b m N' ν t = Γ_m = (C_m⁻¹ + T*T)⁻¹` and `refJ = J_m = Γ_m T*`, at level `m` of side `b N'` (`m < M`; line 608).
* `condMean b i m N ν t = J_{i,m}`, the mean of `φ_i` given `φ_m` (line 608) in the chain whose mass at level `m` is `t` (so the
  mass at level `j` is `b^{2(j-m)} t`, line 608): `J_{i,m} = Cov(φ_i) T^{(m-i)*} C_m⁻¹ = C_i(ν, b^{2(i-m)}t) T^{(m-i)*} C_m⁻¹`, the
  formula of the proof (line 675) and the Gaussian conditional mean `Cov(φ_i, φ_m) Cov(φ_m)⁻¹`.
* `quarticProfile b m N ν t = P_m` (line 720) and `norm4 ϱ' F` the norm `e.norm4` (line 724).
* `aliasMomentum`, `aliasFactor`, `aliasF`, `aliasA`: `p_k`, the factor of `f_k`, `f_k` and `A_k` of line 596.

Inverses are `Matrix.inv`, the inverse of a nonsingular matrix (`0` otherwise); `Background/ReferenceInvertible` states that the
matrices inverted here are positive definite for `ν > 0`, `t > 0`.
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- The site `x` of the torus of side `s N` lies in the block `□_y = {x : |x - s y|_∞ < s/2}` of the site `y` of the torus of
side `N` (paper lines 280, 1015). -/
def inBlock {N : ℕ} (s : ℕ) (y : TorusSite N) (x : TorusSite (s * N)) : Prop :=
  ((torusDistInf x (scaleSite s y) : ℕ) : ℝ) < (s : ℝ) / 2

noncomputable instance {N : ℕ} (s : ℕ) (y : TorusSite N) (x : TorusSite (s * N)) :
    Decidable (inBlock s y x) := by
  unfold inBlock; infer_instance

/-- The block average over blocks of side `s` times `s`: `(T_s φ)(y) = s⁻³ ∑_{|x - s y|_∞ < s/2} φ(x)`, a matrix from the
torus of side `s N` to the torus of side `N` (paper line 280; `T = blockAvg b N`, line 588; `T^m = blockAvg (b^m) N`). -/
noncomputable def blockAvg (s N : ℕ) : Matrix (TorusSite N) (TorusSite (s * N)) ℝ :=
  Matrix.of fun y x => if inBlock s y x then ((s : ℝ) ^ 3)⁻¹ else 0

/-- `τ_m = ∑_{h<m} b^{-2h}` (paper line 598). -/
noncomputable def tau (b m : ℕ) : ℝ := ∑ h ∈ Finset.range m, (((b : ℝ) ^ 2)⁻¹) ^ h

variable (b : ℕ) [NeZero b]

/-- The energy matrix `ν(-Δ)B⁻¹ + t ℓ_m⁻²` of `φ_0` on the torus of side `b^m N` (level `0` of the torus whose level `m` has
side `N`), for the stiffness `ν` and the mass `t` at level `m` (paper line 592). -/
noncomputable def refEnergy (m N : ℕ) [NeZero N] (ν t : ℝ) :
    Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ :=
  ν • (-laplacian (b ^ m * N) * (smoothing (b ^ m * N))⁻¹) + (t / ((b : ℝ) ^ m) ^ 2) • 1

/-- The covariance `C_m(ν, t)` of `φ_m` in the Gaussian chain, on the torus of side `N` at level `m`:
`C_m = T^m C_0 T^m* + τ_m I` with `C_0` the inverse of `refEnergy` (paper lines 592, 645). -/
noncomputable def refCov (m N : ℕ) [NeZero N] (ν t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  blockAvg (b ^ m) N * (refEnergy b m N ν t)⁻¹ * (blockAvg (b ^ m) N)ᵀ + tau b m • 1

/-- `Γ_m = (C_m⁻¹ + T*T)⁻¹`, the covariance of `φ_m` given `φ_{m+1}`, at level `m < M`, whose torus has side `b N'`
(paper line 608). -/
noncomputable def refGamma (m N' : ℕ) [NeZero N'] (ν t : ℝ) : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ :=
  ((refCov b m (b * N') ν t)⁻¹ + (blockAvg b N')ᵀ * blockAvg b N')⁻¹

/-- `J_m = Γ_m T*`: the mean of `φ_m` given `φ_{m+1} = φ'` is `J_m φ'` (paper line 608). -/
noncomputable def refJ (m N' : ℕ) [NeZero N'] (ν t : ℝ) : Matrix (TorusSite (b * N')) (TorusSite N') ℝ :=
  refGamma b m N' ν t * (blockAvg b N')ᵀ

/-- `J_{i,m}`: the mean of `φ_i` given `φ_m = φ'` is `J_{i,m} φ'`, in the chain whose mass at level `m` is `t`
(paper line 608); `J_{i,m} = C_i(ν, b^{2(i-m)} t) T^{(m-i)*} C_m(ν, t)⁻¹` (line 675). For `i ≤ m`; the level `i` has side
`b^(m-i) N`. -/
noncomputable def condMean (i m N : ℕ) [NeZero N] (ν t : ℝ) :
    Matrix (TorusSite (b ^ (m - i) * N)) (TorusSite N) ℝ :=
  refCov b i (b ^ (m - i) * N) ν (t / ((b : ℝ) ^ (m - i)) ^ 2) * (blockAvg (b ^ (m - i)) N)ᵀ * (refCov b m N ν t)⁻¹

/-- The quartic profile `P_m(y_1, …, y_4) = ∑_x ∏_i J_{0,m}(x, y_i)` (paper line 720). -/
noncomputable def quarticProfile (m N : ℕ) [NeZero N] (ν t : ℝ) (ys : Fin 4 → TorusSite N) : ℝ :=
  ∑ x, ∏ i, condMean b 0 m N ν t x (ys i)

/-- The norm `e.norm4` of a tensor with four indices (paper line 724):
`‖F‖ = max_{x_1} ∑_{x_2,x_3,x_4} e^{ϱ'(|x_1-x_2| + |x_1-x_3| + |x_1-x_4|)/4} |F(x_1,x_2,x_3,x_4)|`. -/
noncomputable def norm4 {N : ℕ} [NeZero N] (ϱ' : ℝ) (F : (Fin 4 → TorusSite N) → ℝ) : ℝ :=
  ⨆ x₁ : TorusSite N, ∑ x₂, ∑ x₃, ∑ x₄,
    Real.exp (ϱ' * (torusDist x₁ x₂ + torusDist x₁ x₃ + torusDist x₁ x₄) / 4) * |F ![x₁, x₂, x₃, x₄]|

/-! ### The symbols (paper line 596) -/

/-- The momentum `q = 2π j / N` of the torus of side `N` with index `j` (coordinates in `[0, 2π)`). -/
noncomputable def torusMomentum {N : ℕ} (j : TorusSite N) : Fin 4 → ℝ := fun k => 2 * Real.pi * ((j k).val : ℝ) / N

/-- The phase `q·y` of the plane wave `e^{i q·y}` of momentum `q = 2π j/N` at the site `y`, modulo `2π`. -/
noncomputable def wavePhase {N : ℕ} (j y : TorusSite N) : ℝ := 2 * Real.pi * (∑ k, ((j k).val * (y k).val : ℕ) : ℝ) / N

/-- `p_k = (q + 2πk)/ℓ` for an alias index `k ∈ {0, …, ℓ - 1}⁴` (paper line 596, `ℓ = ℓ_m`). -/
noncomputable def aliasMomentum (ℓ : ℕ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin ℓ) : Fin 4 → ℝ :=
  fun j => (q j + 2 * Real.pi * (k j : ℕ)) / ℓ

/-- One factor `sin(ℓ p/2)/(ℓ sin(p/2))` of `f_k` (paper line 596), extended continuously to the zeros `p ∈ 2πℤ` of the
denominator by its limit `cos(ℓp/2)/cos(p/2) = (-1)^{n(ℓ-1)}` at `p = 2πn` (L'Hôpital); in particular it is `1` at `p = 0`, as
the paper says (line 598), and `1` on all of `2πℤ` for odd `ℓ`. For odd `ℓ` the function is `ℓ⁻¹ ∑_{|j| ≤ (ℓ-1)/2} cos(jp)`,
`2π`-periodic and entire, the factor that the paper uses at real momenta outside `[0, 2π)` (lines 1706, 2618). -/
noncomputable def aliasFactor (ℓ : ℕ) (p : ℝ) : ℝ :=
  if Real.sin (p / 2) = 0 then Real.cos (ℓ * p / 2) / Real.cos (p / 2)
  else Real.sin (ℓ * p / 2) / (ℓ * Real.sin (p / 2))

/-- `f_k(q) = ∏_j sin(ℓ_m p_{k,j}/2)/(ℓ_m sin(p_{k,j}/2))` (paper line 596, `ℓ = ℓ_m`). -/
noncomputable def aliasF (ℓ : ℕ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin ℓ) : ℝ :=
  ∏ j, aliasFactor ℓ (aliasMomentum ℓ q k j)

/-- `A_k(q) = ν ℓ_m² ω(p_k)/B̂(p_k) + t` with `B̂(p) = 1 - ω(p)/64` (paper lines 592, 596, `ℓ = ℓ_m`). -/
noncomputable def aliasA (ℓ : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin ℓ) : ℝ :=
  ν * (ℓ : ℝ) ^ 2 * omegaSymbol (aliasMomentum ℓ q k) / (1 - omegaSymbol (aliasMomentum ℓ q k) / 64) + t

end Phi44
