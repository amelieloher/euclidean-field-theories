module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The block average as a kernel, its symbols, and the explicit functions of Statement 4.11

the working note for M1, Statement 4.6 (quoting sections/06-linear.tex:45-60) and Statement 4.11.

* The kernel `Tker` of the block average `T` on real fields (`Tker_act`: it acts on finitely
  supported fields as the Core's formula `Tmap`), its powers `Tpow j`, the Green kernel `G0kern` of
  `-Δ` given by its Fourier integral, and the kernel `Gkern m` of the covariance (e.gausscov).
* The symbol `T̂_j(k)` of (e.tj), written with the Dirichlet averages
  `ℓ⁻¹ Σ_{|n|≤(ℓ-1)/2} e^{inu}`, which are the removable extensions of
  `sin(ℓu/2)/(ℓ sin(u/2))` for odd `ℓ`; the conjugated symbol (e.conj) as a sum over the centred
  aliases.
* The entire functions `σ_{ℓ,z}`, `t_{j,z}`, `D_z`, the functions `Ĝ_m`, `Ĝ^s_m`, `Ĝ^r_m`, `𝒫_m`, `q`,
  `ȟ`, `ŵ_m(k_0)`, `M_m`, `den`, `Ǩ^Δ_m`, the right side of (e.kcheck), and the sets `𝒟_m`, `S_w`,
  `Ω_w`, `A_a`, `Δ_ϱ` of Statement 4.11. All are total; where the note divides, the definition
  multiplies by Lean's inverse (zero at zero) and the statement says where the denominator is
  nonzero.

The centred aliases of the scale `j` are the points of the Core's `centredCube (b^j)`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow

/-! ## The block average `T` on real fields and the covariance `G_m` -/

/-- The Core's formula `Tmap` for fields with values in any real vector space (the block average
`T` of part (iv) of Axiom a.average). -/
def TmapM {M : Type} [AddCommGroup M] [Module ℝ M] (b r : ℕ) (A : Field ℤ M) (e : Link ℤ) : M :=
  ((centredCube b).card : ℝ)⁻¹ ^ r •
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ j ∈ Finset.range b,
      A (coarseZ b e.1 + ∑ k, c k + (j : ℤ) • unit e.2, e.2)

theorem TmapM_eq_Tmap {N : ℕ} (b r : ℕ) (A : Field ℤ (Lie N)) : TmapM b r A = Tmap b r A := rfl

/-- The kernel of `T` on real fields: `T(f,e) = (T 1_e)_f`, so `(TA)_f = Σ_e T(f,e) A_e`. -/
def Tker (b r : ℕ) : Kern := fun f e => TmapM b r (unitField e) f

/-- The kernel acts on finitely supported real fields as the formula `T`. -/
theorem Tker_act (b r : ℕ) (A : Link ℤ →₀ ℝ) (f : Link ℤ) :
    ∑ e ∈ A.support, Tker b r f e * A e = TmapM b r (⇑A) f := by
  unfold Tker TmapM
  simp only [smul_eq_mul]
  conv_rhs => enter [2, 2, c, 2, j]; rw [finsupp_eq_sum_unitField A]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The transposed kernel `K*(e,f) = K(f,e)`. -/
def Kern.transpose (K : Kern) : Kern := fun e f => K f e

/-- The kernel of `T^j`: `T^0 = 1`, `T^{j+1} = T T^j`. -/
def Tpow (b r : ℕ) : ℕ → Kern
  | 0 => Kern.idK
  | j + 1 => (Tker b r).comp (Tpow b r j)

/-- The Green kernel of `-Δ` on `ℤ⁴`, acting on each component (note, Definition 4.1, quoting
sections/03-perturbative.tex:44): the kernel of the symbol `|h(k)|^{-2} 1`, an absolutely convergent
Fourier integral since `|h(k)|^{-2} ≤ C|k|^{-2}` is integrable on `[-π,π]⁴`. -/
def G0kern : Kern := covKernel fun k => ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)

/-- The kernel of `-Δ` acting on each component: `8δ(e,f) - Σ_i (δ(e + e_i, f) + δ(e - e_i, f))`, the
translates in the base point with the same direction; its symbol is `|h(k)|²` (note, Statement 4.10,
`G_0 = (-Δ)^{-1}`). -/
def laplacianKern : Kern := fun e f =>
  (if e = f then 8 else 0) - ∑ i : Dir,
    ((if (e.1 + unit i, e.2) = f then 1 else 0) + (if (e.1 - unit i, e.2) = f then 1 else 0))

/-- The kernel of the covariance (e.gausscov), `G_m = T^m G_0 (T^*)^m + Σ_{j<m} T^j (T^*)^j`. The
compositions are finite sums at each pair of links, since the rows of `T^j` are finitely supported. -/
def Gkern (b r m : ℕ) : Kern :=
  ((Tpow b r m).comp G0kern).comp (Tpow b r m).transpose +
    ∑ j ∈ Finset.range m, (Tpow b r j).comp (Tpow b r j).transpose

/-! ## The symbol `T̂_j` and the conjugated symbol (e.conj) -/

/-- `ℓ_j = b^j` as a complex number. -/
def ellC (b j : ℕ) : ℂ := ((b ^ j : ℕ) : ℂ)

/-- The Dirichlet average `ℓ⁻¹ Σ_{|n|≤(ℓ-1)/2} e^{inu}`; for odd `ℓ` it is the entire extension of
`sin(ℓu/2)/(ℓ sin(u/2))` (the geometric sum, note:856). -/
def dirichletAvg (ℓ : ℕ) (u : ℂ) : ℂ :=
  (ℓ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (-(((ℓ : ℤ) - 1) / 2)) (((ℓ : ℤ) - 1) / 2),
    Complex.exp (Complex.I * (n : ℂ) * u)

/-- `ŵ_j(k) = Π_α (sin(ℓ_j k_α/2)/(ℓ_j sin(k_α/2)))^r` of (e.tj), with the removable extension. -/
def whatJ (b r j : ℕ) (k : Dir → ℂ) : ℂ := ∏ α, dirichletAvg (b ^ j) (k α) ^ r

/-- The symbol `T̂_j(k)` of (e.tj): diagonal with entries `ŵ_j(k) Σ_{n<ℓ_j} e^{ink_i}`. -/
def That (b r j : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  diagonal fun i => whatJ b r j k * ∑ n ∈ Finset.range (b ^ j), Complex.exp (Complex.I * (n : ℂ) * k i)

/-- A real momentum as a complex one. -/
def realK (k : Dir → ℝ) : Dir → ℂ := fun i => (k i : ℂ)

/-- The fine momentum `k_z = (k + 2πz)/ℓ_j`. -/
def fineMom (b j : ℕ) (k : Dir → ℝ) (z : Pt ℤ) : Dir → ℝ :=
  fun α => (k α + 2 * Real.pi * z α) / (b ^ j : ℕ)

/-- The conjugated symbol (e.conj): `ℓ_j^{-4} Σ_z T̂_j(k_z) Ŷ(k_z) T̂_j(k_z)*`, the sum over the
centred aliases `z` (for real `k ∈ (-π,π)⁴` these are the `z` with `k_z ∈ (-π,π]⁴`, note:680). By
Statement 4.6 it is the symbol of `T^j Y (T^*)^j`. -/
def conjSymbol (b r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  (ellC b j)⁻¹ ^ 4 • ∑ z ∈ centredCube (b ^ j),
    That b r j (realK (fineMom b j k z)) * Y (fineMom b j k z) *
      (That b r j (realK (fineMom b j k z)))ᴴ

/-! ## The functions of Statement 4.11 -/

/-- `σ_{ℓ,z}(w) = (-1)^z ℓ⁻¹ Σ_{|n|≤(ℓ-1)/2} e^{in(w+2πz)/ℓ}`. -/
def sigmaA (ℓ : ℕ) (z : ℤ) (w : ℂ) : ℂ :=
  (-1 : ℂ) ^ z * dirichletAvg ℓ ((w + 2 * Real.pi * z) / ℓ)

/-- `t_{j,z}(k)`: diagonal with entries `ℓ_j^{-2} σ_{ℓ_j,z_i}(k_i)² Π_α σ_{ℓ_j,z_α}(k_α)^{2r}`. -/
def tjz (b r j : ℕ) (z : Pt ℤ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  diagonal fun i => (ellC b j)⁻¹ ^ 2 * sigmaA (b ^ j) (z i) (k i) ^ 2 *
    ∏ α, sigmaA (b ^ j) (z α) (k α) ^ (2 * r)

/-- `D_z(k) = Σ_i 4 sin²((k_i + 2πz_i)/(2ℓ_m))`. -/
def Dz (b m : ℕ) (z : Pt ℤ) (k : Dir → ℂ) : ℂ :=
  ∑ i, 4 * Complex.sin ((k i + 2 * Real.pi * z i) / (2 * ellC b m)) ^ 2

/-- `𝒟_m`: the `k ∈ ℂ⁴` with `D_z(k) ≠ 0` for every centred alias `z` of the scale `m`. -/
def InDm (b m : ℕ) (k : Dir → ℂ) : Prop := ∀ z ∈ centredCube (b ^ m), Dz b m z k ≠ 0

/-- `Ĝ_m(k) = Σ_{j<m} Σ_z t_{j,z}(k) + Σ_z t_{m,z}(k)/D_z(k)`, sums over the centred aliases. It is the
intended function on `𝒟_m` (elsewhere a division by zero gives Lean's `0`). -/
def Ghat (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  ∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ j), tjz b r j z k +
    ∑ z ∈ centredCube (b ^ m), (Dz b m z k)⁻¹ • tjz b r m z k

/-- `Ĝ^s_m = t_{m,0}/D_0`. -/
def Gsing (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ := (Dz b m 0 k)⁻¹ • tjz b r m 0 k

/-- `Ĝ^r_m = Ĝ_m - Ĝ^s_m`, written without the subtraction: the terms of the scales
`j < m` and the terms `t_{m,z}/D_z` with `z ≠ 0`, so that holomorphy and bounds need no cancellation
of two singular terms. `Greg_eq` gives `Ĝ_m - Ĝ^s_m`. -/
def Greg (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  ∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ j), tjz b r j z k +
    ∑ z ∈ (centredCube (b ^ m)).erase 0, (Dz b m z k)⁻¹ • tjz b r m z k

/-- `𝒫_m(k) = ℓ_m² D_0(k)`. -/
def Pm (b m : ℕ) (k : Dir → ℂ) : ℂ := ellC b m ^ 2 * Dz b m 0 k

/-- `q(k) = Σ_i k_i²`. -/
def qform (k : Dir → ℂ) : ℂ := ∑ i, k i ^ 2

/-- `ȟ_i(k) = 2 sin(k_i/2)`. -/
def hcheck (k : Dir → ℂ) : Dir → ℂ := fun i => 2 * Complex.sin (k i / 2)

/-- `ŵ_m(k_0) = Π_α σ_{ℓ_m,0}(k_α)^r`. -/
def what0 (b r m : ℕ) (k : Dir → ℂ) : ℂ := ∏ α, sigmaA (b ^ m) 0 (k α) ^ r

/-- `M_m = ℓ_m² t_{m,0} + 𝒫_m Ĝ^r_m`. -/
def Mmat (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  ellC b m ^ 2 • tjz b r m 0 k + Pm b m k • Greg b r m k

/-- `den = ŵ_m(k_0)^{-2} - ȟᵀ (ℓ_m² t_{m,0})⁻¹ Ĝ^r_m M_m⁻¹ ȟ`. -/
def denF (b r m : ℕ) (k : Dir → ℂ) : ℂ :=
  (what0 b r m k ^ 2)⁻¹ -
    hcheck k ⬝ᵥ (((ellC b m ^ 2 • tjz b r m 0 k)⁻¹ * Greg b r m k * (Mmat b r m k)⁻¹) *ᵥ hcheck k)

/-- `Ǩ^Δ_m = 𝒫_m M_m⁻¹ - M_m⁻¹ ȟ ȟᵀ M_m⁻¹ / den`. -/
def KDelta (b r m : ℕ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  Pm b m k • (Mmat b r m k)⁻¹ -
    (denF b r m k)⁻¹ • vecMulVec ((Mmat b r m k)⁻¹ *ᵥ hcheck k) (hcheck k ᵥ* (Mmat b r m k)⁻¹)

/-- The right side of (e.kcheck): `G⁻¹ - G⁻¹ ȟ ȟᵀ G⁻¹ / (ȟᵀ G⁻¹ ȟ)`. -/
def kcheckRHS (G : Matrix Dir Dir ℂ) (h : Dir → ℂ) : Matrix Dir Dir ℂ :=
  G⁻¹ - (h ⬝ᵥ (G⁻¹ *ᵥ h))⁻¹ • vecMulVec (G⁻¹ *ᵥ h) (h ᵥ* G⁻¹)

/-- `Y̌(k)_{ii'} = e^{-i(k_i - k_{i'})/2} Ŷ(k)_{ii'}` (note, Definition 4.1, quoting
sections/06-linear.tex:25). -/
def checkMat (Y : Matrix Dir Dir ℂ) (k : Dir → ℂ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => Complex.exp (-(Complex.I * (k i - k i') / 2)) * Y i i'

/-- The operator norm of a `4 × 4` complex matrix on `ℂ⁴` with the Euclidean norm (note, 4.11). -/
def opNorm (M : Matrix Dir Dir ℂ) : ℝ := ‖Matrix.toEuclideanCLM (n := Dir) (𝕜 := ℂ) M‖

/-- `S_w = {k : |Im k_α| < w for all α}`. -/
def stripS (w : ℝ) : Set (Dir → ℂ) := {k | ∀ α, |(k α).im| < w}

/-- `Ω_w = S_w ∩ {|Re k_α| < 3π/2 for all α}`. -/
def OmegaW (w : ℝ) : Set (Dir → ℂ) := stripS w ∩ {k | ∀ α, |(k α).re| < 3 * Real.pi / 2}

/-- `A_a = {k : max_α dist(Re k_α, 2πℤ) > a}`; the distance to the discrete set `2πℤ` is attained,
so it exceeds `a` exactly when every `|Re k_α - 2πn|` does. -/
def awayA (a : ℝ) : Set (Dir → ℂ) := {k | ∃ α, ∀ n : ℤ, a < |(k α).re - 2 * Real.pi * n|}

/-- `Δ_ϱ = {k : ‖k‖ < ϱ}`, with `‖k‖ = max_α |k_α|` (Mathlib's norm on `Dir → ℂ`). -/
def DeltaR (ρ : ℝ) : Set (Dir → ℂ) := {k | ‖k‖ < ρ}

/-! ## Characterisations at the scale `0` -/

/-- The origin is a centred alias. -/
theorem zero_mem_centredCube {b : ℕ} (hb : 1 ≤ b) : (0 : Pt ℤ) ∈ centredCube b := by
  unfold centredCube
  rw [Fintype.mem_piFinset]
  intro i
  have h : (0 : ℤ) ≤ ((b : ℤ) - 1) / 2 := Int.ediv_nonneg (by omega) (by norm_num)
  simp only [Pi.zero_apply, Finset.mem_Icc]
  omega

/-- `Ĝ^r_m = Ĝ_m - Ĝ^s_m`. -/
theorem Greg_eq (b r m : ℕ) (hb : 1 ≤ b) (k : Dir → ℂ) :
    Greg b r m k = Ghat b r m k - Gsing b r m k := by
  unfold Greg Ghat Gsing
  rw [← Finset.sum_erase_add _ _ (zero_mem_centredCube (Nat.one_le_pow _ _ hb))]
  abel

theorem centredCube_one : centredCube 1 = {0} := by
  unfold centredCube
  simp only [Nat.cast_one, sub_self, Int.zero_ediv, neg_zero, Finset.Icc_self]
  rw [Fintype.piFinset_singleton]
  rfl

theorem dirichletAvg_one (u : ℂ) : dirichletAvg 1 u = 1 := by
  simp [dirichletAvg]

theorem sigmaA_one (w : ℂ) : sigmaA 1 0 w = 1 := by
  simp [sigmaA, dirichletAvg]

/-- At the scale `0` the term `t_{0,0}` is the identity. -/
theorem tjz_zero (b r : ℕ) (k : Dir → ℂ) : tjz b r 0 0 k = 1 := by
  unfold tjz ellC
  simp only [pow_zero, Nat.cast_one, inv_one, one_pow, one_mul, Pi.zero_apply]
  have h : ∀ w, sigmaA 1 0 w = 1 := sigmaA_one
  simp [h]

/-- `Ĝ_0 = D_0⁻¹ · 1`, the symbol of the Green function `G_0` (at real `k`, `D_0(k) = |h(k)|²`). -/
theorem Ghat_zero (b r : ℕ) (k : Dir → ℂ) : Ghat b r 0 k = (Dz b 0 0 k)⁻¹ • (1 : Matrix Dir Dir ℂ) := by
  simp [Ghat, centredCube_one, tjz_zero]

end YMFlow
