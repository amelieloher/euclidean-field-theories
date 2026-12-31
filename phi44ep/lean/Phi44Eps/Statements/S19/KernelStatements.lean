module

public import Phi44Eps.Defs.S19.Block

/-!
# Section 19: bounds at the lengths of a block, and Lemma 19.5 (paper, lines 8198–8312)

* `BlockBounds.partStatic`, `.partRow`, `.partSize`, `.partConv`: the unnumbered facts e.upper.static, e.upper.row, e.upper.size, e.upper.conv under the heading "Bounds at the lengths `r` and `R`". They are used in the proofs of 19.4 to 19.8.
* `BlockKernels.partSymbols`, `.partSums`, `.partMoments`: Lemma 19.5 (`l.upper.kernels`), parts (i), (ii), (iii).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-! ### Bounds at the lengths `r` and `R` -/

/-- **The static bounds** (e.upper.static, unnumbered fact, line 8201). Paper: "this gives on the torus `1 - Cε² ≤ y_r ≤ 1 + Cε` and `∑_{x₂,x₃,x₄} V₂(0,x₂,x₃,x₄) ≤ (1+Cε) (4π²/3) ε r^{-ε} χ_r⁴`."

Form. For every late length `ℓ` up to which the torus is good: the paper uses it for the lengths `r`, `R` and `R₀` (lines 8535, 8576). `y_ℓ = d_ℓ χ_ℓ` and `χ_ℓ = ∑ₓ G_ℓ(x)` are formed with the covariance of the torus. -/
def BlockBounds.partStatic.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ∀ (g : ℝ≥0∞) (lam : ℝ) (N : ℕ) [NeZero N] (ℓ : ℝ), g < ⊤ → lateLength Rstar ε g ≤ ℓ → IsGoodUpTo T Rstar ε g lam N ℓ →
    let χ : ℝ := ∑ x, fieldCov (torusCutLaw N ε g lam ℓ 0) 0 x
    1 - C * ε ^ 2 ≤ cutMass ε ℓ * χ ∧ cutMass ε ℓ * χ ≤ 1 + C * ε ∧
    ∑ x : Fin 3 → TorusSite N, signedCumulant (torusCutLaw N ε g lam ℓ 0) ![0, x 0, x 1, x 2] ≤ (1 + C * ε) * (4 * Real.pi ^ 2 / 3) * ε * ℓ ^ (-ε) * χ ^ 4

/-- **The matrices `𝒬` and `𝒬 - 𝒬₂`** (e.upper.row, unnumbered fact, line 8211). Paper: "The entries of `𝒬(k)` lie between zero and those of `d_r G_r`. For all `k, f : 𝕋_n → ℝ`, `|𝒬(k)f|² ≤ Cε² ∑_y (1+|k|_{r,y})¹⁶ f(y)²`,
`|(𝒬-𝒬₂)(k)f|² ≤ Cε⁴ ∑_y (1+|k|_{r,y})³² f(y)²`." -/
def BlockBounds.partRow.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ForBlocks T Rstar ε fun B => ∀ k : B.Fld,
    (∀ x y, 0 ≤ B.Q k x y ∧ B.Q k x y ≤ B.d * B.G 0 x y) ∧ ∀ f : B.Fld,
      sqNorm (B.Q k *ᵥ f) ≤ C * ε ^ 2 * ∑ y, B.wr k y ^ 16 * f y ^ 2 ∧
      sqNorm ((B.Q k - B.Q₂ k) *ᵥ f) ≤ C * ε ^ 4 * ∑ y, B.wr k y ^ 32 * f y ^ 2

/-- **The amplitude of `h_r` given `h_R = h`** (e.upper.size, unnumbered fact, line 8226). Paper: "`E[(1+|h_r|_{r,x})⁴⁰ | h_R = h] ≤ C (1 + (r/R)^{(3-α)/2} |h|_{R,x})⁴⁰ ≤ C w(x)⁴⁰`."

Form. The second inequality holds with the same `C`, since `r ≤ R` and `α < 3`, and is not repeated. The integral is asserted to converge. -/
def BlockBounds.partSize.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ForBlocks T Rstar ε fun B => ∀ (h : B.Fld) (x : TorusSite B.N),
    Integrable (fun k => B.wr k x ^ 40) (B.obs h) ∧
    ∫ k, B.wr k x ^ 40 ∂B.obs h ≤ C * (1 + (B.r / B.R) ^ ((3 - B.α) / 2) * torusSourceAmplitude B.N B.ε B.R x h) ^ 40

/-- **Convolutions in the norms with weights** (e.upper.conv, unnumbered fact, line 8231). Paper: "`w(x) ≤ w(y)(1+|x-y|/R)` by (e.src.shift). So Young's inequality shows that a convolution with a kernel `a` satisfies
`∑ₓ w(x)^m (∑_y a(x-y) f(y))² ≤ (∑ₓ |a(x)| (1+|x|/R)²⁰)² ∑ₓ w(x)^m f(x)²`, `0 ≤ m ≤ 40`."

Form. For natural `m`, as in all uses (`m = 0, 16, 40`), and for every length `R > 0`; no condition on the torus or on `ε` is needed. -/
def BlockBounds.partConv.Stmt : Prop :=
  ∀ B : UpperBlock, 0 < B.R → ∀ (h a f : B.Fld) (m : ℕ), m ≤ 40 →
    ∑ x, B.w h x ^ m * (∑ y, a (x - y) * f y) ^ 2 ≤ (∑ x, |a x| * (1 + torusNorm x / B.R) ^ 20) ^ 2 * ∑ x, B.w h x ^ m * f x ^ 2

/-! ### The kernels of a block -/

/-- **Lemma 19.5, Kernels of a block** (`l.upper.kernels`, line 8242), part (i). Paper: "Under the assumptions on `r` and `R` in Proposition 19.4, […] for all momenta `p`, `s(p) ≥ (ω(p)/d_r)(1 - C(r|p|)^{2-α})`, `s(p) ≥ c(ρ + min(1,r|p|)^α)`,
`1 - s(p) ≤ e^{-cr²|p|²}`, `σ(p) ≥ (1 - Cε/ρ) s(p)`, `σ(0) ≥ ρ/2`, `σ(0) ≤ σ(p) ≤ 1`." Line 8312: "By (e.upper.sigma) the number `(1-ρ) y_r = 1 - σ(0)` is less than one, so Lemma 19.3 applies."

Form.
* The bounds for `s` hold for all `p ∈ [-π,π]³`, where `s` is defined (line 8238); the proof of Lemma 19.7 uses them there (line 8500). Those for `σ` hold for the momenta of the torus.
* The three clauses in the middle say that `s` and `σ` are what they are called: `1 - s(p)` is the symbol of `D_{r,R}/d_r`, `s(0) = ρ` (line 8240), and `(1-ρ) y_r = 1 - σ(0)`.
* As the paper says at line 8189, "`n` sufficiently large" belongs to Proposition 19.4; it is not needed here. -/
def BlockKernels.partSymbols.Stmt : Prop :=
  ForUpperConstants fun T Rstar C c ε => ForBlocks T Rstar ε fun B =>
    (∀ p ∈ brillouinZone,
      latticeSymbol ε p / B.d * (1 - C * (B.r * ‖p‖) ^ (2 - B.α)) ≤ B.s p ∧
      c * (B.ρ + min 1 (B.r * ‖p‖) ^ B.α) ≤ B.s p ∧
      1 - B.s p ≤ Real.exp (-(c * B.r ^ 2 * ‖p‖ ^ 2))) ∧
    (∀ k, ∑ x, B.D x 0 * Real.cos (momentumDot (B.mom k) (torusRep x)) = B.d * (1 - B.s (B.mom k))) ∧
    B.s 0 = B.ρ ∧ (1 - B.ρ) * B.y = 1 - B.σ 0 ∧
    (∀ k, (1 - C * ε / B.ρ) * B.s (B.mom k) ≤ B.σ k ∧ B.σ 0 ≤ B.σ k ∧ B.σ k ≤ 1) ∧
    B.ρ / 2 ≤ B.σ 0

/-- **Lemma 19.5, Kernels of a block**, part (ii) (e.upper.sums, line 8255). Paper: "The sums over the momenta of the torus satisfy `(d_r/n³) ∑_p (1-s(p))/σ(p) ≤ C r^{-3-α}` and `(d_r/n³) ∑_p (1-s(p))/σ(p)³ ≤ C r^{-3-α} ρ^{3/α-3}`." -/
def BlockKernels.partSums.Stmt : Prop :=
  ForUpperConstants fun T Rstar C _ ε => ForBlocks T Rstar ε fun B =>
    B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ≤ C * B.r ^ (-3 - B.α) ∧
    B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ^ 3 ≤ C * B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3)

/-- **Lemma 19.5, Kernels of a block**, part (iii) (e.upper.mass, line 8260). Paper: "The kernels have exponential moments at the length `R`: `∑ₓ (D_{r,R}(x)/d_r) e^{c|x|/R} ≤ C` and `∑ₓ 𝒮⁻¹(x) e^{c|x|/R} ≤ C/ρ`."

Form. `𝒮` is invertible and the entries of `𝒮⁻¹` and `D_{r,R}` are nonnegative (lines 8095, 8111), so the sums are those of the absolute values. `|x|` is the distance to the origin on the torus. -/
def BlockKernels.partMoments.Stmt : Prop :=
  ForUpperConstants fun T Rstar C c ε => ForBlocks T Rstar ε fun B =>
    IsUnit B.S.det ∧ (∀ x y, 0 ≤ B.D x y ∧ 0 ≤ B.S⁻¹ x y) ∧
    ∑ x, B.D x 0 / B.d * Real.exp (c * torusNorm x / B.R) ≤ C ∧
    ∑ x, B.S⁻¹ x 0 * Real.exp (c * torusNorm x / B.R) ≤ C / B.ρ

end Phi44Eps
