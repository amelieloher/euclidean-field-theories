module

public import Phi44Eps.Defs.S7.Constants
public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Defs.S16.Sizes
public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Section 19: one block of lengths (paper, lines 8083–8112, 8152–8184, 8203–8207, 8234–8240, 8311–8316, 8350–8360)

**The data.** `UpperBlock` bundles `ε, g, λ`, the side `N` of the torus and the lengths `r < R` of a block. The paper's `D_{r,R}`, `ρ`, `K`, `G_r(k)`, `𝒮`, `y_r`, `𝒬`, `𝒬₂`, the weight `w` and the norm `‖·‖_h` are functions of these data;
so all statements of the section speak about the same objects. Fields and vectors are functions on the torus, and operators are matrices indexed by its sites. The laws are the literal ones of the core and of Section 9:
`B.law k` is `E_{r,k}`, `B.lawR h` is `E_{R,h}`, and `B.obs h` is the law of the observation `h_r` given `h_R = h`.

**The transport.** `B.IsTransport h J` says that the matrices `J k` are the paper's `𝒥`, that is, `J k *ᵥ v = 𝒥v(k)`: it lists the properties that Lemma 19.3 asserts. No transport is chosen (rule P): Lemma 19.3 says that there is
one, and the later statements hold for every one. The equation e.upper.resolvent, with the generator `𝓛_h` of the diffusion e.upper.diffusion, is read in `L²` of the law of `h_r`, with the resolvent `(1 - 𝓛_h)⁻¹ = diffusionResolvent b (B.obs h) 1`
of the closed form; `bᵀ b = D_{r,R}` is the mobility.

**The order of the constants** (`ForUpperConstants`): `C_w`, then the constants of the good tori, then the absolute constants `C` and `c` of a statement of this section, then `δ`, `g_w`, `R_*`, then `ε_*`, then `ε`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Phi44Eps

/-- The data of a block `[r,R]` (line 8090): `ε`, the coupling `g`, the mass `λ`, the side `N` of the torus, and the two lengths. The conditions on these data are in `UpperBlock.Setting`. -/
structure UpperBlock where
  /-- The parameter `ε`; `α = (3 + ε)/2`. -/
  ε : ℝ
  /-- The coupling. -/
  g : ℝ≥0∞
  /-- The mass `λ`. -/
  lam : ℝ
  /-- The side of the torus. -/
  N : ℕ
  [neZero : NeZero N]
  /-- The smaller length. -/
  r : ℝ
  /-- The larger length. -/
  R : ℝ

attribute [instance] UpperBlock.neZero

namespace UpperBlock

variable (B : UpperBlock)

/-- A field or a vector on the torus of the block. -/
abbrev Fld : Type := TorusField B.N

/-- A matrix indexed by the sites of the torus of the block. -/
abbrev Mat : Type := Matrix (TorusSite B.N) (TorusSite B.N) ℝ

/-! ### The kernels -/

/-- The exponent `α`. -/
def α : ℝ := alphaExp B.ε

/-- `K = log(R/r)`, the number of e-folds of the block (line 8090). -/
def K : ℝ := Real.log (B.R / B.r)

/-- `d_r`. -/
def d : ℝ := cutMass B.ε B.r

/-- `d_R`. -/
def dR : ℝ := cutMass B.ε B.R

/-- `ρ = d_R/d_r` (e.upper.D, line 8092). -/
def ρ : ℝ := B.dR / B.d

/-- `D_{r,R} = D_r - D_R` (e.upper.D). -/
def D : B.Mat := torusWindowMatrix B.N B.ε B.r (.ofReal B.R)

/-- The law `E_{r,k}` of the field with the cutoff `r` and the source `k`. -/
def law (k : B.Fld) : Measure B.Fld := torusCutLaw B.N B.ε B.g B.lam B.r k

/-- The law `E_{R,h}` of the field with the cutoff `R` and the source `h`. -/
def lawR (h : B.Fld) : Measure B.Fld := torusCutLaw B.N B.ε B.g B.lam B.R h

/-- The covariance `G_r(k)` of the field at the length `r` and the source `k`; `G_r = G_r(0)`. -/
def G (k : B.Fld) : B.Mat := Matrix.of (fieldCov (B.law k))

/-- The covariance `G_R(h)`. -/
def GR (h : B.Fld) : B.Mat := Matrix.of (fieldCov (B.lawR h))

/-- `y_r = d_r χ_r = d_r ∑ₓ G_r(x)`, "formed with the covariance of the torus" (line 8088). -/
def y : ℝ := B.d * ∑ x, B.G 0 0 x

/-- `𝒮 = 1 - D_{r,R} G_r` (line 8109). -/
def S : B.Mat := 1 - B.D * B.G 0

/-- The law of the observation `h_r` given `h_R = h`; its density is e.upper.density (line 8099, by Lemma 9.7(i)). -/
def obs (h : B.Fld) : Measure B.Fld := torusObsLaw B.N B.ε B.g B.lam B.r (.ofReal B.R) h

/-! ### The transport -/

/-- **The transport over a block** (Lemma 19.3, lines 8113–8126): the matrices `J k` are the paper's `𝒥`, with `𝒥v(k) = J k *ᵥ v`, for the source `h`.
* `continuous`, `nonneg`, `le`: `0 ≤ J k ≤ 𝒮⁻¹` for every entry, "with `|𝒥v| ≤ 𝒮⁻¹|v|` at every site" (`IsTransport.abs_le`).
* `integrable`, `transport`: e.upper.transport, for every `F` of class `C¹` which grows, with its gradient, at most polynomially.
* `resolvent`: e.upper.resolvent, `(1 - 𝓛_h) 𝒥v = v + D_{r,R} G_r(·) 𝒥v`, in the form `𝒥v = (1 - 𝓛_h)⁻¹ (v + D_{r,R} G_r(·) 𝒥v)` in `L²` of the law of `h_r` given `h_R = h`, for each component. -/
structure IsTransport (h : B.Fld) (J : B.Fld → B.Mat) : Prop where
  continuous : Continuous J
  nonneg : ∀ k x y, 0 ≤ J k x y
  le : ∀ k x y, J k x y ≤ B.S⁻¹ x y
  integrable : ∀ (v : B.Fld) (F : B.Fld → ℝ), IsPolyC1 F → Integrable (fun k => cov[fieldPairing (J k *ᵥ v), F; B.law k]) (B.obs h)
  transport : ∀ (v : B.Fld) (F : B.Fld → ℝ), IsPolyC1 F → cov[fieldPairing v, F; B.lawR h] = ∫ k, cov[fieldPairing (J k *ᵥ v), F; B.law k] ∂B.obs h
  resolvent : ∀ b : B.Mat, bᵀ * b = B.D → ∀ (v : B.Fld) (x : TorusSite B.N),
    ∃ (h₁ : MemLp (fun k => (J k *ᵥ v) x) 2 (B.obs h)) (h₂ : MemLp (fun k => v x + ((B.D * B.G k * J k) *ᵥ v) x) 2 (B.obs h)),
      h₁.toLp = diffusionResolvent b (B.obs h) 1 h₂.toLp

/-- `u = d_R G_R(h) v` (e.upper.uv, line 8155). -/
def u (h v : B.Fld) : B.Fld := B.dR • (B.GR h *ᵥ v)

/-- `v' = ρ 𝒥v(h_r)` as a function of `h_r = k` (e.upper.uv). -/
def v' (J : B.Fld → B.Mat) (v k : B.Fld) : B.Fld := B.ρ • (J k *ᵥ v)

/-- `u' = d_r G_r(h_r) v'` as a function of `h_r = k` (e.upper.uv). -/
def u' (J : B.Fld → B.Mat) (v k : B.Fld) : B.Fld := B.d • (B.G k *ᵥ B.v' J v k)

/-! ### The norm with weights -/

/-- `w(x) = 1 + |h|_{R,x}` (e.upper.weight, line 8183). -/
def w (h : B.Fld) (x : TorusSite B.N) : ℝ := 1 + torusSourceAmplitude B.N B.ε B.R x h

/-- `1 + |k|_{r,x}`, the weight at the length `r`. -/
def wr (k : B.Fld) (x : TorusSite B.N) : ℝ := 1 + torusSourceAmplitude B.N B.ε B.r x k

/-- `‖f‖_h² = ∑ₓ w(x)⁴⁰ f(x)²` (e.upper.weight). -/
def normSq (h f : B.Fld) : ℝ := ∑ x, B.w h x ^ 40 * f x ^ 2

/-! ### The expansion of the covariance at a source -/

/-- The kernel `V₂` of the torus at the length `r` and zero source: minus the fourth cumulant. -/
def V₂ (x : Fin 4 → TorusSite B.N) : ℝ := signedCumulant (B.law 0) x

/-- `𝒬(k) = d_r (G_r - G_r(k))` (e.upper.Q, line 8206). -/
def Q (k : B.Fld) : B.Mat := B.d • (B.G 0 - B.G k)

/-- `𝒬₂(k)(x,y) = (d_r/2) ∑_{z,z'} V₂(x,y,z,z') k(z) k(z')` (e.upper.Q). -/
def Q₂ (k : B.Fld) : B.Mat := fun x y => B.d / 2 * ∑ z, ∑ z', B.V₂ ![x, y, z, z'] * k z * k z'

/-! ### Symbols -/

/-- The momentum `2π k/N` of the torus, in the cube `[-π,π)³`. (`torusMomentum k` of the core is the same modulo `2π`, in `[0,2π)³`; here the length `|p|` matters.) -/
def mom (k : TorusSite B.N) : Space := (2 * Real.pi / B.N) • siteToSpace (torusRep k)

/-- `s(p) = 1 - (c_α/d_r) ∫_{r²}^{R²} e^{-t ω(p)^{2/α}} t^{-1-α/2} dt` for `p ∈ [-π,π]³` (line 8238); `1 - s(p)` is the symbol of `D_{r,R}/d_r`. -/
def s (p : Space) : ℝ :=
  1 - subordConst B.ε / B.d * ∫ t in (B.r ^ 2)..(B.R ^ 2), Real.exp (-t * latticeSymbol B.ε p ^ (2 / B.α)) * t ^ (-1 - B.α / 2)

/-- `σ(p) = ∑ₓ 𝒮(x) cos(p·x)`, the symbol of `𝒮` (line 8234), for the momentum `p = mom k` of the torus. The kernel of `𝒮` is even. -/
def σ (k : TorusSite B.N) : ℝ := ∑ x, B.S x 0 * Real.cos (momentumDot (B.mom k) (torusRep x))

/-! ### The Gaussian comparison field -/

/-- `v̄ = ρ 𝒮⁻¹ v` (e.upper.bar, line 8314). -/
def vbar (v : B.Fld) : B.Fld := B.ρ • (B.S⁻¹ *ᵥ v)

/-- `h̄ = 𝒮⁻¹ h` (e.upper.bar). -/
def hbar (h : B.Fld) : B.Fld := B.S⁻¹ *ᵥ h

/-- The law of `k̃(t)` for every `t`: the centred Gaussian law with the covariance `D_{r,R} 𝒮⁻¹` (e.upper.eta with `t = t'`). -/
def gauss : Measure B.Fld := centredGaussian (B.D * B.S⁻¹)

/-- `Y(t)` of e.upper.Psi (line 8359) as a function of `k̃(t) = q`: `𝒬₂(h̄ + q) v̄` minus its mean. -/
def Y (h v q : B.Fld) : B.Fld := fun x =>
  (B.Q₂ (B.hbar h + q) *ᵥ B.vbar v) x - ∫ q', (B.Q₂ (B.hbar h + q') *ᵥ B.vbar v) x ∂B.gauss

/-- `E[Y(t) | k̃(0) = q]`. Given `k̃(0)`, the field `k̃(t)` is Gaussian with the mean `e^{-t𝒮} k̃(0)` (line 8449) and a covariance that does not depend on `k̃(0)`. So for the polynomial `𝒬₂` of degree two this conditional mean is
`𝒬₂(h̄ + e^{-t𝒮}q) v̄` minus its mean. The last clause of Lemma 19.6 (`GaussianReduction.Stmt`) says that this is the conditional mean of e.upper.Psi. -/
def Ymean (h v : B.Fld) (t : ℝ) (q : B.Fld) : B.Fld := fun x =>
  (B.Q₂ (B.hbar h + NormedSpace.exp (-t • B.S) *ᵥ q) *ᵥ B.vbar v) x -
    ∫ q', (B.Q₂ (B.hbar h + NormedSpace.exp (-t • B.S) *ᵥ q') *ᵥ B.vbar v) x ∂B.gauss

/-- `Ψ = Y(0) + (1 - 𝒮) ∫₀^∞ e^{-t𝒮} E[Y(t) | k̃(0)] dt` (e.upper.Psi, line 8359), as a function of `k̃(0) = q`. -/
def Ψ (h v q : B.Fld) : B.Fld :=
  B.Y h v q + (1 - B.S) *ᵥ ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t q

/-! ### The conditions on a block -/

/-- The setting of Section 19 (lines 8085–8090 and 8176): `0 < g < ∞`, the torus with the mass `λ > λ_c` is good up to `R`, `R_g ≤ r < R`, and `1 ≤ K ≤ (1/16) log(1/ε)`.

The paper's torus is good up to a length `R₀ ≥ R`, which implies this (`IsGoodUpTo.mono`), and has `λ < λ_c + 1`, which only the proof of Proposition 19.1 uses. `0 < g`, `λ > λ_c` and `R ≤ N` are parts of `IsGoodUpTo`. -/
structure Setting (T : GoodTorusConstants) (Rstar : ℝ) : Prop where
  coupling_lt_top : B.g < ⊤
  good : IsGoodUpTo T Rstar B.ε B.g B.lam B.N B.R
  late : lateLength Rstar B.ε B.g ≤ B.r
  pos : 0 < B.r
  lt : B.r < B.R
  one_le : 1 ≤ B.K
  le_log : B.K ≤ 1 / 16 * Real.log (1 / B.ε)

/-! ### Checks -/

variable {B}

/-- "`|𝒥v| ≤ 𝒮⁻¹|v|` at every site" (Lemma 19.3, line 8117). -/
theorem IsTransport.abs_le {h : B.Fld} {J : B.Fld → B.Mat} (hJ : B.IsTransport h J) (v k : B.Fld) (x : TorusSite B.N) :
    |(J k *ᵥ v) x| ≤ (B.S⁻¹ *ᵥ fun z => |v z|) x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (hJ.nonneg k x z)]
  exact mul_le_mul_of_nonneg_right (hJ.le k x z) (abs_nonneg _)

/-- `ρ = e^{-αK}` (e.upper.D). -/
theorem rho_eq (h0 : 0 < B.r) (h1 : 0 < B.R) (hG : Real.Gamma (1 - alphaExp B.ε / 2) ≠ 0) : B.ρ = Real.exp (-(B.α * B.K)) := by
  have h2 : B.r ^ (-alphaExp B.ε) ≠ 0 := (Real.rpow_pos_of_pos h0 _).ne'
  have h3 : B.ρ = B.R ^ (-alphaExp B.ε) / B.r ^ (-alphaExp B.ε) := by
    simp only [ρ, dR, d, cutMass]
    exact div_div_div_cancel_right₀ hG _ _
  rw [h3, ← Real.div_rpow h1.le h0.le, Real.rpow_def_of_pos (div_pos h1 h0), K, α]
  congr 1
  ring

end UpperBlock

/-! ### The order of the constants -/

/-- The order of the constants in the statements of Section 19: `P T Rstar C c ε` holds for all large `C_w`, for all constants `T` of good tori, with positive numbers `C` and `c` that are chosen before `δ`, `g_w`, `R_*` and `ε_*`, and for all
`0 < ε < ε_*`. So `C` and `c` are absolute constants, once `C_w` and the constants of Theorem 15.3 are fixed. `ε_* < 1`, so `log(1/ε) > 0`. -/
def ForUpperConstants (P : (T : GoodTorusConstants) → (Rstar C c ε : ℝ) → Prop) : Prop :=
  ∀ᶠ Cw in atTop, ∀ T : GoodTorusConstants, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
    ForStaticConstants Cw fun A => ∃ εstar ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 εstar, P T A.Rstar C c ε

theorem ForUpperConstants.mono {P P' : (T : GoodTorusConstants) → (Rstar C c ε : ℝ) → Prop} (h : ForUpperConstants P)
    (hP : ∀ T Rstar C c ε, 0 < C → 0 < c → ε ∈ Set.Ioo (0 : ℝ) 1 → P T Rstar C c ε → P' T Rstar C c ε) : ForUpperConstants P' := by
  refine Eventually.mono h fun Cw h1 T => ?_
  obtain ⟨C, hC, c, hc, h2⟩ := h1 T
  refine ⟨C, hC, c, hc, h2.mono fun A _ h3 => ?_⟩
  obtain ⟨εs, hs, h4⟩ := h3
  exact ⟨εs, hs, fun ε he => hP _ _ _ _ _ hC hc ⟨he.1, he.2.trans hs.2⟩ (h4 ε he)⟩

/-- `P` holds for every block in the setting of Section 19 with the parameter `ε`. -/
def ForBlocks (T : GoodTorusConstants) (Rstar ε : ℝ) (P : UpperBlock → Prop) : Prop := ∀ B : UpperBlock, B.ε = ε → B.Setting T Rstar → P B

/-- `P` holds for every block in the setting of Section 19 with the parameter `ε`, if the side of the torus "is sufficiently large, depending on `ε`, `r` and `R`" (line 8189). The bound `n₀` does not depend on `g` and `λ`. -/
def ForLargeBlocks (T : GoodTorusConstants) (Rstar ε : ℝ) (P : UpperBlock → Prop) : Prop :=
  ∀ r R : ℝ, ∃ n₀ : ℕ, ForBlocks T Rstar ε fun B => B.r = r → B.R = R → n₀ ≤ B.N → P B

end Phi44Eps
