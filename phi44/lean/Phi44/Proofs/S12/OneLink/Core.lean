module

public import Phi44.Proofs.S12.OneLink.Dy
public import Phi44.Proofs.S12.OneLink.First
import Mathlib.Tactic.Linarith

/-!
# The four bounds of one link from their ingredients (Lemma 12.1, paper lines 3903–3914)

`oneLink_core`: given the ingredients — the bound (e.inverse), the bounds of `∂³H` and of `H'' - C⁻¹`, the equation
`(C⁻¹ + T*T) J = T*` and the decay of the Gaussian link `J`, the growth of the exponential moments, and the joint smoothness of the link — the four
bounds of Lemma 12.1 hold with constants that do not depend on the coupling.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs

/-- Lowering the rate raises the growing bracket. -/
public theorem oneLink_env_anti {N : ℕ} [NeZero N] {r r' : ℝ} (hrr : r' ≤ r) {k : ℕ}
    (xs : Fin k → TorusSite N) (z : TorusField N) :
    envGrowth r (fun _ => 1) xs z ≤ envGrowth r' (fun _ => 1) xs z := by
  unfold envGrowth
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : Real.exp (-r * ∑ i, torusDist x (xs i)) ≤ Real.exp (-r' * ∑ i, torusDist x (xs i)) := by
    have : 0 ≤ ∑ i, torusDist x (xs i) := Finset.sum_nonneg fun i _ => coercive_dist_nonneg _ _
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : ∑ u, Real.exp (-r * torusDist x u + |z u|) ≤ ∑ u, Real.exp (-r' * torusDist x u + |z u|) :=
    Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr (by nlinarith [coercive_dist_nonneg x u])
  have h3 : 0 ≤ ∑ u, Real.exp (-r * torusDist x u + |z u|) := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  simp only [one_mul]
  exact mul_le_mul h1 h2 h3 (Real.exp_nonneg _)

/-- A directional derivative is at most the norm of the derivative. -/
theorem oneLink_dir_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ) (p v : E) {K : ℝ}
    (hv : ‖v‖ ≤ 1) (hK : ‖fderiv ℝ F p‖ ≤ K) : |fderiv ℝ F p v| ≤ K := by
  calc |fderiv ℝ F p v| = ‖fderiv ℝ F p v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ F p‖ * ‖v‖ := (fderiv ℝ F p).le_opNorm v
    _ ≤ ‖fderiv ℝ F p‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ ≤ K := by linarith

theorem oneLink_single_norm {X : Type*} [Fintype X] [DecidableEq X] (x : X) : ‖(Pi.single x (1 : ℝ) : X → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = x
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- **The four bounds of Lemma 12.1 at one level**, from their ingredients. -/
public theorem oneLink_core (b : ℕ) [NeZero b] {s C₁ C₀ CJ : ℝ} (hs : 0 < s) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hCJ : 0 ≤ CJ) :
    ∃ CE Cx Cy : ℝ, 0 < CE ∧ 0 < Cx ∧ 0 < Cy ∧
    ∀ {N' : ℕ} [NeZero N'] (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
      (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
      {c₀ ρ' cJ A B : ℝ} (Cinv : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
      (Jr : Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      s ≤ c₀ → s ≤ ρ' → s ≤ cJ → 0 ≤ A → 0 ≤ B → ContDiff ℝ ∞ V → IsLink b V Jl →
      HasGibbsDensity (conditionalPotential b V φ') →
      IsProbabilityMeasure (conditionalLaw b V φ') →
      (∀ a : ℝ, Integrable (fun φ : TorusField (b * N') => Real.exp (a * ‖φ‖)) (conditionalLaw b V φ')) →
      OneLinkInv V φ' C₁ c₀ →
      (∀ (u : TorusSite (b * N')) (y : TorusSite N'),
        ContDiff ℝ ∞ (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y) ∧
        ∀ s₀ : TorusField N', ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
          ‖fderiv ℝ (fun p : TorusField N' × TorusField (b * N') => Jl p.1 p.2 u y) (s₀, φ)‖ ≤
            K * Real.exp (a * ‖φ‖)) →
      (∀ u y, ∑ z, (Cinv u z + ((blockAvg b N')ᵀ * blockAvg b N') u z) * Jr z y = (blockAvg b N')ᵀ u y) →
      (∀ φ x y, |hessian V φ x y - Cinv x y| ≤ A * envGrowth ρ' (fun _ => 1) ![x, y] φ) →
      (∀ (φ : TorusField (b * N')) (xs : Fin 3 → TorusSite (b * N')),
        |derivEntry 3 V φ xs| ≤ B * envGrowth ρ' (fun _ => 1) xs φ) →
      (∀ y x, |Jr x y| ≤ CJ * Real.exp (-(cJ / b) * torusDist x (scaleSite b y))) →
      (∀ w : TorusSite (b * N'), eLpNorm (fun φ : TorusField (b * N') => Real.exp |φ w|) 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist w (scaleSite b z)) *
          Real.exp (|φ' z| / 4))) →
      ∀ y : TorusSite N',
      (∀ (u : TorusSite (b * N')) (φ : TorusField (b * N')),
        |Jl φ' φ u y| ≤ oneLinkFirstConst b C₁ c₀ * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y))) ∧
      (∀ u : TorusSite (b * N'),
        eLpNorm (fun φ => Jl φ' φ u y - Jr u y) 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (CE * A * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4))) ∧
      (∀ x u : TorusSite (b * N'),
        eLpNorm (fun φ => sitePartial x (fun χ => Jl φ' χ u y) φ) 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (Cx * B * oneLinkFirstConst b C₁ c₀ * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
            Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4))) ∧
      (∀ (y' : TorusSite N') (u : TorusSite (b * N')),
        eLpNorm (fun φ => sitePartial y' (fun ψ' => Jl ψ' φ u y) φ') 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (Cy * (Cx * B * oneLinkFirstConst b C₁ c₀) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) *
            Real.exp (-(((s / 64) / 2) / b) * torusDist u (scaleSite b y)) *
            Real.exp (-((s / 64) / 2) * torusDist y y'))) := by
  obtain ⟨CE, hCE, hE⟩ := oneLink_error_bound b hs hC₁ hC₀ hCJ
  obtain ⟨Cx, hCx, hX⟩ := oneLink_dx_bound b (s := s) (C₁ := C₁) (C₀ := C₀) hs hC₁ hC₀
  obtain ⟨Cy, hCy, hY⟩ := oneLink_dy_bound b (r := s / 64) (C₁ := C₁) (by positivity) hC₁
  refine ⟨CE, Cx, Cy, hCE, hCx, hCy, ?_⟩
  intro N' _ V φ' Jl c₀ ρ' cJ A B Cinv Jr hc₀ hρ hcJ hA hB hV hJ hD hprob hexp hInv hsm href hHB hS2 hJr hGr y
  have hc₀0 : 0 < c₀ := hs.trans_le hc₀
  have hG : ∀ u y, ContDiff ℝ ∞ (oneLinkCol Jl y u) := fun u y => (hsm u y).1
  have hCF : 0 ≤ oneLinkFirstConst b C₁ c₀ := by
    unfold oneLinkFirstConst
    have := coerciveExpMass_pos (show 0 < 1 / (b : ℝ) by
      have : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
      positivity)
    positivity
  have h1 : ∀ (u : TorusSite (b * N')) (φ : TorusField (b * N')),
      |Jl φ' φ u y| ≤ oneLinkFirstConst b C₁ c₀ * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y)) :=
    fun u φ => oneLink_first hC₁ hc₀0 hJ hD hprob hInv y u φ
  -- the exponential growth of the derivatives of the link in the fine field
  have hdJ : ∀ x u : TorusSite (b * N'), ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
      |sitePartial x (fun χ => Jl φ' χ u y) φ| ≤ K * Real.exp (a * ‖φ‖) := by
    intro x u
    obtain ⟨K, a, hKa⟩ := (hsm u y).2 φ'
    refine ⟨K, a, fun φ => ?_⟩
    have e : sitePartial x (fun χ => Jl φ' χ u y) φ = oneLinkDir (oneLinkCol Jl y u) (oneLinkFieldDir x) (φ', φ) :=
      sitePartial_slice (F := oneLinkCol Jl y u) ((hG u y).differentiable (by simp)) φ' x φ
    rw [e]
    unfold oneLinkDir
    exact oneLink_dir_le _ _ _ (by
      rw [oneLinkFieldDir, Prod.norm_def]
      simpa using oneLink_single_norm x) (hKa φ)
  have hdJ' : ∀ (y' : TorusSite N') (u : TorusSite (b * N')), ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
      |sitePartial y' (fun ψ' => Jl ψ' φ u y) φ'| ≤ K * Real.exp (a * ‖φ‖) := by
    intro y' u
    obtain ⟨K, a, hKa⟩ := (hsm u y).2 φ'
    refine ⟨K, a, fun φ => ?_⟩
    have e : sitePartial y' (fun ψ' => Jl ψ' φ u y) φ' = oneLinkDir (oneLinkCol Jl y u) (oneLinkCoarseDir y') (φ', φ) :=
      sitePartial_slice_coarse (F := oneLinkCol Jl y u) ((hG u y).differentiable (by simp)) φ y' φ'
    rw [e]
    unfold oneLinkDir
    exact oneLink_dir_le _ _ _ (by
      rw [oneLinkCoarseDir, Prod.norm_def]
      simpa using oneLink_single_norm y') (hKa φ)
  have h2 := hE V φ' Jl hc₀ hρ hcJ hA hV hJ hprob hexp hInv Cinv Jr href hHB y (hJr y) hGr
  have h3 := hX V φ' Jl hc₀ hρ hB hCF hV hJ hG hprob hexp hInv hS2 hGr y h1 hdJ
  have hCx0 : 0 ≤ Cx * B * oneLinkFirstConst b C₁ c₀ := mul_nonneg (mul_nonneg hCx.le hB) hCF
  have hgrow0 : 0 ≤ envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) :=
    le_trans (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (oneLink_grow_ge (s / 64) φ' y)
  have h4 := hY V φ' Jl (c₀ := c₀) (C3 := Cx * B * oneLinkFirstConst b C₁ c₀)
    (Gr := envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)) (by linarith) hCx0 hgrow0 hV hJ hG hprob hexp
    hInv y h3 hdJ
  refine ⟨h1, h2, h3, fun y' u => ?_⟩
  refine (h4 y' (hdJ' y') u).trans (le_of_eq ?_)
  congr 1

end Phi44.Proofs
