module

public import YMFlow.M1.Proofs.Lowest.LogPath
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The infinitesimal gauge invariance of `f(B) = F(exp B)` (helper)

For a gauge invariant `F` of the links of `X` and a function `φ` of the points with values in `𝔰𝔲(N)`,
`Φ(B, τ)_e = log(exp(τφ_x) exp(B_e) exp(-τφ_y))` (`e = (x,y)`, `exists_link_chart`) satisfies
`f(Φ(B,τ)) = f(B)` near `(0,0)`, `Φ(B,0) = B`. Hence the vector field `ξ(B) = ∂_τ Φ(B,0)`, smooth at `0` with
`ξ(0)_e = φ_x - φ_y = -(∇φ)_e`, satisfies `Df(B)(ξ B) = 0` near `0`.
-/

public section

open Filter Topology

namespace YMFlow.M1.Lowest

variable {N : ℕ}

theorem expSU_inv (a : Lie N) : (expSU a)⁻¹ = expSU (-a) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  show NormedSpace.exp a.mat * NormedSpace.exp (-a.mat) = 1
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl a.mat))]
  simp

/-- The gauge transformation by `exp(τφ)` acts on the chart at the flat field by the product. -/
theorem chart_gauge (X : Finset (Link ℤ)) (F : Field ℤ (SU N) → ℝ)
    (hDep : DependsOn F (X : Set (Link ℤ))) (hGI : GaugeInv F) (φ : Pt ℤ → Lie N) (τ : ℝ)
    (B Φ : X → Lie N)
    (h : ∀ e : X, expSU (Φ e) = expSU (τ • φ (e : Link ℤ).1) * expSU (B e) *
      expSU (-(τ • φ (e : Link ℤ).tgt))) :
    chart F X 1 Φ = chart F X 1 B := by
  classical
  set g : Gauge ℤ N := fun x => expSU (τ • φ x) with hg
  have h1 : F (expMul (extendZero X Φ) 1) = F (gaugeAct g (expMul (extendZero X B) 1)) := by
    refine hDep _ _ (fun e he => ?_)
    simp only [expMul, extendZero, Pi.one_apply, mul_one, gaugeAct, hg]
    have he' : e ∈ X := he
    rw [expSU_inv, dif_pos he', dif_pos he']
    exact h ⟨e, he'⟩
  exact h1.trans (hGI g _)

theorem exists_vector_field (X : Finset (Link ℤ)) (F : Field ℤ (SU N) → ℝ)
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (hGI : GaugeInv F) (φ : Pt ℤ → Lie N) :
    ∃ ξ : (X → Lie N) → (X → Lie N), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ 0 ∧
      ξ 0 = (fun e : X => φ (e : Link ℤ).1 - φ (e : Link ℤ).tgt) ∧
      ∀ᶠ B in 𝓝 (0 : X → Lie N), fderiv ℝ (chart F X 1) B (ξ B) = 0 := by
  obtain ⟨G, hGs, hGe, hG0, hGd⟩ := exists_link_chart N
  set Gl : X → Lie N × ℝ → Lie N := fun e => G (φ (e : Link ℤ).1) (φ (e : Link ℤ).tgt) with hGl
  set Φ : (X → Lie N) × ℝ → (X → Lie N) := fun p e => Gl e (p.1 e, p.2) with hΦ
  have hρ : ∀ e : X, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (X → Lie N) × ℝ => (p.1 e, p.2)) := fun e =>
    ((contDiff_apply ℝ (Lie N) e).comp contDiff_fst).prodMk contDiff_snd
  have hσ : ∀ e : X, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun B : X → Lie N => (B e, (0 : ℝ))) := fun e =>
    (contDiff_apply ℝ (Lie N) e).prodMk contDiff_const
  have hρ0 : ∀ e : X, Tendsto (fun p : (X → Lie N) × ℝ => (p.1 e, p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    fun e => (hρ e).continuous.tendsto (0, 0)
  have hσ0 : ∀ e : X, Tendsto (fun B : X → Lie N => (B e, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    fun e => (hσ e).continuous.tendsto 0
  -- the gauge identity near `(0,0)`
  have hid : ∀ᶠ p in 𝓝 ((0 : X → Lie N), (0 : ℝ)), chart F X 1 (Φ p) = chart F X 1 p.1 := by
    have : ∀ᶠ p in 𝓝 ((0 : X → Lie N), (0 : ℝ)), ∀ e : X, expSU (Φ p e) =
        expSU (p.2 • φ (e : Link ℤ).1) * expSU (p.1 e) * expSU (-(p.2 • φ (e : Link ℤ).tgt)) :=
      Filter.eventually_all.2 fun e => (hρ0 e).eventually (hGe _ _)
    filter_upwards [this] with p hp
    exact chart_gauge X F hDep hGI φ p.2 p.1 (Φ p) hp
  have h0 : ∀ᶠ B in 𝓝 (0 : X → Lie N), Φ (B, 0) = B := by
    have : ∀ᶠ B in 𝓝 (0 : X → Lie N), ∀ e : X, Gl e (B e, 0) = B e :=
      Filter.eventually_all.2 fun e =>
        ((continuous_apply e).tendsto (0 : X → Lie N)).eventually (hG0 _ _)
    filter_upwards [this] with B hB
    funext e
    exact hB e
  -- smoothness of `Φ` and `ξ`
  have hΦs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ (0, 0) :=
    contDiffAt_pi.2 fun e => (hGs _ _).comp (0, 0) (hρ e).contDiffAt
  have hdG : ∀ e : X, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Gl e)) (0, 0) := fun e =>
    (hGs _ _).fderiv_right (by norm_cast)
  refine ⟨fun B e => fderiv ℝ (Gl e) (B e, 0) (0, 1), ?_, ?_, ?_⟩
  · refine contDiffAt_pi.2 fun e => ?_
    have h := ContDiffAt.comp (g := fderiv ℝ (Gl e)) (f := fun B : X → Lie N => (B e, (0 : ℝ)))
      (0 : X → Lie N) (hdG e) (hσ e).contDiffAt
    exact h.clm_apply contDiffAt_const
  · funext e
    have h1 : HasDerivAt (fun τ : ℝ => ((0 : Lie N), τ)) ((0 : Lie N), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : Lie N)).prodMk (hasDerivAt_id (0 : ℝ))
    have h2 := ((hGs (φ (e : Link ℤ).1) (φ (e : Link ℤ).tgt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h1
    exact h2.unique (hGd _ _)
  · -- `Df(B)(ξ B) = 0`
    have hcur : ∀ᶠ B in 𝓝 (0 : X → Lie N), ∀ᶠ τ in 𝓝 (0 : ℝ),
        chart F X 1 (Φ (B, τ)) = chart F X 1 B := by
      have hid' : ∀ᶠ p in 𝓝 (0 : X → Lie N) ×ˢ 𝓝 (0 : ℝ),
          chart F X 1 (Φ p) = chart F X 1 p.1 := by rwa [← nhds_prod_eq]
      exact hid'.curry
    have hfd : ∀ᶠ B in 𝓝 (0 : X → Lie N), DifferentiableAt ℝ (chart F X 1) B := by
      have h1 : ContDiffAt ℝ 1 (chart F X 1) 0 := (hCk 1).of_le (by exact_mod_cast le_top)
      filter_upwards [h1.eventually (by simp)] with B hB
      exact hB.differentiableAt (by simp)
    have hGd' : ∀ e : X, ∀ᶠ B in 𝓝 (0 : X → Lie N), DifferentiableAt ℝ (Gl e) (B e, 0) := by
      intro e
      have h1 : ContDiffAt ℝ 1 (Gl e) (0, 0) := (hGs _ _).of_le (by exact_mod_cast le_top)
      have h2 : ∀ᶠ q in 𝓝 ((0 : Lie N), (0 : ℝ)), DifferentiableAt ℝ (Gl e) q := by
        filter_upwards [h1.eventually (by simp)] with q hq
        exact hq.differentiableAt (by simp)
      exact (hσ0 e).eventually h2
    filter_upwards [hcur, hfd, h0, Filter.eventually_all.2 hGd'] with B hB1 hB2 hB3 hB4
    have hpath : HasDerivAt (fun τ : ℝ => Φ (B, τ)) (fun e : X => fderiv ℝ (Gl e) (B e, 0) (0, 1))
        0 := by
      refine hasDerivAt_pi.2 fun e => ?_
      have h1 : HasDerivAt (fun τ : ℝ => (B e, τ)) ((0 : Lie N), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (B e)).prodMk (hasDerivAt_id (0 : ℝ))
      exact (hB4 e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have hf : HasFDerivAt (chart F X 1) (fderiv ℝ (chart F X 1) B) (Φ (B, 0)) := by
      rw [hB3]; exact hB2.hasFDerivAt
    have h5 := hf.comp_hasDerivAt (0 : ℝ) hpath
    have h6 : HasDerivAt (fun τ : ℝ => chart F X 1 (Φ (B, τ))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (chart F X 1 B)).congr_of_eventuallyEq hB1
    exact h5.unique h6

end YMFlow.M1.Lowest
