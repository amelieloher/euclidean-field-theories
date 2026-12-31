module

public import SigmaModel.Statements.JoinCont.Escape
public import SigmaModel.Proofs.JoinCont.Maximum.SecondDerivative

/-! # `JoinContHalfSpaceMaximum.Stmt`, P2:L4111–4125

The weak maximum principle for the hyperbolic Laplacian on a bounded open set
away from `η = 0`. The function `U + ε ‖y‖²` has hyperbolic Laplacian `4 ε > 0`,
so its maximum on the compact closure lies on the frontier. Then let `ε → 0`.
-/

public section

open Filter Topology

namespace SigmaModel

namespace JoinContHalfSpaceMaximum

/-- The perturbation `U + ε ‖y‖²` has no local maximum in the half-space. -/
private theorem not_isLocalMax_perturbed {U : E2 × ℝ → ℝ} (hU : JoinHalfSpaceHarmonic U)
    {ε : ℝ} (hε : 0 < ε) {z : E2 × ℝ} (hz : z ∈ joinHalfSpace) :
    ¬ IsLocalMax (fun w : E2 × ℝ => U w + ε * ‖w.1‖ ^ 2) z := by
  intro hmax
  have hopen : IsOpen joinHalfSpace := isOpen_lt continuous_const continuous_snd
  have hC : ContDiffAt ℝ 2 U z := hU.1.contDiffAt (hopen.mem_nhds hz)
  have hline : ∀ v : E2 × ℝ,
      IsLocalMax (fun t : ℝ => U (z + t • v) + ε * ‖(z + t • v).1‖ ^ 2) 0 := by
    intro v
    have hcont : Continuous fun t : ℝ => z + t • v := by fun_prop
    have h0 : z + (0 : ℝ) • v = z := by simp
    have h : IsLocalMax (fun w : E2 × ℝ => U w + ε * ‖w.1‖ ^ 2)
        ((fun t : ℝ => z + t • v) 0) := by simpa only [h0] using hmax
    exact IsLocalMax.comp_continuous (g := fun t : ℝ => z + t • v) (b := 0) h
      hcont.continuousAt
  have hy : ∀ i : Fin 2,
      iteratedFDeriv ℝ 2 U z
        ![(EuclideanSpace.single i 1, 0), (EuclideanSpace.single i 1, 0)] + 2 * ε ≤ 0 := by
    intro i
    refine (line_derivative_test (b := 2 * ε * z.1 i) (c := ε) hC ?_).2
    refine ((hline (EuclideanSpace.single i 1, 0)).add
      (isLocalMax_const (b := -(ε * ‖z.1‖ ^ 2)))).congr (Eventually.of_forall fun t => ?_)
    have hnorm : ‖z.1 + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 =
        ‖z.1‖ ^ 2 + 2 * (t * z.1 i) + t ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
      simp
    simp only [Prod.fst_add, Prod.smul_fst, hnorm]
    ring
  have hη : fderiv ℝ U z (0, 1) + 0 = 0 ∧
      iteratedFDeriv ℝ 2 U z ![(0, 1), (0, 1)] + 2 * 0 ≤ 0 := by
    refine line_derivative_test hC ?_
    refine ((hline (0, 1)).add
      (isLocalMax_const (b := -(ε * ‖z.1‖ ^ 2)))).congr (Eventually.of_forall fun t => ?_)
    simp
  have hlap := hU.2 z hz
  rw [joinHyperbolicLaplace, Fin.sum_univ_two] at hlap
  have h0 := hy 0
  have h1 := hy 1
  have hfirst : fderiv ℝ U z (0, 1) = 0 := by simpa using hη.1
  rw [hfirst, zero_div, sub_zero] at hlap
  linarith [hη.2]

end JoinContHalfSpaceMaximum

/-- The weak maximum principle of P2:L4111–4125. -/
theorem JoinContHalfSpaceMaximum.proof : JoinContHalfSpaceMaximum.Stmt := by
  intro U Ω hU hΩ hcompact hsub p hp
  have hfrontier : frontier Ω = closure Ω \ Ω := by rw [frontier, hΩ.interior_eq]
  have hcontU : ContinuousOn U (closure Ω) := hU.1.continuousOn.mono hsub
  have hcontN : Continuous fun w : E2 × ℝ => ‖w.1‖ ^ 2 := by fun_prop
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image hcontN.continuousOn
  have hC' : ∀ w ∈ closure Ω, ‖w.1‖ ^ 2 ≤ C := fun w hw => hC ⟨w, hw, rfl⟩
  have key : ∀ ε : ℝ, 0 < ε → ∃ z ∈ frontier Ω, U p ≤ U z + ε * C := by
    intro ε hε
    obtain ⟨z, hz, hzmax⟩ := hcompact.exists_isMaxOn ⟨p, subset_closure hp⟩
      (hcontU.add (hcontN.const_mul ε).continuousOn)
    have hzΩ : z ∉ Ω := fun h =>
      JoinContHalfSpaceMaximum.not_isLocalMax_perturbed hU hε (hsub hz)
        (hzmax.isLocalMax (mem_of_superset (hΩ.mem_nhds h) subset_closure))
    refine ⟨z, hfrontier ▸ ⟨hz, hzΩ⟩, ?_⟩
    have hle : U p + ε * ‖p.1‖ ^ 2 ≤ U z + ε * ‖z.1‖ ^ 2 := hzmax (subset_closure hp)
    have h1 : 0 ≤ ε * ‖p.1‖ ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left (hC' z hz) hε.le
    linarith
  have hfc : IsCompact (frontier Ω) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨z₀, hz₀, -⟩ := key 1 one_pos
  obtain ⟨q, hq, hqmax⟩ := hfc.exists_isMaxOn ⟨z₀, hz₀⟩ (hcontU.mono frontier_subset_closure)
  refine ⟨q, hq, ?_⟩
  have hlim : Tendsto (fun ε : ℝ => U q + ε * C) (𝓝[>] 0) (𝓝 (U q)) := by
    have h : Continuous fun ε : ℝ => U q + ε * C := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨z, hz, hle⟩ := key ε hε
  have hzq : U z ≤ U q := hqmax hz
  linarith

end SigmaModel
