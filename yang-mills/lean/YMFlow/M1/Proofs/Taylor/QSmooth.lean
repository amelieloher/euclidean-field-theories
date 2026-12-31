module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Gauge
public import YMFlow.Defs.Measure
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor10

/-!
# The fixed map `q̂_i` and its smoothness near the flat field (for Statement 6.5)

`qhat K i c = q_i(exp(c))` (matrix entries), for `c` a function of the links of the ball `ballLinks (R₀ b)`
(`q_i` depends on these links only): `C^∞` at every `c` with `|c| < δ₀/4` (`q_smooth` at `U = exp c`, and
`exp(c + c') = exp(ψ(c')) exp(c)` with `ψ_g(c') = log(exp(c_g + c'_g) exp(-c_g))`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ}

/-- Plaquettes of a field whose links have `|U_e| ≤ t`. -/
theorem absSU_hol_le (hSU : Facts.SU.Stmt N) (h2 : 2 ≤ N) (U : Field ℤ (SU N)) {t : ℝ}
    (hU : ∀ e, absSU (U e) ≤ t) (p : Plaq ℤ) : absSU (hol U p) ≤ 4 * t := by
  obtain ⟨hmul, -, hinv, -⟩ := hSU h2
  unfold hol
  have h1 := hmul (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) * (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹)
    (U (p.1, p.2.1.2))⁻¹
  have h2' := hmul (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2)) (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have h3 := hmul (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2))
  simp only [hinv] at h1 h2'
  have := hU (p.1, p.2.1.1); have := hU (p.1 + unit p.2.1.1, p.2.1.2)
  have := hU (p.1 + unit p.2.1.2, p.2.1.1); have := hU (p.1, p.2.1.2)
  linarith

theorem norm_extendZero_le (K : Construction N ε) (c : Lib.Taylor.Cc K) (g : Link ℤ) :
    ‖extendZero (Lib.Taylor.XB K) c g‖ ≤ ‖c‖ := by
  by_cases hg : g ∈ Lib.Taylor.XB K
  · rw [Lib.Taylor.extendZero_mem c hg]; exact norm_le_pi_norm c ⟨g, hg⟩
  · simp [extendZero, hg]

/-- `q̂_i` is `C²` (indeed `C^∞`) at every `c` with `|c| < δ₀/4`. -/
theorem qhat_contDiffAt (K : Construction N ε) (hSU : Facts.SU.Stmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (i : Dir) {c₀ : Lib.Taylor.Cc K} (hc : ‖c₀‖ < K.δ₀ / 4) :
    ContDiffAt ℝ 2 (Lib.Taylor.qhat K i) c₀ := by
  classical
  have h2 : 2 ≤ N := K.two_le_N
  obtain ⟨-, -, -, hexp, -, ⟨c₁, hc₁⟩, -⟩ := hSU h2
  obtain ⟨δ₁, hδ, hqs⟩ := K.q_smooth
  set X := Lib.Taylor.XB K with hX
  set ã₀ : Field ℤ (Lie N) := extendZero X c₀ with hã₀
  set U₀ : Field ℤ (SU N) := expMul ã₀ 1 with hU₀
  have hU₀e : ∀ e, U₀ e = expSU (ã₀ e) := fun e => by simp [hU₀, expMul]
  have hpl : ∀ p ∈ plaqNear ((0 : Pt ℤ), i) (K.R₀ * K.b), absSU (hol U₀ p) < δ₁ := by
    intro p _
    have := absSU_hol_le hSU h2 U₀ (t := ‖c₀‖) (fun e => by
      rw [hU₀e]; exact (hexp _).trans (norm_extendZero_le K c₀ e)) p
    linarith [K.δ₀_pos]
  have hh : ContDiffAt ℝ 2 (chartSU (K.q i) X U₀) 0 :=
    ((hqs i U₀ hpl).of_le (WithTop.coe_le_coe.2 (by exact le_top)))
  -- the logarithm map `ψ`
  have hEB2 := (hEB.2 2 (by norm_num)).2
  obtain ⟨Clog, -, hlog⟩ := hEB2
  have hψg : ∀ g : X, ContDiffAt ℝ 2 (fun c' : Lib.Taylor.Cc K =>
      logSU (expSU (c₀ g + c' g) * expSU (-c₀ g))) 0 := by
    intro g
    have h1 := (hlog 1 one_pos le_rfl (c₀ g)).1
    simp only [one_smul] at h1
    have hproj : ContDiffAt ℝ 2 (fun c' : Lib.Taylor.Cc K => c' g) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Lie N) g).contDiff.contDiffAt
    exact ContDiffAt.comp (g := fun t : Lie N => logSU (expSU (c₀ g + t) * expSU (-c₀ g)))
      (f := fun c' : Lib.Taylor.Cc K => c' g) (0 : Lib.Taylor.Cc K) (by simpa using h1) hproj
  set ψ : Lib.Taylor.Cc K → Lib.Taylor.Cc K := fun c' g => logSU (expSU (c₀ g + c' g) * expSU (-c₀ g)) with hψdef
  have hψ : ContDiffAt ℝ 2 ψ 0 := contDiffAt_pi.2 hψg
  have hψ0 : ψ 0 = 0 := by
    funext g
    simp only [hψdef, Pi.zero_apply, add_zero]
    rw [Lib.SUChart.expSU_mul_neg, ← Lib.SUChart.expSU_zero']
    exact hc₁.2.2.2.1 0 (by rw [norm_zero]; exact hc₁.1)
  -- the eventual equality
  have hev : ∀ᶠ c' in nhds (0 : Lib.Taylor.Cc K), ∀ g : X, absSU (expSU (c₀ g + c' g) * expSU (-c₀ g)) < c₁ := by
    rw [Filter.eventually_all]
    intro g
    have hcont : Continuous (fun c' : Lib.Taylor.Cc K =>
        absSU (expSU (c₀ g + c' g) * expSU (-c₀ g))) := by
      unfold absSU
      refine Real.continuous_sqrt.comp (continuous_const.mul ((continuous_rho N).comp ?_))
      exact (Lib.SUChart.continuous_expSU.comp (continuous_const.add (continuous_apply g))).mul continuous_const
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [Pi.zero_apply, add_zero, Lib.SUChart.expSU_mul_neg]
    rw [Lib.SUChart.absSU_one (by omega)]
    exact hc₁.1
  have heq : ∀ᶠ c' in nhds (0 : Lib.Taylor.Cc K), Lib.Taylor.qhat K i (c₀ + c') = chartSU (K.q i) X U₀ (ψ c') := by
    filter_upwards [hev] with c' hc'
    have hq : K.q i (expMul (extendZero X (c₀ + c')) 1) = K.q i (expMul (extendZero X (ψ c')) U₀) := by
      refine K.q_local i _ _ (fun f hf => ?_)
      have hfX : f ∈ X := Lib.Taylor.mem_ballLinks_of_ldist hf
      have hV := (hc₁.2.2.1 _ (hc' ⟨f, hfX⟩)).2.1
      simp only [expMul, Lib.Taylor.extendZero_mem _ hfX, hU₀e, hã₀, hψdef, Pi.add_apply, Pi.one_apply, mul_one]
      rw [hV, mul_assoc, Lib.SUChart.expSU_neg_mul, mul_one]
    funext s t
    unfold Lib.Taylor.qhat chartSU
    rw [hq]
  have h3 : ContDiffAt ℝ 2 (fun c' => chartSU (K.q i) X U₀ (ψ c')) 0 :=
    ContDiffAt.comp (g := chartSU (K.q i) X U₀) (f := ψ) (0 : Lib.Taylor.Cc K) (by simpa [hψ0] using hh) hψ
  have h4 : ContDiffAt ℝ 2 (fun c' : Lib.Taylor.Cc K => Lib.Taylor.qhat K i (c₀ + c')) 0 :=
    h3.congr_of_eventuallyEq heq
  have h5 : ContDiffAt ℝ 2 (fun c' : Lib.Taylor.Cc K => Lib.Taylor.qhat K i (c₀ + c')) ((fun c : Lib.Taylor.Cc K => c - c₀) c₀) := by
    simpa using h4
  have h6 := ContDiffAt.comp (f := fun c : Lib.Taylor.Cc K => c - c₀) c₀ h5 (contDiffAt_id.sub contDiffAt_const)
  convert h6 using 1
  funext c
  simp

end YMFlow.M1.Taylor
