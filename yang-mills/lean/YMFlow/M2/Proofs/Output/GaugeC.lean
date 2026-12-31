module

public import YMFlow.M2.Proofs.Output.GaugeT
public import YMFlow.M2.Proofs.Output.LogF
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor04

/-!
# The gauge curve on a torus and Step 3 of the proof of l.output (ii)

For a coarse field `B` and `ψ` on the points of the coarse torus, `γ(z) = (zB)^{zψ}`,
`γ(z)_e = log(exp(zψ(x)) exp(zB_e) exp(zψ(x+e_i))⁻¹)` (`gcurve`). It is `C^∞` at `0`, vanishes there, and
`exp γ(z)` is the transform of `exp(zB)` by the coarse gauge transformation `exp(zψ)` for small `z`. With
`s = β^{-1/2}` the integral `I_ε` is unchanged up to `O(e^{-cβ})` by this gauge transformation
(`log_close_gauge`), so the expansions of l.laplace at `B` and at `B_s = s⁻¹γ(s)` give
`Σ_{j ≤ J} s^j (P_j(B_s) - P_j(B)) = O(s^{J+1})` (`torus_gauge_bound`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Filter Topology Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The curve `z ↦ (zB)^{zψ}` on the coarse torus. -/
@[expose] def gcurve {L : ℕ+} (B : Field (Torus L) (Lie N)) (ψ : Pt (Torus L) → Lie N) (z : ℝ) :
    Field (Torus L) (Lie N) := fun e => logSU (Lib.Taylor.gV (ψ e.1) (B e) (ψ e.tgt) z)

theorem gcurve_zero {L : ℕ+} (B : Field (Torus L) (Lie N)) (ψ : Pt (Torus L) → Lie N) :
    gcurve B ψ 0 = 0 :=
  funext fun _ => Lib.Taylor.logSU_gV_zero _ _ _

theorem contDiffAt_gcurve (hN : 0 < N) {L : ℕ+} (B : Field (Torus L) (Lie N)) (ψ : Pt (Torus L) → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gcurve B ψ) 0 :=
  contDiffAt_pi.2 fun _ => (curveF hN _ _ _).1

theorem gcurve_smul {L : ℕ+} (B : Field (Torus L) (Lie N)) (ψ : Pt (Torus L) → Lie N) (l z : ℝ) :
    gcurve (l • B) (l • ψ) z = gcurve B ψ (l * z) := by
  funext e
  simp only [gcurve, Lib.Taylor.gV, Pi.smul_apply, smul_smul, mul_comm z l]

theorem eventually_gaugeAct_gcurve (hN : 0 < N) {L : ℕ+} (B : Field (Torus L) (Lie N))
    (ψ : Pt (Torus L) → Lie N) :
    ∀ᶠ z in 𝓝 (0 : ℝ), gaugeAct (fun y => expSU (z • ψ y)) (expField (z • B)) =
      expField (gcurve B ψ z) := by
  have h : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ e : Link (Torus L),
      expSU (logSU (Lib.Taylor.gV (ψ e.1) (B e) (ψ e.tgt) z)) = Lib.Taylor.gV (ψ e.1) (B e) (ψ e.tgt) z :=
    Filter.eventually_all.2 fun e => (curveF hN _ _ _).2
  filter_upwards [h] with z hz
  funext e
  exact (hz e).symm

/-- `|γ(s)_e| ≤ K' s` for small `s > 0`. -/
theorem gcurve_bound (hN : 0 < N) {L : ℕ+} (B : Field (Torus L) (Lie N)) (ψ : Pt (Torus L) → Lie N) :
    ∃ K' δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s ≤ δ → ∀ f, ‖gcurve B ψ s f‖ ≤ K' * s := by
  have hd : DifferentiableAt ℝ (gcurve B ψ) 0 :=
    (contDiffAt_gcurve hN B ψ).differentiableAt (by simp)
  obtain ⟨K', hK'⟩ := hd.hasFDerivAt.isBigO_sub.bound
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hK'
  refine ⟨K', δ / 2, by positivity, fun s hs hsδ f => ?_⟩
  have h1 := h (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; linarith)
  rw [gcurve_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hs] at h1
  exact (norm_le_pi_norm (gcurve B ψ s) f).trans h1

theorem rpow_inv_sq {s : ℝ} (hs : 0 < s) : ((s ^ 2)⁻¹) ^ (-(1 : ℝ) / 2) = s := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num [Real.rpow_neg_one]

/-- **Step 3 on a torus.** -/
theorem torus_gauge_bound (K : Construction N ε) (hL : _root_.YMFlow.M2.Laplace.Stmt N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (Lc : ℕ+) {J : ℕ} (hJ : 1 ≤ J) (B : Field (Torus Lc) (Lie N))
    (ψ : Pt (Torus Lc) → Lie N) :
    ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ →
      |∑ j ∈ range (J + 1), s ^ j * (torusPj K W H (K.fineSide Lc) j (s⁻¹ • gcurve B ψ s) -
        torusPj K W H (K.fineSide Lc) j B)| ≤ C * s ^ (J + 1) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨C₂, hC₂⟩ := hW
  obtain ⟨ε₀, hε₀, hε₀δ, -, hbody, hreg⟩ := hL c Cj C₂
  set r := ε₀ / 2 with hr_def
  have hr : 0 < r := by positivity
  obtain ⟨K', δ₁, hδ₁, hK'⟩ := gcurve_bound hN B ψ
  set r₀ := max K' (∑ f, ‖B f‖)
  have hB : ∀ f, ‖B f‖ ≤ r₀ := fun f => (bound_sum B f).trans (le_max_right _ _)
  obtain ⟨C₁, β₁, -, hb⟩ := (hbody q W hC₂ H Lc).2.2 r hr (by linarith) J hJ r₀
  obtain ⟨C₃, c', β₂, hc', -, hcl⟩ := log_close_gauge K (W := W) hreg hε₀δ hC₂ Lc hr (by linarith) r₀
  obtain ⟨β₃, -, hexp⟩ := exp_neg_le_rpow hc' (((J : ℝ) + 1) / 2)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Lib.Critical.exists_delta (by omega : 1 ≤ N) (by positivity : 0 < r / 4)
  obtain ⟨δ₃, hδ₃, hev⟩ := Metric.eventually_nhds_iff.1 (eventually_gaugeAct_gcurve hN B ψ)
  set Mψ := ∑ y, ‖ψ y‖ + 1
  have hMψ : 0 < Mψ := by positivity
  set β₄ := max (max β₁ β₂) (max β₃ 1)
  have hβ₄ : 0 < β₄ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  set s₀ := min (min δ₁ (δ₃ / 2)) (min (δ₂ / Mψ / 2) (Real.sqrt β₄)⁻¹)
  have hs₀ : 0 < s₀ := by
    have : 0 < Real.sqrt β₄ := Real.sqrt_pos.2 hβ₄
    positivity
  refine ⟨2 * C₁ + |C₃|, s₀, hs₀, fun s hs hss => ?_⟩
  have hs1 : s ≤ δ₁ := hss.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs3 : s ≤ δ₃ / 2 := hss.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs2 : s ≤ δ₂ / Mψ / 2 := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : s ≤ (Real.sqrt β₄)⁻¹ := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
  set β := (s ^ 2)⁻¹ with hβ_def
  have hβs : β ^ (-(1 : ℝ) / 2) = s := rpow_inv_sq hs
  have hβ0 : 0 < β := by positivity
  have hββ₄ : β₄ ≤ β := by
    have h1 : s ^ 2 ≤ β₄⁻¹ := by
      have h2 : s ^ 2 ≤ ((Real.sqrt β₄)⁻¹) ^ 2 := pow_le_pow_left₀ hs.le hs4 2
      rwa [inv_pow, Real.sq_sqrt hβ₄.le] at h2
    rw [hβ_def]
    exact (le_inv_comm₀ hβ₄ (pow_pos hs 2)).2 h1
  have hβ1 : β₁ ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hββ₄
  have hβ2 : β₂ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hββ₄
  have hβ3 : β₃ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hββ₄
  have hpow : ∀ j : ℕ, β ^ (-(j : ℝ) / 2) = s ^ j := fun j => by rw [Lib.Laplace.beta_pow_j hβ0 j, hβs]
  have hpowJ : β ^ (-((J : ℝ) + 1) / 2) = s ^ (J + 1) := by
    have := hpow (J + 1)
    push_cast at this
    exact this
  -- the two fields
  set Bs := s⁻¹ • gcurve B ψ s
  have hBs : ∀ f, ‖Bs f‖ ≤ r₀ := by
    intro f
    have h1 := hK' s hs hs1 f
    have : ‖Bs f‖ = s⁻¹ * ‖gcurve B ψ s f‖ := by
      simp only [Bs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    rw [this]
    calc s⁻¹ * ‖gcurve B ψ s f‖ ≤ s⁻¹ * (K' * s) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K' := by field_simp
      _ ≤ r₀ := le_max_left _ _
  set g : Gauge (Torus Lc) N := fun y => expSU (s • ψ y)
  have hg : ∀ y, absSU (g y) ≤ r / 4 := by
    intro y
    refine (hδ₂' _ ?_).le
    have h1 : ‖ψ y‖ ≤ Mψ := by
      have := Finset.single_le_sum (fun y _ => norm_nonneg (ψ y)) (Finset.mem_univ y)
      simp only [Mψ]
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have h2 : s * Mψ ≤ δ₂ / 2 := by
      have := mul_le_mul_of_nonneg_right hs2 hMψ.le
      calc s * Mψ ≤ δ₂ / Mψ / 2 * Mψ := this
        _ = δ₂ / 2 := by field_simp
    calc s * ‖ψ y‖ ≤ s * Mψ := mul_le_mul_of_nonneg_left h1 hs.le
      _ ≤ δ₂ / 2 := h2
      _ < δ₂ := by linarith
  have hgV : expField (β ^ (-(1 : ℝ) / 2) • Bs) = gaugeAct g (expField (β ^ (-(1 : ℝ) / 2) • B)) := by
    rw [hβs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    exact (hev (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; linarith)).symm
  obtain ⟨hpB, hp1, hbB⟩ := hb β hβ1 B hB
  obtain ⟨hpBs, -, hbBs⟩ := hb β hβ1 Bs hBs
  obtain ⟨-, hclose⟩ := hcl β hβ2 B hB g hg
  rw [← hgV] at hclose
  rw [Real.log_div hpB.ne' hp1.ne', hpowJ] at hbB
  rw [Real.log_div hpBs.ne' hp1.ne', hpowJ] at hbBs
  have he := hexp β hβ3
  rw [← neg_div, hpowJ] at he
  have hclose' : |Real.log (Ieps K W β r (expField (β ^ (-(1 : ℝ) / 2) • Bs))) -
      Real.log (Ieps K W β r (expField (β ^ (-(1 : ℝ) / 2) • B)))| ≤ |C₃| * s ^ (J + 1) :=
    hclose.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₃) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left he (abs_nonneg _)))
  have hsum : ∀ X : Field (Torus Lc) (Lie N),
      torusPj K W H (K.fineSide Lc) 0 X + ∑ j ∈ Icc 1 J, β ^ (-(j : ℝ) / 2) * torusPj K W H (K.fineSide Lc) j X =
        ∑ j ∈ range (J + 1), s ^ j * torusPj K W H (K.fineSide Lc) j X := by
    intro X
    rw [Lib.Series.sum_range_Icc]
    simp only [pow_zero, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hpow j]
  rw [hsum] at hbB hbBs
  have e : ∑ j ∈ range (J + 1), s ^ j * (torusPj K W H (K.fineSide Lc) j Bs -
      torusPj K W H (K.fineSide Lc) j B) =
      ∑ j ∈ range (J + 1), s ^ j * torusPj K W H (K.fineSide Lc) j Bs -
        ∑ j ∈ range (J + 1), s ^ j * torusPj K W H (K.fineSide Lc) j B := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have habs := abs_sub_le_iff.1 hbB
  have habs' := abs_sub_le_iff.1 hbBs
  have hc2 := abs_sub_le_iff.1 hclose'
  rw [abs_le]
  constructor <;> nlinarith [habs.1, habs.2, habs'.1, habs'.2, hc2.1, hc2.2]

end YMFlow.M2.Proofs.Output
