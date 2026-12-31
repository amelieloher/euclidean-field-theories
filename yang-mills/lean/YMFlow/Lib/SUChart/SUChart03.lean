module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.ProductMeasure
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02

/-!
# YMFlow.Lib.SUChart.SUChart03

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.TreePoly.Norm`
- `YMFlow.M2.Proofs.FieldDensity.Log`
- `YMFlow.M2.Proofs.Orbit.Log`
- `YMFlow.M3.Proofs.Spin.Log`
- `YMFlow.M3.Proofs.Ward.Log`
- `YMFlow.M1.Proofs.Byparts.Chart`
- `YMFlow.M1.Proofs.Byparts.Meas`
- `YMFlow.M1.Proofs.Covariance.Process`
- `YMFlow.M1.Proofs.CubeGauge.Lip`
- `YMFlow.M1.Proofs.Data.Core`
- `YMFlow.M1.Proofs.DerivNorm.Gauge`
- `YMFlow.M1.Proofs.Normal.Ad`
- `YMFlow.M1.Proofs.F2_5.Skew`
- `YMFlow.M1.Proofs.Fe.Deriv`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
- `YMFlow.M1.Proofs.Lowest.LogPath`
- `YMFlow.M1.Proofs.Mixed.Mat`
- `YMFlow.M1.Proofs.PerRule.Log`
- `YMFlow.M1.Proofs.KForm.Term`
- `YMFlow.M1.Proofs.Normal.Chart`
- `YMFlow.M1.Proofs.PerRule.Prod`
- `YMFlow.M1.Proofs.SU.Diag`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius

/-- `|V| = ‖V - 1‖ / √N`. -/
theorem absSU_eq_TreePoly (hN : 0 < N) (V : SU N) :
    absSU V = ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ / Real.sqrt N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 2 * rho V = ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ^ 2 / N := by
    rw [YMFlow.Lib.Misc.frob_sq_sub_one, rho]
    field_simp
  rw [absSU, h2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem lie_mat_add (A B : Lie N) : (A + B).mat = A.mat + B.mat := rfl

theorem lie_mat_neg (A : Lie N) : (-A).mat = -A.mat := rfl

theorem lie_mat_sum (l : List (Lie N)) : l.sum.mat = (l.map Lie.mat).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.sum_cons, List.map_cons, lie_mat_add, ih]

theorem expSU_neg (A : Lie N) : expSU (-A) = (expSU A)⁻¹ := by
  symm
  rw [inv_eq_iff_mul_eq_one]
  refine Subtype.ext ?_
  show NormedSpace.exp A.mat * NormedSpace.exp (-A).mat = 1
  have hc : Commute A.mat (-A.mat) := Commute.neg_right (Commute.refl _)
  have h := NormedSpace.exp_add_of_commute hc
  rw [add_neg_cancel, NormedSpace.exp_zero] at h
  rw [lie_mat_neg]
  exact h.symm

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem exp_top_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

set_option backward.isDefEq.respectTransparency false in
theorem continuousAt_absSU {E : Type} [TopologicalSpace E] {P : E → SU N} {p : E}
    (hP : ContinuousAt (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ)) p) :
    ContinuousAt (fun z => absSU (P z)) p := by
  unfold absSU rho
  have ht : ContinuousAt (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ).trace) p :=
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).continuous_of_finiteDimensional.continuousAt.comp hP
  exact Real.continuous_sqrt.continuousAt.comp
    (continuousAt_const.mul (continuousAt_const.sub
      ((Complex.continuous_re.continuousAt.comp ht).div_const _)))

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- A unitary matrix: its inverse is its star. -/
theorem inv_eq_star_of_mem {V : Mat N} (hV : V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) :
    V⁻¹ = star V := by
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp hV).1
  have h1 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  exact Matrix.inv_eq_left_inv h1

/-- `exp(c • 1) = exp(c) • 1` for a complex number `c`. -/
theorem exp_smul_one (c : ℂ) : NormedSpace.exp (c • (1 : Mat N)) = NormedSpace.exp c • (1 : Mat N) := by
  have h1 : c • (1 : Mat N) = algebraMap ℂ (Mat N) c := (Algebra.algebraMap_eq_smul_one c).symm
  have h2 : NormedSpace.exp c • (1 : Mat N) = algebraMap ℂ (Mat N) (NormedSpace.exp c) :=
    (Algebra.algebraMap_eq_smul_one _).symm
  rw [h1, h2]
  exact (NormedSpace.algebraMap_exp_comm c).symm

/-- A skew-Hermitian matrix `M` with `det exp M = 1` and `|tr M| < 2π` is traceless. -/
theorem trace_eq_zero_of_det {M : Mat N} (hs : star M = -M)
    (hd : (NormedSpace.exp M).det = 1) (ht : ‖M.trace‖ < 2 * Real.pi) : M.trace = 0 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [Matrix.trace]
  set c : ℂ := (N : ℂ)⁻¹ * M.trace with hc
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set M' : Mat N := M - c • 1 with hM'
  have htr' : M'.trace = 0 := by
    rw [hM', Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hc, smul_eq_mul]
    field_simp
    ring
  have hcom : Commute M' (c • (1 : Mat N)) := (Commute.one_right M').smul_right c
  have hsplit : NormedSpace.exp M = NormedSpace.exp M' * NormedSpace.exp (c • (1 : Mat N)) := by
    rw [← Matrix.exp_add_of_commute _ _ hcom, hM', sub_add_cancel]
  have hdet' : (NormedSpace.exp M').det = 1 := by
    simpa using det_exp_smul M' htr' 1
  have hdc : (NormedSpace.exp (c • (1 : Mat N))).det = NormedSpace.exp c ^ N := by
    rw [exp_smul_one, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [hsplit, Matrix.det_mul, hdet', one_mul, hdc] at hd
  have hexp : Complex.exp (N * c) = 1 := by
    rw [Complex.exp_nat_mul, ← Complex.exp_eq_exp_ℂ] at *
    exact hd
  have hNc' : (N : ℂ) * c = M.trace := by rw [hc]; field_simp
  rw [hNc'] at hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have h2 : ‖M.trace‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_two,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      ring
    have hpi := Real.pi_pos
    nlinarith
  rw [hn, hn0]; simp

theorem norm_star_mat (M : Mat N) : ‖star M‖ = ‖M‖ := Matrix.frobenius_norm_conjTranspose M

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable (B : Mat N)

theorem commute_exp_smul (s : ℝ) : Commute B (NormedSpace.exp (s • B)) :=
  ((Commute.refl B).smul_right s).exp_right

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_W (s : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • B) - 1) (B * NormedSpace.exp (s • B)) s := by
  simpa using (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s).sub_const 1

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_W_pow (s : ℝ) (k : ℕ) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • B) - 1) ^ (k + 1))
      (((k : ℝ) + 1) • ((NormedSpace.exp (s • B) - 1) ^ k * (B * NormedSpace.exp (s • B)))) s := by
  have hc : Commute (NormedSpace.exp (s • B) - 1) (B * NormedSpace.exp (s • B)) :=
    ((commute_exp_smul B s).symm.sub_left (Commute.one_left B)).mul_right
      ((Commute.refl _).sub_left (Commute.one_left _))
  induction k with
  | zero => simpa using hasDerivAt_W B s
  | succ k ih =>
    have h := ih.mul (hasDerivAt_W B s)
    have e : (fun u : ℝ => (NormedSpace.exp (u • B) - 1) ^ (k + 1 + 1)) =
        fun u => (NormedSpace.exp (u • B) - 1) ^ (k + 1) * (NormedSpace.exp (u • B) - 1) := by
      funext u; rw [pow_succ]
    rw [e]
    refine h.congr_deriv ?_
    rw [smul_mul_assoc, mul_assoc, ← hc.eq, ← mul_assoc, ← pow_succ, Nat.cast_succ]
    simp only [add_smul, one_smul]

theorem norm_pow_mul_le (x y : Mat N) (k : ℕ) : ‖x ^ k * y‖ ≤ ‖x‖ ^ k * ‖y‖ := by
  rcases k with _ | k
  · simp
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le' x (Nat.succ_pos k))
      (norm_nonneg _))

/-- The series of `logSeries (exp (sB))`. -/
def gT (k : ℕ) (s : ℝ) : Mat N :=
  ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • (NormedSpace.exp (s • B) - 1) ^ (k + 1)

def gT' (k : ℕ) (s : ℝ) : Mat N :=
  (1 - NormedSpace.exp (s • B)) ^ k * (B * NormedSpace.exp (s • B))

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_gT (k : ℕ) (s : ℝ) : HasDerivAt (gT B k) (gT' B k s) s := by
  have h := (hasDerivAt_W_pow B s k).const_smul ((-1 : ℂ) ^ k / ((k : ℂ) + 1))
  have e : gT B k = fun u : ℝ =>
      ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • (NormedSpace.exp (u • B) - 1) ^ (k + 1) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold gT'
  have e1 : (1 - NormedSpace.exp (s • B)) ^ k = ((-1 : ℂ) ^ k) • (NormedSpace.exp (s • B) - 1) ^ k := by
    rw [← smul_pow, neg_one_smul, neg_sub]
  have e2 : ∀ Y : Mat N, ((k : ℝ) + 1) • Y = ((k : ℂ) + 1) • Y := fun Y => by
    rw [← Complex.coe_smul]; push_cast; rfl
  rw [e1, smul_mul_assoc, e2, smul_smul]
  congr 1
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

theorem eventually_small :
    ∀ᶠ B in 𝓝 (0 : Mat N), ∀ s ∈ Set.Icc (-1 : ℝ) 2, ‖NormedSpace.exp (s • B) - 1‖ < 1 / 2 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
  have hc : Continuous fun p : Mat N × ℝ => NormedSpace.exp (p.2 • p.1) - 1 :=
    (NormedSpace.exp_continuous.comp (continuous_snd.smul continuous_fst)).sub continuous_const
  have := hc.tendsto ((0 : Mat N), s)
  simp only [smul_zero, NormedSpace.exp_zero, sub_self] at this
  exact this.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono
    fun p hp => by simpa using hp

set_option backward.isDefEq.respectTransparency false in
/-- **`logSeries (exp B) = B`** for `B` near `0`. -/
theorem eventually_logSeries_exp : ∀ᶠ B in 𝓝 (0 : Mat N), logSeries (NormedSpace.exp B) = B := by
  filter_upwards [eventually_small] with B hB
  set t : Set ℝ := Set.Ioo (-1) 2
  have ht : IsOpen t := isOpen_Ioo
  have hsm : ∀ s ∈ t, ‖1 - NormedSpace.exp (s • B)‖ ≤ 1 / 2 := fun s hs => by
    rw [norm_sub_rev]; exact (hB s (Set.Ioo_subset_Icc_self hs)).le
  set u : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * (‖B‖ * (1 + 1 / 2) * ‖(1 : Mat N)‖ + ‖B‖ * 1)
  have hbound : ∀ k s, s ∈ t → ‖gT' B k s‖ ≤ (1 / 2 : ℝ) ^ k * (‖B‖ * ‖NormedSpace.exp (s • B)‖) := by
    intro k s hs
    refine (norm_pow_mul_le _ _ k).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hsm s hs) k) (norm_mul_le _ _)
      (norm_nonneg _) (by positivity)
  have hV : ∀ s ∈ t, ‖NormedSpace.exp (s • B)‖ ≤ 1 / 2 + ‖(1 : Mat N)‖ := fun s hs => by
    have := hsm s hs
    calc ‖NormedSpace.exp (s • B)‖ = ‖(NormedSpace.exp (s • B) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖NormedSpace.exp (s • B) - 1‖ + ‖(1 : Mat N)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + ‖(1 : Mat N)‖ := by rw [norm_sub_rev] at this; linarith
  set u' : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * (‖B‖ * (1 / 2 + ‖(1 : Mat N)‖))
  have hu' : Summable u' := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hb' : ∀ k s, s ∈ t → ‖gT' B k s‖ ≤ u' k := fun k s hs =>
    (hbound k s hs).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hV s hs) (norm_nonneg _)) (by positivity))
  have h0t : (0 : ℝ) ∈ t := by simp [t]
  have hg0 : Summable fun k => gT B k 0 := by
    simp [gT]
  have hder : ∀ s ∈ t, HasDerivAt (fun z => ∑' k, gT B k z) B s := by
    intro s hs
    have h := hasDerivAt_tsum_of_isPreconnected hu' ht isPreconnected_Ioo
      (fun k y _ => hasDerivAt_gT B k y) (fun k y hy => hb' k y hy) h0t hg0 hs
    refine h.congr_deriv ?_
    -- the sum of the derivatives
    have hsx : ‖1 - NormedSpace.exp (s • B)‖ < 1 := lt_of_le_of_lt (hsm s hs) (by norm_num)
    have hsum := geom_series_mul_neg (1 - NormedSpace.exp (s • B)) hsx
    rw [sub_sub_cancel] at hsum
    have hs1 : Summable fun k => (1 - NormedSpace.exp (s • B)) ^ k :=
      summable_geometric_of_norm_lt_one hsx
    unfold gT'
    rw [show (fun k => (1 - NormedSpace.exp (s • B)) ^ k * (B * NormedSpace.exp (s • B))) =
      fun k => (1 - NormedSpace.exp (s • B)) ^ k * (NormedSpace.exp (s • B) * B) by
        funext k; rw [(commute_exp_smul B s).eq], hs1.tsum_mul_right, ← mul_assoc, hsum, one_mul]
  -- `logSeries (exp (sB)) - sB` is constant on `t`
  set h : ℝ → Mat N := fun s => (∑' k, gT B k s) - s • B
  have hdh : ∀ s ∈ t, HasDerivAt h 0 s := fun s hs => by
    exact ((hder s hs).sub ((hasDerivAt_id s).smul_const B)).congr_deriv (by simp)
  have hconst := ht.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hdh s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hdh s hs).deriv) (x := 1) (y := 0) (by norm_num [t]) h0t
  have hh0 : h 0 = 0 := by simp [h, gT]
  have hh1 : h 1 = logSeries (NormedSpace.exp B) - B := by
    simp [h, gT, logSeries]
  rw [hconst, hh0] at hh1
  exact (sub_eq_zero.mp hh1.symm)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Metric
open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- Change of variables with the integrand `Θ` on `su(N)`, equal to `Ψ(exp X) J(X)` on the ball of the
chart and `0` outside a smaller closed ball. -/
theorem integral_chart (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) {Ψ : SU N → ℝ}
    (hΨ : Integrable Ψ (haarSU N)) (hΨ0 : ∀ V, V ∉ expSU '' ball (0 : Lie N) H.r → Ψ V = 0)
    {Θ : Lie N → ℝ} (hΘ : ∀ X ∈ ball (0 : Lie N) H.r, Θ X = Ψ (expSU X) * H.J X)
    (hΘ0 : ∀ X : Lie N, ρ < ‖X‖ → Θ X = 0) :
    ∫ V, Ψ V ∂haarSU N = ∫ X, Θ X := by
  rw [H.changeVariables Ψ hΨ hΨ0, ← setIntegral_congr_fun measurableSet_ball hΘ]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => hΘ0 X ?_
  simp only [mem_ball, dist_zero_right, not_lt] at hX
  linarith

/-- `Θ` is the indicator of the closed ball of `Ψ(exp X) J(X)`. -/
theorem chart_eq_indicator (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) {Ψ : SU N → ℝ}
    {Θ : Lie N → ℝ} (hΘ : ∀ X ∈ ball (0 : Lie N) H.r, Θ X = Ψ (expSU X) * H.J X)
    (hΘ0 : ∀ X : Lie N, ρ < ‖X‖ → Θ X = 0) :
    Θ = (closedBall (0 : Lie N) ρ).indicator fun X => Ψ (expSU X) * H.J X := by
  funext X
  by_cases hX : ‖X‖ ≤ ρ
  · rw [Set.indicator_of_mem (by simpa using hX)]
    exact hΘ X (by simpa using hX.trans_lt hρ)
  · rw [Set.indicator_of_notMem (by simpa using hX)]
    exact hΘ0 X (not_le.1 hX)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory YMFlow
variable {N : ℕ}

open scoped Matrix.Norms.Frobenius in
theorem continuousOn_logSU {c₁ : ℝ} (h : LogRadius N c₁) :
    ContinuousOn (logSU : SU N → Lie N) {V | absSU V < c₁} := by
  obtain ⟨-, -, -, -, logMat, -, -, h6⟩ := h
  have hm : ContinuousOn (fun V : SU N => (logSU V).mat) {V | absSU V < c₁} := by
    have h1 : ContinuousOn (fun V : SU N => logMat (V : Matrix (Fin N) (Fin N) ℂ))
        {V | absSU V < c₁} := fun V hV =>
      ((h6 V hV).2.2.continuousAt).comp_continuousWithinAt
        continuous_subtype_val.continuousWithinAt
    exact h1.congr fun V hV => ((h6 V hV).2.1).symm
  let matL : Lie N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := Lie.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker matL = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro X Y hXY
    exact Subtype.ext hXY
  obtain ⟨K, -, hK⟩ := matL.exists_antilipschitzWith hker
  have hind : Topology.IsInducing matL :=
    (hK.isUniformInducing (LinearMap.toContinuousLinearMap matL).lipschitz.uniformContinuous).isInducing
  exact hind.continuousOn_iff.2 hm

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-- The coordinate process of the Cholesky factor. -/
def xiN (L : ℕ → ℕ → ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1), L n k * ω k

theorem measurable_xiN (L : ℕ → ℕ → ℝ) (n : ℕ) : Measurable (xiN L n) := by
  unfold xiN
  exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _

theorem xiN_eq_range (L : ℕ → ℕ → ℝ) (hL : ∀ i k, i < k → L i k = 0) (n M : ℕ) (hM : n < M)
    (ω : ℕ → ℝ) : xiN L n ω = ∑ k ∈ Finset.range M, L n k * ω k := by
  unfold xiN
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hk' => ?_
  have : n < k := by
    simp only [Finset.mem_range] at hk hk'
    omega
  rw [hL n k this, zero_mul]

/-- The law of a finite family of the Cholesky process. -/
theorem xiN_law {Γ : ℕ → ℕ → ℝ} {L : ℕ → ℕ → ℝ} (hL : ∀ i k, i < k → L i k = 0)
    (hG : ∀ n i j, i < n → j < n → ∑ k ∈ Finset.range n, L i k * L j k = Γ i j)
    (J : Type) [Fintype J] [DecidableEq J] (idx : J → ℕ) :
    (Matrix.of fun j j' => Γ (idx j) (idx j')).PosSemidef ∧
    (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
        (fun ω => (WithLp.toLp 2 fun j => xiN L (idx j) ω : EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of fun j j' => Γ (idx j) (idx j')) := by
  classical
  set M : ℕ := Finset.univ.sup idx + 1 with hM
  have hidx : ∀ j, idx j < M := fun j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ j))
  let I : Finset ℕ := Finset.range M
  let B : Matrix J I ℝ := fun j k => L (idx j) k
  have hBB : B * (1 : Matrix I I ℝ) * Bᵀ = Matrix.of fun j j' => Γ (idx j) (idx j') := by
    ext j j'
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
    rw [← hG M (idx j) (idx j') (hidx j) (hidx j')]
    exact Finset.sum_coe_sort I fun k => L (idx j) k * L (idx j') k
  have hpsd : (B * (1 : Matrix I I ℝ) * Bᵀ).PosSemidef := by
    have h := (Matrix.PosSemidef.one (n := I) (R := ℝ)).mul_mul_conjTranspose_same B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [hBB] at hpsd
  refine ⟨hpsd, ?_⟩
  have hm : Measurable (fun ω : ℕ → ℝ => (WithLp.toLp 2 fun k : I => ω k : EuclideanSpace ℝ I)) :=
    (PiLp.continuous_toLp (p := 2) (fun _ : I => ℝ)).measurable.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _)
  have hmap : (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
      (fun ω => (WithLp.toLp 2 fun k : I => ω k : EuclideanSpace ℝ I)) =
      stdGaussian (EuclideanSpace ℝ I) := by
    rw [← map_pi_eq_stdGaussian]
    have h1 := Measure.infinitePi_map_restrict (μ := fun _ : ℕ => gaussianReal 0 1) (I := I)
    have : (fun ω : ℕ → ℝ => (WithLp.toLp 2 fun k : I => ω k : EuclideanSpace ℝ I)) =
        (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) ∘ I.restrict := rfl
    rw [this, ← h1]
    exact (Measure.map_map (PiLp.continuous_toLp (p := 2) (fun _ : I => ℝ)).measurable
      (Finset.measurable_restrict I)).symm
  have hfun : (fun ω : ℕ → ℝ => (WithLp.toLp 2 fun j => xiN L (idx j) ω : EuclideanSpace ℝ J)) =
      (matCLM B) ∘ (fun ω : ℕ → ℝ => (WithLp.toLp 2 fun k : I => ω k : EuclideanSpace ℝ I)) := by
    funext ω
    ext j
    change xiN L (idx j) ω = _
    rw [xiN_eq_range L hL (idx j) M (hidx j) ω]
    simp only [Function.comp, matCLM_apply, Matrix.mulVec, dotProduct, B]
    exact (Finset.sum_coe_sort I fun k => L (idx j) k * ω k).symm
  rw [hfun, ← Measure.map_map (matCLM B).continuous.measurable hm, hmap, ← multivariateGaussian_zero_one,
    map_matCLM_multivariateGaussian Matrix.PosSemidef.one, hBB]

/-- A centred Gaussian process with the covariance `Γ` on the set `ι` (enumerated by `e`) on the
space `ℕ → ℝ` with the product of standard normal laws. -/
theorem gauss_process {ι : Type} (e : ι ≃ ℕ) (Γ : ι → ι → ℝ) (hsym : ∀ s t, Γ s t = Γ t s)
    (hpsd : ∀ (n : ℕ) (g : ℕ → ι) (c : ℕ → ℝ),
      0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i * c j * Γ (g i) (g j)) :
    ∃ ξ : ι → (ℕ → ℝ) → ℝ, (∀ s, Measurable (ξ s)) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (idx : J → ι),
        (Matrix.of fun j j' => Γ (idx j) (idx j')).PosSemidef ∧
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
            (fun ω => (WithLp.toLp 2 fun j => ξ (idx j) ω : EuclideanSpace ℝ J)) =
          multivariateGaussian 0 (Matrix.of fun j j' => Γ (idx j) (idx j')) := by
  obtain ⟨L, hL, hG⟩ := chol_exists (Γ := fun n m => Γ (e.symm n) (e.symm m))
    ⟨fun i j => hsym _ _, fun n c => hpsd n e.symm c⟩
  refine ⟨fun s => xiN L (e s), fun s => measurable_xiN L _, fun J _ _ idx => ?_⟩
  have := xiN_law hL hG J (fun j => e (idx j))
  simpa using this

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem expSU_mul_smul (B : Lie N) (s t : ℝ) : expSU (s • B) * expSU (t • B) = expSU ((s + t) • B) := by
  apply Subtype.ext
  show NormedSpace.exp (s • B).mat * NormedSpace.exp (t • B).mat = NormedSpace.exp ((s + t) • B).mat
  have h1 : (s • B).mat = s • B.mat := rfl
  have h2 : (t • B).mat = t • B.mat := rfl
  have h3 : ((s + t) • B).mat = s • B.mat + t • B.mat := by
    show (((s + t) • B : Lie N) : ↥(lieSub N)).1 = _
    simp [add_smul]; rfl
  rw [h1, h2, h3]
  symm
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl B.mat).smul_left s |>.smul_right t)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem lie_mat_eq_zero (hN : N < 2) (X : Lie N) : X.mat = 0 := by
  have h2 : X.mat.trace = 0 := (X : ↥(lieSub N)).2.2
  interval_cases N
  · ext i
    exact i.elim0
  · ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.trace] using h2

/-- The coordinates `h t = (YMFlow.Lib.Misc.logExp s (A y) (ℓ_y t))_y`. -/
def hmap {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (A : ι → Lie N)
    (ℓ : ι → E →L[ℝ] Lie N) (t : E) : ι → Lie N := fun y => YMFlow.Lib.Misc.logExp s (A y) (ℓ y t)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ENNReal NNReal
variable {N : ℕ}

theorem adSU_zero (V : SU N) : adSU V (0 : Lie N) = 0 := by
  apply Subtype.ext
  change (V : Matrix (Fin N) (Fin N) ℂ) * (0 : Matrix (Fin N) (Fin N) ℂ) *
    star (V : Matrix (Fin N) (Fin N) ℂ) = 0
  simp

theorem expSU_adSU (V : SU N) (Z : Lie N) : expSU (adSU V Z) = V * expSU Z * V⁻¹ := by
  apply Subtype.ext
  have hV := Matrix.mem_specialUnitaryGroup_iff.mp V.2
  have h1 : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 := hV.1.2
  have h2 : (V : Matrix (Fin N) (Fin N) ℂ)⁻¹ = star (V : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.inv_eq_right_inv h1
  have hu : IsUnit (V : Matrix (Fin N) (Fin N) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hV.2]; exact isUnit_one)
  have h3 := Matrix.exp_conj (V : Matrix (Fin N) (Fin N) ℂ) Z.mat hu
  rw [h2] at h3
  change NormedSpace.exp ((V : Matrix (Fin N) (Fin N) ℂ) * Z.mat *
    star (V : Matrix (Fin N) (Fin N) ℂ)) = _
  rw [h3]
  rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

/-- `V exp(X) = exp(Ad_V X) V`. -/
theorem mul_expSU (V : SU N) (X : Lie N) : V * expSU X = expSU (adSU V X) * V := by
  rw [expSU_adSU]
  simp [mul_assoc]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem exp_neg_mul_exp (Z : Mat N) : NormedSpace.exp (-Z) * NormedSpace.exp Z = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Z)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem exp_mul_exp_neg (Z : Mat N) : NormedSpace.exp Z * NormedSpace.exp (-Z) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl Z)), add_neg_cancel,
    NormedSpace.exp_zero]

theorem star_eq_neg_of_exp {φ : OpenPartialHomeomorph (Mat N) (Mat N)} {ρ : ℝ}
    (hφ : ∀ x, φ x = NormedSpace.exp x) (hb : Metric.ball (0 : Mat N) ρ ⊆ φ.source)
    {Z : Mat N} (hZ : Z ∈ Metric.ball (0 : Mat N) ρ)
    (hU : NormedSpace.exp Z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) : star Z = -Z := by
  have hu : star (NormedSpace.exp Z) * NormedSpace.exp Z = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have h1 : NormedSpace.exp (star Z) = NormedSpace.exp (-Z) := by
    calc NormedSpace.exp (star Z) = star (NormedSpace.exp Z) := (NormedSpace.star_exp Z).symm
      _ = star (NormedSpace.exp Z) * (NormedSpace.exp Z * NormedSpace.exp (-Z)) := by
          rw [exp_mul_exp_neg, mul_one]
      _ = NormedSpace.exp (-Z) := by rw [← mul_assoc, hu, one_mul]
  have hs : star Z ∈ Metric.ball (0 : Mat N) ρ := by
    rw [mem_ball_zero_iff] at hZ ⊢
    rw [Matrix.star_eq_conjTranspose, Matrix.frobenius_norm_conjTranspose]
    exact hZ
  have hn : -Z ∈ Metric.ball (0 : Mat N) ρ := by
    rw [mem_ball_zero_iff] at hZ ⊢
    rwa [norm_neg]
  exact φ.injOn (hb hs) (hb hn) (by rw [hφ, hφ]; exact h1)

theorem trace_eq_zero_of_exp {Z : Mat N} (hs : star Z = -Z) (htr : ‖Z.trace‖ < 1)
    (hU : NormedSpace.exp Z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) : Z.trace = 0 := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp [Matrix.trace]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  set c : ℂ := Z.trace / N with hc
  have hstar : star Z.trace = -Z.trace := by
    have := congrArg Matrix.trace hs
    rwa [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Matrix.trace_neg] at this
  have hcs : star c = -c := by
    rw [hc, star_div₀, hstar]
    simp [neg_div]
  have hs' : star (Z - c • (1 : Mat N)) = -(Z - c • 1) := by
    rw [star_sub, hs, star_smul, star_one, hcs, neg_smul, neg_sub, neg_sub_left]
    abel
  have ht' : (Z - c • (1 : Mat N)).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp [hc, hN]
  let X : Lie N := ⟨Z - c • 1, hs', ht'⟩
  have hX := exp_mem_SU X
  have hX' : (NormedSpace.exp (Z - c • (1 : Mat N))).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp hX).2
  have hsplit : NormedSpace.exp Z =
      NormedSpace.exp (c • (1 : Mat N)) * NormedSpace.exp (Z - c • (1 : Mat N)) := by
    rw [← Matrix.exp_add_of_commute]
    · congr 1; abel
    · exact (Commute.one_left _).smul_left c
  have hdet : (NormedSpace.exp (c • (1 : Mat N))).det = 1 := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp hU).2
    rw [hsplit, Matrix.det_mul, hX', mul_one] at h
    exact h
  have hexp : (NormedSpace.exp (c • (1 : Mat N))).det = Complex.exp c ^ N := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal]
    simp [Matrix.det_diagonal, Complex.exp_eq_exp_ℂ]
  rw [hexp, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hdet
  obtain ⟨n, hn⟩ := hdet
  have htr' : Z.trace = n * (2 * Real.pi * Complex.I) := by
    rw [← hn, hc]; field_simp
  by_contra hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hne
    simpa using htr'
  have : (1 : ℝ) ≤ ‖Z.trace‖ := by
    rw [htr', norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h2]
    nlinarith [Real.pi_gt_three]
  linarith

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MvPolynomial
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq ρ] in
theorem contDiff_eval (n : WithTop ℕ∞) (P : MvPolynomial ρ ℝ) :
    ContDiff ℝ n (fun v : ρ → ℝ => eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add P Q hP hQ => simpa using ContDiff.add hP hQ
  | mul_X P j hP => simpa using ContDiff.mul hP (contDiff_apply ℝ ℝ j)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ENNReal NNReal
open YMFlow

/-- `Σ_x e^{-a|x|}`. -/
def expSum (a : ℝ) : ℝ := ∑' x : Pt ℤ, Real.exp (-a * (pdist x 0 : ℝ))

theorem expSum_nonneg (a : ℝ) : 0 ≤ expSum a := tsum_nonneg fun _ => (Real.exp_pos _).le

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem contDiff_exp_mat_Lowest : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem lie_ext {X Y : Lie N} (h : X.mat = Y.mat) : X = Y := Subtype.ext h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem adSU_add (V : SU N) (X Y : Lie N) : adSU V (X + Y) = adSU V X + adSU V Y :=
  YMFlow.Lib.SUChart.lie_ext (by simp [adSU_mat, YMFlow.Lib.SUChart.lie_mat_add, Matrix.mul_add, Matrix.add_mul])

theorem adSU_neg (V : SU N) (X : Lie N) : adSU V (-X) = -adSU V X :=
  YMFlow.Lib.SUChart.lie_ext (by simp [adSU_mat, YMFlow.Lib.SUChart.lie_mat_neg])

theorem adSU_mul (V W : SU N) (X : Lie N) : adSU (V * W) X = adSU V (adSU W X) :=
  YMFlow.Lib.SUChart.lie_ext (by simp [adSU_mat, Matrix.mul_assoc])

theorem adSU_one (X : Lie N) : adSU 1 X = X :=
  YMFlow.Lib.SUChart.lie_ext (by simp [adSU_mat])

theorem adSU_inv_adSU (V : SU N) (X : Lie N) : adSU V⁻¹ (adSU V X) = X := by
  rw [← adSU_mul, inv_mul_cancel, adSU_one]

theorem adSU_adSU_inv (V : SU N) (X : Lie N) : adSU V (adSU V⁻¹ X) = X := by
  rw [← adSU_mul, mul_inv_cancel, adSU_one]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem skewPart_add (X Y : Mat N) : skewPart (X + Y) = skewPart X + skewPart Y := by
  apply lie_ext
  show _ = (skewPart X).mat + (skewPart Y).mat
  simp only [skewPart, Lie.mat, star_add, Matrix.trace_sub, Matrix.trace_add]
  module

theorem skewPart_smul (r : ℝ) (X : Mat N) : skewPart (r • X) = r • skewPart X := by
  apply lie_ext
  show _ = r • (skewPart X).mat
  simp only [skewPart, Lie.mat, star_smul, star_trivial, Matrix.trace_sub, Matrix.trace_smul]
  simp only [← Complex.coe_smul]
  module

/-- The matrix product `exp(t_k X_k)⋯exp(t_1 X_1)`. -/
noncomputable def PM {k : ℕ} (Y : Fin k → Lie N) (t : Fin k → ℝ) : Mat N :=
  (List.ofFn fun i : Fin k => NormedSpace.exp ((t (Fin.rev i) • Y (Fin.rev i)).mat)).prod

/-- The same product in `SU(N)`. -/
noncomputable def Psu {k : ℕ} (Y : Fin k → Lie N) (t : Fin k → ℝ) : SU N :=
  (List.ofFn fun i : Fin k => expSU (t (Fin.rev i) • Y (Fin.rev i))).prod

theorem coe_Psu {k : ℕ} (Y : Fin k → Lie N) (t : Fin k → ℝ) :
    ((Psu Y t : SU N) : Mat N) = PM Y t := by
  unfold Psu PM
  rw [Submonoid.coe_list_prod, List.map_ofFn]
  rfl

theorem contDiff_exp_mat {n : WithTop ℕ∞} : ContDiff ℝ n (NormedSpace.exp : Mat N → Mat N) :=
  contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem contDiffAt_lmat : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lmat N) 1 := by
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (NormedSpace.exp : Mat N → Mat N) 0 :=
    contDiff_exp_mat.contDiffAt
  have := hf.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ (Mat N))
    (hasStrictFDerivAt_exp_mat (N := N)).hasFDerivAt (by simp)
  rwa [NormedSpace.exp_zero] at this

theorem continuousAt_lmat : ContinuousAt (lmat N) 1 :=
  contDiffAt_lmat.continuousAt

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem eventually_logSeries_eq_lmat : ∀ᶠ M in 𝓝 (1 : Mat N), logSeries M = lmat N M := by
  have t0 : Tendsto (fun M => lmat N M) (𝓝 1) (𝓝 0) := by
    have := (continuousAt_lmat (N := N)).tendsto
    rwa [lmat_one] at this
  filter_upwards [eventually_exp_lmat, t0.eventually eventually_logSeries_exp] with M h1 h2
  rw [← h1, h2, h1]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem mat_zero : (0 : Lie N).mat = 0 := rfl

theorem mat_smul (r : ℝ) (X : Lie N) : (r • X).mat = r • X.mat := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem adSU_smul (V : SU N) (r : ℝ) (X : Lie N) : adSU V (r • X) = r • adSU V X :=
  YMFlow.Lib.SUChart.lie_ext (by simp [adSU_mat, mat_smul])

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

variable {N : ℕ}

/-- `Ad_V` as a continuous linear map of `𝔰𝔲(N)`. -/
def adL (V : SU N) : Lie N →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := adSU V
      map_add' := YMFlow.Lib.SUChart.adSU_add V
      map_smul' := YMFlow.Lib.SUChart.adSU_smul V }

/-- `Ad_V` on the variables `Y → 𝔰𝔲(N)`, as a continuous linear equivalence. -/
def adPi (V : SU N) (Y : Finset (Link ℤ)) : (Y → Lie N) ≃L[ℝ] (Y → Lie N) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun e : Y => (adL V).comp (ContinuousLinearMap.proj e))
    (ContinuousLinearMap.pi fun e : Y => (adL V⁻¹).comp (ContinuousLinearMap.proj e))
    (fun b => funext fun e => YMFlow.Lib.SUChart.adSU_inv_adSU V (b e))
    (fun b => funext fun e => YMFlow.Lib.SUChart.adSU_adSU_inv V (b e))

theorem adPi_apply (V : SU N) (Y : Finset (Link ℤ)) (b : Y → Lie N) (e : Y) :
    adPi V Y b e = adSU V (b e) := rfl

theorem adPi_single (V : SU N) (Y : Finset (Link ℤ)) (e : Y) (Z : Lie N) :
    adPi V Y (Pi.single e Z) = Pi.single e (adSU V Z) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [adPi_apply]
  · simp [adPi_apply, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.adSU_zero]

theorem extendZero_adPi (V : SU N) (Y : Finset (Link ℤ)) (b : Y → Lie N) :
    extendZero Y (adPi V Y b) = fun e => adSU V (extendZero Y b e) := by
  funext e
  by_cases he : e ∈ Y
  · simp [extendZero, he, adPi_apply]
  · simp [extendZero, he, YMFlow.Lib.SUChart.adSU_zero]

theorem chart_adPi (G : Field ℤ (SU N) → ℝ) (hG : GaugeInv G) (V : SU N) (Y : Finset (Link ℤ))
    (b : Y → Lie N) : chart G Y 1 (adPi V Y b) = chart G Y 1 b := by
  have h : gaugeAct (fun _ => V) (expMul (extendZero Y b) 1) = expMul (extendZero Y (adPi V Y b)) 1 := by
    funext e
    simp only [gaugeAct, expMul, extendZero_adPi, Pi.one_apply, mul_one, YMFlow.Lib.SUChart.expSU_adSU]
  unfold chart
  rw [← h]
  exact hG _ _

/-- Conjugation invariance of the derivatives of a gauge invariant function at the flat field. -/
theorem derivX_adPi (G : Field ℤ (SU N) → ℝ) (hG : GaugeInv G) (V : SU N) (Y : Finset (Link ℤ))
    (l : ℕ) (v : Fin l → (Y → Lie N)) :
    derivX G Y 1 l (fun i => adPi V Y (v i)) = derivX G Y 1 l v := by
  have h1 : chart G Y 1 ∘ (adPi V Y) = chart G Y 1 := funext (chart_adPi G hG V Y)
  have h2 := (adPi V Y).iteratedFDerivWithin_comp_right (chart G Y 1) (s := Set.univ)
    uniqueDiffOn_univ (x := 0) (Set.mem_univ _) l
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, h1] at h2
  unfold derivX
  conv_rhs => rw [h2]
  simp

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem PM_zero {k : ℕ} (Y : Fin k → Lie N) : PM Y 0 = 1 := by
  simp [PM, mat_zero]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- `Ad_V` as a linear isometry equivalence of the Lie algebra. -/
def adLIE (V : SU N) : Lie N ≃ₗᵢ[ℝ] Lie N where
  toFun := adSU V
  invFun := adSU V⁻¹
  map_add' := adSU_add V
  map_smul' := fun r X => adSU_smul V r X
  left_inv := adSU_inv_adSU V
  right_inv := adSU_adSU_inv V
  norm_map' := norm_adSU V

/-- A family of isometries composed with a reindexing is an isometry of the sup-norm products. -/
def reindexLIE {ι κ : Type} [Fintype ι] [Fintype κ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : ι ≃ κ) (T : ι → E ≃ₗᵢ[ℝ] E) : (κ → E) ≃ₗᵢ[ℝ] (ι → E) where
  toFun a i := T i (a (φ i))
  invFun b k := (T (φ.symm k)).symm (b (φ.symm k))
  map_add' a b := by funext i; exact map_add _ _ _
  map_smul' r a := by funext i; exact map_smul _ _ _
  left_inv a := by
    funext k
    show (T (φ.symm k)).symm (T (φ.symm k) (a (φ (φ.symm k)))) = a k
    rw [LinearIsometryEquiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv b := by
    funext i
    show T i ((T (φ.symm (φ i))).symm (b (φ.symm (φ i)))) = b i
    rw [Equiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  norm_map' a := by
    refine le_antisymm ?_ ?_
    · show ‖fun i => T i (a (φ i))‖ ≤ ‖a‖
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun i => ?_
      rw [LinearIsometryEquiv.norm_map]
      exact norm_le_pi_norm a (φ i)
    · show ‖a‖ ≤ ‖fun i => T i (a (φ i))‖
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
      have := norm_le_pi_norm (fun i => T i (a (φ i))) (φ.symm k)
      rwa [LinearIsometryEquiv.norm_map, Equiv.apply_symm_apply] at this

theorem reindexLIE_apply {ι κ : Type} [Fintype ι] [Fintype κ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : ι ≃ κ) (T : ι → E ≃ₗᵢ[ℝ] E) (a : κ → E) (i : ι) :
    reindexLIE φ T a i = T i (a (φ i)) := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The product depends on the directions and the parameters only through `t_i X_i`. -/
theorem Psu_congr {k : ℕ} {Y Y' : Fin k → Lie N} {t t' : Fin k → ℝ}
    (h : ∀ i, t i • Y i = t' i • Y' i) : Psu Y t = Psu Y' t' := by
  unfold Psu
  congr 1
  apply List.ofFn_inj.2
  funext i
  rw [h]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}

/-- The matrix `W diag(d) W⁻¹` for a unitary `W`. -/
def cd (W : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  W * diagonal d * star W

theorem cd_def (W : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) :
    cd W d = W * diagonal d * star W := rfl

theorem diag_mul (a b : Fin N → ℂ) : diagonal (a * b) = diagonal a * diagonal b := by
  rw [Matrix.diagonal_mul_diagonal]; rfl

theorem diag_add (a b : Fin N → ℂ) : diagonal (a + b) = diagonal a + diagonal b := by
  rw [Matrix.diagonal_add]; rfl

theorem diag_neg (a : Fin N → ℂ) : diagonal (-a) = -diagonal a := by
  rw [Matrix.diagonal_neg]; rfl

theorem diag_smul (c : ℂ) (a : Fin N → ℂ) : diagonal (c • a) = c • diagonal a := by
  rw [Matrix.diagonal_smul]

theorem diag_one : diagonal (1 : Fin N → ℂ) = 1 := Matrix.diagonal_one

end YMFlow.Lib.SUChart
