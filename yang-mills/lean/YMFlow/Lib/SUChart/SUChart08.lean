module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.ProductMeasure
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07

/-!
# YMFlow.Lib.SUChart.SUChart08

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.DerivNorm.TorusChart`
- `YMFlow.M1.Proofs.F2_5.Jac`
- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Chart`
- `YMFlow.M1.Proofs.Covariance.Psd`
- `YMFlow.M1.Proofs.F2_5.Smooth`
- `YMFlow.M1.Proofs.Fe.LieG`
- `YMFlow.M1.Proofs.Kcompare.Gauge`
- `YMFlow.M1.Proofs.SU.Log`
- `YMFlow.M1.Proofs.Taylor.Lik1`
- `YMFlow.M1.Proofs.TreeGauge.Su`
- `YMFlow.M1.Proofs.F2_5.Sets`
- `YMFlow.M1.Proofs.F2_6.LogBound`
- `YMFlow.M1.Proofs.Fe.LieB`
- `YMFlow.M1.Proofs.Lift.Bound1`
- `YMFlow.M1.Proofs.SU.Chart`
- `YMFlow.M3.Proofs.Spin.Log`
- `YMFlow.M1.Proofs.F2_5.Meas`
- `YMFlow.M1.Proofs.F2_5.Avg`
- `YMFlow.M1.Proofs.F2_5.Const`
- `YMFlow.M1.Proofs.F2_5.Final`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

theorem abs_le_cNorm {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (V : Field R (SU N)) {j : ℕ} (h : cNorm f X j ≠ ⊤) :
    |f V| ≤ (cNorm f X j).toReal := by
  have h1 := norm_derivX_le_toReal f X V (Nat.zero_le j) h
  rwa [derivX, norm_iteratedFDeriv_zero, YMFlow.Lib.Graphs.chart_zero, Real.norm_eq_abs] at h1

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} (P : Pre N)

theorem inT_one : InT P 1 := by
  have := P.mem_T 0 (by simpa using P.r_pos)
  rwa [YMFlow.Lib.SUChart.expSU_zero'] at this

theorem inv_one : P.inv ((1 : SU N) : Mat N) = 0 := by
  have := P.inv_exp 0 (by simpa using P.r_pos)
  rwa [YMFlow.Lib.SUChart.expSU_zero'] at this

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Metric Set
variable {N : ℕ}

theorem measurable_Jc (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) :
    Measurable ((closedBall (0 : Lie N) ρ).indicator H.J) := by
  classical
  have := (continuousOn_J H hρ).measurable_piecewise (g := fun _ => (0 : ℝ))
    continuousOn_const measurableSet_closedBall
  convert this using 1
  funext X
  simp [Set.indicator, Set.piecewise]

theorem Jc_nonneg (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) (X : Lie N) :
    0 ≤ (closedBall (0 : Lie N) ρ).indicator H.J X :=
  indicator_nonneg (fun Y hY => (H.J_pos Y (closedBall_subset_ball hρ hY)).le) X

theorem integrable_Jc (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) :
    Integrable ((closedBall (0 : Lie N) ρ).indicator H.J) volume :=
  (integrable_indicator_iff measurableSet_closedBall).2
    ((continuousOn_J H hρ).integrableOn_compact (isCompact_closedBall 0 ρ))

theorem jMeas_eq (H : HaarChart N) (ρ : ℝ) :
    jMeas H ρ = volume.withDensity fun X =>
      ENNReal.ofReal ((closedBall (0 : Lie N) ρ).indicator H.J X) := by
  have : (fun X => ENNReal.ofReal ((closedBall (0 : Lie N) ρ).indicator H.J X)) =
      (closedBall (0 : Lie N) ρ).indicator fun X => ENNReal.ofReal (H.J X) := by
    funext X
    by_cases hX : X ∈ closedBall (0 : Lie N) ρ
    · simp [hX]
    · simp [hX]
  rw [this, withDensity_indicator measurableSet_closedBall, jMeas]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow

theorem sum_ite_mul {n : ℕ} {S : Finset (Link ℤ)} {g : ℕ → Link ℤ} {c : ℕ → ℝ}
    (hg : ∀ i ∈ Finset.range n, g i ∈ S) (W : Link ℤ → ℝ) :
    ∑ x ∈ S, (∑ i ∈ Finset.range n, if g i = x then c i else 0) * W x =
      ∑ i ∈ Finset.range n, c i * W (g i) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [ite_mul, Finset.sum_ite_eq, hg i hi]

theorem gamma_psd {p : BlockParams} {K : Kern} (hV : Fluctuation.Variational p K) :
    KernPsd (K.gamma p) := by
  classical
  refine ⟨YMFlow.Lib.Misc.gamma_symm p K, fun n g c => ?_⟩
  set B : Link ℤ →₀ ℝ := ∑ i ∈ Finset.range n, c i • Finsupp.single (g i) 1 with hB
  set S : Finset (Link ℤ) := (Finset.range n).image g with hS
  have hBx : ∀ x, B x = ∑ i ∈ Finset.range n, if g i = x then c i else 0 := by
    intro x
    simp only [hB, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g i = x <;> simp [h]
  have hg : ∀ i ∈ Finset.range n, g i ∈ S := fun i hi => Finset.mem_image.2 ⟨i, hi, rfl⟩
  have hsupp : B.support ⊆ S := by
    intro x hx
    by_contra hxS
    apply (Finsupp.mem_support_iff.1 hx)
    rw [hBx]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : g i ≠ x := fun h => hxS (h ▸ hg i hi)
    simp [this]
  have h1 : (K.gamma p).pair B B = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      c i * c j * K.gamma p (g i) (g j) := by
    rw [Kern.pair_eq_quad, YMFlow.Lib.Misc.quad_eq_sum_superset _ B S hsupp]
    have step1 : ∀ x, ∑ y ∈ S, B x * K.gamma p x y * B y =
        B x * ∑ y ∈ S, K.gamma p x y * B y := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun x _ => step1 x]
    have step2 : ∀ i ∈ Finset.range n, ∑ y ∈ S, K.gamma p (g i) y * B y =
        ∑ j ∈ Finset.range n, c j * K.gamma p (g i) (g j) := by
      intro i _
      have := sum_ite_mul (S := S) (c := c) hg (fun y => K.gamma p (g i) y)
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hBx y, mul_comm]
    calc ∑ x ∈ S, B x * ∑ y ∈ S, K.gamma p x y * B y
        = ∑ x ∈ S, (∑ i ∈ Finset.range n, if g i = x then c i else 0) *
            ∑ y ∈ S, K.gamma p x y * B y :=
          Finset.sum_congr rfl fun x _ => by rw [← hBx x]
      _ = ∑ i ∈ Finset.range n, c i * ∑ y ∈ S, K.gamma p (g i) y * B y :=
          sum_ite_mul hg (fun x => ∑ y ∈ S, K.gamma p x y * B y)
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [step2 i hi, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := hV.2.2.1 B (YMFlow.Lib.Poly.memℓ2_finsupp B)
  have h3 := YMFlow.Lib.Misc.gammaSup_nonneg p K B
  have h4 : (0 : ℝ) ≤ (K.gamma p).pair B B := by
    have : gammaSup p K ⇑B = (K.gamma p).pair B B := h2
    rw [← this]; exact h3
  rw [h1] at h4
  exact h4

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} (P : Pre N)

theorem contDiff_det :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A : Lie N →L[ℝ] Lie N => A.det) := by
  let b := Module.finBasis ℝ (Lie N)
  have hdet : ∀ A : Lie N →L[ℝ] Lie N,
      A.det = (LinearMap.toMatrix b b (A : Lie N →ₗ[ℝ] Lie N)).det := fun A =>
    (LinearMap.det_toMatrix b _).symm
  have hent : ∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Lie N →L[ℝ] Lie N => LinearMap.toMatrix b b (A : Lie N →ₗ[ℝ] Lie N) i j) := by
    intro i j
    let ℓ : Lie N →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
    have : (fun A : Lie N →L[ℝ] Lie N => LinearMap.toMatrix b b (A : Lie N →ₗ[ℝ] Lie N) i j) =
        fun A => (ℓ.comp (ContinuousLinearMap.apply ℝ (Lie N) (b j))) A := by
      funext A
      simp [ℓ, LinearMap.toMatrix_apply]
    rw [this]
    exact ContinuousLinearMap.contDiff _
  simp_rw [hdet, Matrix.det_apply']
  refine ContDiff.sum fun σ _ => ?_
  refine contDiff_const.mul ?_
  exact contDiff_prod fun i _ => hent _ _

/-- The left-trivialized derivative `a(Y) = d/dY' inv (exp(Y)⁻¹ exp Y')` at `Y' = Y`. -/
def aMap (Y : Lie N) : Lie N →L[ℝ] Lie N := fderiv ℝ (Rmap P (expSU Y)) Y

/-- The two-variable map `(Y, Y') ↦ inv (exp(-Y) exp Y')`. -/
def Fj (p : Lie N × Lie N) : Lie N :=
  P.inv (NormedSpace.exp (-(iota N p.1)) * NormedSpace.exp (iota N p.2))

theorem rmap_expSU (Y : Lie N) : Rmap P (expSU Y) = fun Y' => Fj P (Y, Y') := by
  funext Y'
  unfold Rmap Fj
  rw [YMFlow.Lib.SUChart.expSU_inv_F2_5]
  rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow MvPolynomial MeasureTheory
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem continuous_localEval (q : MvPolynomial (LocalVar b Lc Lf N) ℝ) :
    Continuous (fun x : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      localEval q x.1 x.2) := by
  refine (contDiff_eval 0 q).continuous.comp (continuous_pi fun v => ?_)
  rcases v with p | q
  · exact (innerSL ℝ (lieBasis N p.2)).continuous.comp
      ((continuous_apply p.1.1).comp continuous_fst)
  · exact (innerSL ℝ (lieBasis N q.2)).continuous.comp
      ((continuous_apply q.1).comp continuous_snd)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

/-- `Ad_V` as a real linear map. -/
def adLin (V : SU N) : Lie N →ₗ[ℝ] Lie N where
  toFun := adSU V
  map_add' := adSU_add V
  map_smul' := adSU_smul V

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}

theorem hasSum_log_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) * z ^ (k + 1)) (Complex.log (1 + z)) := by
  have h := Complex.hasSum_taylorSeries_log hz
  have h2 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, sub_zero] at h2
  have e : (fun k : ℕ => ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) * z ^ (k + 1)) =
      fun n : ℕ => (-1 : ℂ) ^ (n + 1 + 1) * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := by
    funext k
    push_cast
    rw [pow_succ (-1 : ℂ) (k + 1), pow_succ (-1 : ℂ) k]
    ring
  rw [e]
  exact h2

/-- The logarithm series of `W diag(1 + z) W⁻¹`. -/
theorem logSeries_cd {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    (z : Fin N → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    logSeries (cd W (fun j => 1 + z j)) = cd W (fun j => Complex.log (1 + z j)) := by
  have h1 : cd W (fun j => 1 + z j) - 1 = cd W z := by
    rw [← cd_one hW, ← cd_sub]
    congr 1
    ext j
    simp
  unfold logSeries
  rw [h1]
  have h2 : ∀ k : ℕ, ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • cd W z ^ (k + 1) =
      cd W (fun j => ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) * z j ^ (k + 1)) := by
    intro k
    rw [cd_pow hW, ← cd_smul]
    rfl
  simp only [h2]
  let Φ : (Fin N → ℂ) →+ Matrix (Fin N) (Fin N) ℂ := AddMonoidHom.mk' (cd W) (fun a b => cd_add a b)
  have hΦ : Continuous Φ :=
    (continuous_const.matrix_mul (Continuous.matrix_diagonal continuous_id)).matrix_mul continuous_const
  have hs : HasSum (fun k : ℕ => fun j => ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) * z j ^ (k + 1))
      (fun j => Complex.log (1 + z j)) :=
    Pi.hasSum.mpr fun j => hasSum_log_series (hz j)
  exact (hs.map Φ hΦ).tsum_eq

theorem norm_exp_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The angles of `V` with `|V| < c`, `N² c ≤ 1`: all `|e^{iθ_j} - 1| < 1`, `Σ θ_j = 0`,
and `Σ θ_j² ≤ (π²/4) N |V|²`. -/
theorem small_angles (hN : 0 < N) {V : SU N} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) {θ : Fin N → ℝ}
    (h : mat V = cd W (fun j => Complex.exp (θ j * Complex.I))) (hθ : ∀ j, |θ j| ≤ Real.pi)
    {c : ℝ} (hc : 0 < c) (hcN : (N : ℝ) ^ 2 * c ≤ 1) (hV : absSU V < c) :
    (∀ j, ‖Complex.exp (θ j * Complex.I) - 1‖ < 1) ∧ ∑ j, θ j = 0 ∧
      ∑ j, θ j ^ 2 ≤ Real.pi ^ 2 / 4 * (N * absSU V ^ 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpi := Real.pi_pos
  have hS : (∑ j, (2 - 2 * Real.cos (θ j))) = N * absSU V ^ 2 := by
    rw [absSU_sq_cd hN hW h]; field_simp
  have hnn : 0 ≤ absSU V := Real.sqrt_nonneg _
  have hNc : (N : ℝ) * c ≤ 1 := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hlt : (N : ℝ) * absSU V ^ 2 < 1 := by
    have : absSU V ^ 2 < c ^ 2 := by nlinarith
    nlinarith
  have hsq := sum_sq_le hθ
  rw [hS] at hsq
  refine ⟨fun j => ?_, ?_, hsq⟩
  · have h1 : 2 - 2 * Real.cos (θ j) ≤ N * absSU V ^ 2 := by
      rw [← hS]
      exact Finset.single_le_sum (f := fun j => 2 - 2 * Real.cos (θ j))
        (fun j _ => by linarith [Real.cos_le_one (θ j)]) (Finset.mem_univ j)
    have h2 := norm_exp_sub_one_sq (θ j)
    nlinarith [norm_nonneg (Complex.exp (θ j * Complex.I) - 1)]
  · obtain ⟨m, hm⟩ := sum_theta hW h
    have h3 : (∑ j, |θ j|) ^ 2 ≤ N * ∑ j, θ j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |θ j|)
      simpa [sq_abs] using this
    have h4 : (∑ j, |θ j|) ^ 2 < 1 * Real.pi ^ 2 := by
      have : (N : ℝ) * (Real.pi ^ 2 / 4 * (N * absSU V ^ 2)) < Real.pi ^ 2 := by
        have h5 : (N : ℝ) * absSU V < 1 :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hV hN0) hNc
        have h6 : (N : ℝ) * (N * absSU V ^ 2) < 1 := by
          nlinarith [mul_nonneg hN0.le hnn]
        nlinarith [sq_pos_of_pos hpi]
      nlinarith [mul_le_mul_of_nonneg_left hsq hN0.le]
    have h5 : ∑ j, |θ j| < Real.pi := by
      have := abs_lt_of_sq_lt_sq (by linarith : (∑ j, |θ j|) ^ 2 < Real.pi ^ 2) hpi.le
      exact (abs_lt.mp this).2
    have h6 : |∑ j, θ j| < 2 * Real.pi := lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (by linarith)
    rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h6
    have h7 : |(m : ℝ)| < 1 := by
      by_contra hcon
      have hcon := not_lt.mp hcon
      nlinarith
    have : m = 0 := by
      have : |m| < 1 := by exact_mod_cast h7
      exact Int.abs_lt_one_iff.mp this
    rw [hm, this]; simp

theorem skewPart_mat (A : Lie N) : skewPart A.mat = A := Subtype.ext (skewPart_of_mem A.2)

theorem log_cd_exp {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    (θ : Fin N → ℝ) (hθ : ∀ j, -Real.pi < θ j ∧ θ j ≤ Real.pi)
    (hz : ∀ j, ‖Complex.exp (θ j * Complex.I) - 1‖ < 1) :
    logSeries (cd W (fun j => Complex.exp (θ j * Complex.I))) = cd W (fun j => (θ j : ℂ) * Complex.I) := by
  have h := logSeries_cd hW (fun j => Complex.exp (θ j * Complex.I) - 1) hz
  simp only [add_sub_cancel] at h
  rw [h]
  congr 1
  ext j
  exact Complex.log_exp (by simpa using (hθ j).1) (by simpa using (hθ j).2)

/-- The logarithm of `V` with `|V| < c`. -/
theorem log_of_small (hN : 0 < N) (hD : YMFlow.Facts.Calc.DiagStmt N) {c : ℝ} (hc : 0 < c)
    (hcN : (N : ℝ) ^ 2 * c ≤ 1) (V : SU N) (hV : absSU V < c) :
    logSeries (mat V) ∈ lieSub N ∧ expSU (logSU V) = V ∧ ‖logSU V‖ ≤ Real.pi / 2 * absSU V := by
  obtain ⟨W, hW, θ, hθ, h⟩ := YMFlow.Lib.Misc.exists_cd hD V
  have hθ' : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.mpr ⟨(hθ j).1.le, (hθ j).2⟩
  obtain ⟨hz, hs, hsq⟩ := small_angles hN hW h hθ' hc hcN hV
  have hlog := log_cd_exp hW θ hθ hz
  rw [← h] at hlog
  have hA : logSU V = lieOfCd hW θ hs := by
    unfold logSU
    rw [hlog]
    exact skewPart_mat (lieOfCd hW θ hs)
  refine ⟨hlog ▸ cd_mem_lieSub hW θ hs, ?_, ?_⟩
  · rw [hA]; exact expSU_lieOfCd hW h (fun j => rfl) hs
  · rw [hA]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hnn : 0 ≤ absSU V := Real.sqrt_nonneg _
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [lie_norm_sq_cd hW (lieOfCd_mat hW θ hs), mul_pow, div_pow, div_le_iff₀ hN']
    nlinarith

theorem log_exp_small (hN : 0 < N) {c : ℝ} (hc : 0 < c) (hcN : (N : ℝ) ^ 2 * c ≤ 1) (A : Lie N)
    (hA : ‖A‖ < c) : logSU (expSU A) = A := by
  obtain ⟨W, hW, l, h⟩ := lie_cd A
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNc : (N : ℝ) * c ≤ 1 := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hsq := lie_norm_sq_cd hW h
  have hl : ∀ j, |l j| < 1 := by
    intro j
    have h1 : l j ^ 2 ≤ ∑ j, l j ^ 2 :=
      Finset.single_le_sum (f := fun j => l j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j, l j ^ 2 = N * ‖A‖ ^ 2 := by rw [hsq]; field_simp
    have h3 : ‖A‖ ^ 2 < c ^ 2 := by nlinarith [norm_nonneg A]
    have : l j ^ 2 < 1 := by nlinarith
    exact abs_lt_of_sq_lt_sq (by simpa using this) zero_le_one
  have hz : ∀ j, ‖Complex.exp (l j * Complex.I) - 1‖ < 1 := by
    intro j
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := l j)
    rw [mul_comm] at this
    exact lt_of_le_of_lt this (by simpa using hl j)
  have hl' : ∀ j, -Real.pi < l j ∧ l j ≤ Real.pi := fun j =>
    ⟨by linarith [abs_lt.mp (hl j), Real.pi_gt_three], by linarith [abs_lt.mp (hl j), Real.pi_gt_three]⟩
  have hm : mat (expSU A) = cd W (fun j => Complex.exp (l j * Complex.I)) := by
    rw [mat_expSU, h, cd_exp hW]
    congr 1
    ext j
    simp [Complex.exp_eq_exp_ℂ]
  have hlog := log_cd_exp hW l hl' hz
  rw [← hm, ← h] at hlog
  unfold logSU
  rw [hlog]
  exact skewPart_mat A

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

variable {N : ℕ} {ε : ℝ}

theorem lie_norm_sq (X : Lie N) :
    ‖X‖ ^ 2 = (N : ℝ)⁻¹ * ∑ s, ∑ t, ‖X.mat s t‖ ^ 2 := by
  have hs : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
  have h1 : ‖X‖ ^ 2 = lieInner X X := by
    rw [← real_inner_self_eq_norm_sq]; rfl
  rw [h1, lieInner]
  have h2 : -(X.mat * X.mat).trace = ((Matrix.conjTranspose X.mat) * X.mat).trace := by
    have : (Matrix.conjTranspose X.mat) = -X.mat := hs
    rw [this, Matrix.neg_mul, Matrix.trace_neg]
  have h3 : -((X.mat * X.mat).trace).re = (((Matrix.conjTranspose X.mat) * X.mat).trace).re := by
    rw [← h2]; simp
  rw [h3, div_eq_inv_mul]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {R : Type} [CommRing R] {N : ℕ}

theorem absSU_one (hN : N ≠ 0) : absSU (1 : SU N) = 0 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp [absSU, rho, Matrix.trace_one, this]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} (P : Pre N)

theorem isOpen_InT : IsOpen {U : SU N | InT P U} :=
  P.T_open.preimage continuous_subtype_val

theorem injOn_expSU : Set.InjOn (expSU : Lie N → SU N) (Metric.ball 0 P.r) := by
  intro X hX Y hY h
  have h1 := P.inv_exp X (by simpa using hX)
  have h2 := P.inv_exp Y (by simpa using hY)
  rw [← h1, ← h2, h]

theorem isOpen_image_exp {E : Set (Lie N)} (hE : IsOpen E) (hEB : E ⊆ Metric.ball 0 P.r) :
    IsOpen (expSU '' E) := by
  have : expSU '' E = {U : SU N | InT P U ∧ P.inv (U : Mat N) ∈ E} := by
    ext U
    constructor
    · rintro ⟨X, hX, rfl⟩
      have hXr : ‖X‖ < P.r := by simpa using hEB hX
      exact ⟨P.mem_T X hXr, by rw [P.inv_exp X hXr]; exact hX⟩
    · rintro ⟨hU, hUE⟩
      obtain ⟨X, hX, rfl⟩ := P.exists_exp U hU
      rw [P.inv_exp X hX] at hUE
      exact ⟨X, hUE, rfl⟩
  rw [this]
  have hc : ContinuousOn (fun U : SU N => P.inv (U : Mat N)) {U : SU N | InT P U} :=
    P.inv_smooth.continuousOn.comp continuous_subtype_val.continuousOn (fun U hU => hU)
  exact hc.isOpen_inter_preimage (isOpen_InT P) hE

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology Set
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The projection of a matrix to the Lie algebra as a continuous linear map. -/
def skewL_F2_6 (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := skewPart
      map_add' := fun X Y => by
        refine Subtype.ext ?_
        show (2⁻¹ : ℂ) • ((X + Y) - star (X + Y)) -
            ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * ((X + Y) - star (X + Y)).trace)) •
              (1 : Matrix (Fin N) (Fin N) ℂ) = _
        simp only [star_add, Matrix.trace_sub, Matrix.trace_add]
        show _ = (2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) •
            (1 : Matrix (Fin N) (Fin N) ℂ) + ((2⁻¹ : ℂ) • (Y - star Y) -
              ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (Y - star Y).trace)) • (1 : Matrix (Fin N) (Fin N) ℂ))
        simp only [Matrix.trace_sub]
        module
      map_smul' := fun r X => by
        refine Subtype.ext ?_
        show (2⁻¹ : ℂ) • ((r • X) - star (r • X)) -
            ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * ((r • X) - star (r • X)).trace)) •
              (1 : Matrix (Fin N) (Fin N) ℂ) =
          r • ((2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) •
            (1 : Matrix (Fin N) (Fin N) ℂ))
        simp only [star_smul, star_trivial, Matrix.trace_sub, Matrix.trace_smul, Complex.real_smul]
        module }

theorem skewL_apply (X : Matrix (Fin N) (Fin N) ℂ) : YMFlow.Lib.SUChart.skewL_F2_6 N X = skewPart X := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow MvPolynomial MeasureTheory
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem norm_le_sum_inner (v : Lie N) : ‖v‖ ≤ ∑ a, |inner ℝ (lieBasis N a) v| := by
  conv_lhs => rw [← (lieBasis N).sum_repr' v]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
  rw [norm_smul, (lieBasis N).norm_eq_one, mul_one, Real.norm_eq_abs]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Matrix

theorem hsq_ne_of_hvec_ne {k : Dir → ℝ} (h : hvec k ≠ 0) : hsq k ≠ 0 := fun h0 =>
  h (hvec_eq_zero_of_hsq h0)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-- The inverse function theorem, with the local inverse smooth at every point of a ball. -/
theorem exists_chart_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : ∀ X, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f X)
    (h0 : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0) :
    ∃ (g : E → E) (ρ : ℝ), 0 < ρ ∧ (∀ᶠ X in 𝓝 (0 : E), g (f X) = X) ∧
      (∀ᶠ V in 𝓝 (f 0), f (g V) = V) ∧
      ∀ X : E, ‖X‖ < ρ → g (f X) = X ∧ ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (f X) := by
  let e := h0.toOpenPartialHomeomorph f
  have he : ∀ X, e X = f X := fun X => rfl
  have hcont : Continuous (fderiv ℝ f) :=
    (contDiff_iff_contDiffAt.mpr (fun X => (hf X).of_le (by exact_mod_cast le_top))).continuous_fderiv
      one_ne_zero
  let U : Set E := {X | fderiv ℝ f X ∈ Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)}
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage hcont
  have h0U : (0 : E) ∈ U := ⟨ContinuousLinearEquiv.refl ℝ E, h0.hasFDerivAt.fderiv.symm⟩
  have hS : IsOpen (e.source ∩ U) := e.open_source.inter hU
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hS 0
    ⟨h0.mem_toOpenPartialHomeomorph_source, h0U⟩
  refine ⟨e.symm, ρ, hρ, ?_, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds h0.mem_toOpenPartialHomeomorph_source] with X hX
    exact e.left_inv hX
  · have : f 0 ∈ e.target := e.map_source h0.mem_toOpenPartialHomeomorph_source
    filter_upwards [e.open_target.mem_nhds this] with V hV
    exact e.right_inv hV
  · intro X hX
    have hXS := hball (by simpa using hX)
    have hl : e.symm (f X) = X := e.left_inv hXS.1
    refine ⟨hl, ?_⟩
    obtain ⟨f', hf'⟩ := hXS.2
    have htar : f X ∈ e.target := e.map_source hXS.1
    refine e.contDiffAt_symm (f₀' := f') htar ?_ ?_
    · rw [hl]
      have := ((hf X).differentiableAt (by simp)).hasFDerivAt
      rw [hf']
      exact this
    · rw [hl]
      exact hf X

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- A `C^∞` local inverse of `exp` near `1` in the matrices. -/
theorem exists_logMat (N : ℕ) : ∃ L : Mat N → Mat N, (∀ᶠ X in 𝓝 (0 : Mat N), L (NormedSpace.exp X) = X) ∧
    (∀ᶠ V in 𝓝 (1 : Mat N), NormedSpace.exp (L V) = V) ∧
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L 1 := by
  obtain ⟨g, ρ, hρ, h1, h2, h3⟩ := exists_chart_gen (E := Mat N) NormedSpace.exp
    (fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt) hasStrictFDerivAt_exp_zero
  rw [NormedSpace.exp_zero] at h2
  have := (h3 0 (by simpa using hρ)).2
  rw [NormedSpace.exp_zero] at this
  exact ⟨g, h1, h2, this⟩

/-- The local inverse of `exp` fixed once and for all. -/
def logMat (N : ℕ) : Mat N → Mat N := (exists_logMat N).choose

theorem logMat_exp : ∀ᶠ X in 𝓝 (0 : Mat N), logMat N (NormedSpace.exp X) = X :=
  (exists_logMat N).choose_spec.1

theorem exp_logMat : ∀ᶠ V in 𝓝 (1 : Mat N), NormedSpace.exp (logMat N V) = V :=
  (exists_logMat N).choose_spec.2.1

theorem contDiffAt_logMat : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logMat N) 1 :=
  (exists_logMat N).choose_spec.2.2

theorem logMat_one : logMat N 1 = 0 := by
  obtain ⟨X, hX, h0⟩ := (logMat_exp (N := N)).exists_mem
  have := h0 0 (mem_of_mem_nhds hX)
  rwa [NormedSpace.exp_zero] at this

theorem continuousAt_logMat : ContinuousAt (logMat N) 1 := contDiffAt_logMat.continuousAt

/-- Near `1`, the local logarithm of an element of `SU(N)` lies in `𝔰𝔲(N)`. -/
theorem logMat_mem : ∀ᶠ V in 𝓝 (1 : Mat N),
    V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ → logMat N V ∈ lieSub N := by
  obtain ⟨U0, hU0, hinj⟩ := (logMat_exp (N := N)).exists_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU0
  have hc : ContinuousAt (fun V => logMat N V) 1 := continuousAt_logMat
  have h1 : ∀ᶠ V in 𝓝 (1 : Mat N), logMat N V ∈ Metric.ball (0 : Mat N) r := by
    have := hc.preimage_mem_nhds (Metric.ball_mem_nhds (logMat N 1) hr)
    rw [logMat_one] at this
    exact this
  have ht : ContinuousAt (fun V => (logMat N V).trace) 1 :=
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).continuous_of_finiteDimensional.continuousAt.comp hc
  have h2 : ∀ᶠ V in 𝓝 (1 : Mat N), ‖(logMat N V).trace‖ < 2 * Real.pi := by
    have h0 : (fun V => (logMat N V).trace) 1 = 0 := by simp [logMat_one]
    have := ht.preimage_mem_nhds (h0 ▸ Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 2 * Real.pi))
    filter_upwards [this] with V hV
    simpa [logMat_one] using hV
  filter_upwards [h1, h2, exp_logMat] with V hV1 hV2 hV3 hV
  set M := logMat N V
  have hMb : M ∈ U0 := hball hV1
  have hsMb : star M ∈ U0 := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_star_mat]; simpa using hV1)
  have hnMb : -M ∈ U0 := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg]; simpa using hV1)
  have hstar : star M = -M := by
    have e1 : NormedSpace.exp (star M) = NormedSpace.exp (-M) := by
      change NormedSpace.exp Mᴴ = _
      rw [Matrix.exp_conjTranspose, Matrix.exp_neg, hV3, inv_eq_star_of_mem hV]
      rfl
    rw [← hinj _ hsMb, ← hinj _ hnMb, e1]
  have hdet : (NormedSpace.exp M).det = 1 := by
    rw [hV3]; exact (Matrix.mem_specialUnitaryGroup_iff.mp hV).2
  exact ⟨hstar, trace_eq_zero_of_det hstar hdet hV2⟩

/-- The logarithm near `1`, projected to `𝔰𝔲(N)`. -/
def logL (V : Mat N) : Lie N := skewL N (logMat N V)

theorem expSU_logL : ∀ᶠ V in 𝓝 (1 : Mat N), ∀ hV : V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
    expSU (logL V) = ⟨V, hV⟩ := by
  filter_upwards [logMat_mem, exp_logMat] with V h1 h2 hV
  apply Subtype.ext
  change NormedSpace.exp (skewL N (logMat N V)).mat = V
  rw [skewL_of_mem (h1 hV), h2]

theorem contDiffAt_logL : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logL (N := N)) 1 :=
  (skewL N).contDiff.contDiffAt.comp 1 contDiffAt_logMat

theorem logL_exp : ∀ᶠ a in 𝓝 (0 : Lie N), logL (NormedSpace.exp a.mat) = a := by
  have hc : ContinuousAt (fun a : Lie N => a.mat) 0 := (YMFlow.Lib.SUChart.iota N).continuous.continuousAt
  have := hc.preimage_mem_nhds (t := {X : Mat N | logMat N (NormedSpace.exp X) = X})
    (by change _ ∈ 𝓝 (0 : Mat N); exact logMat_exp)
  filter_upwards [this] with a ha
  change skewL N (logMat N (NormedSpace.exp a.mat)) = a
  rw [ha]; exact skewL_matL a

/-- `Γ(a,b) = log(exp a exp b)`. -/
def Gam (p : Lie N × Lie N) : Lie N := logL (NormedSpace.exp p.1.mat * NormedSpace.exp p.2.mat)

theorem contDiffAt_Gam : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gam (N := N)) 0 := by
  have h0 : NormedSpace.exp ((0 : Lie N × Lie N).1.mat) * NormedSpace.exp ((0 : Lie N × Lie N).2.mat) = 1 := by
    change NormedSpace.exp (0 : Mat N) * NormedSpace.exp (0 : Mat N) = 1
    rw [NormedSpace.exp_zero, one_mul]
  have := contDiffAt_logL (N := N)
  rw [← h0] at this
  exact this.comp 0 contDiff_expProd.contDiffAt

theorem Gam_zero : Gam (0 : Lie N × Lie N) = 0 := by
  have h0 : NormedSpace.exp ((0 : Lie N × Lie N).1.mat) * NormedSpace.exp ((0 : Lie N × Lie N).2.mat) = 1 := by
    change NormedSpace.exp (0 : Mat N) * NormedSpace.exp (0 : Mat N) = 1
    rw [NormedSpace.exp_zero, one_mul]
  unfold Gam; rw [h0]; unfold logL; rw [logMat_one, map_zero]

theorem expSU_Gam : ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), expSU (Gam p) = expSU p.1 * expSU p.2 := by
  have hc : ContinuousAt (fun p : Lie N × Lie N => NormedSpace.exp p.1.mat * NormedSpace.exp p.2.mat) 0 :=
    contDiff_expProd.continuous.continuousAt
  have h0 : NormedSpace.exp ((0 : Lie N × Lie N).1.mat) * NormedSpace.exp ((0 : Lie N × Lie N).2.mat) = 1 := by
    change NormedSpace.exp (0 : Mat N) * NormedSpace.exp (0 : Mat N) = 1
    rw [NormedSpace.exp_zero, one_mul]
  have := hc.eventually (h0 ▸ (expSU_logL (N := N)))
  filter_upwards [this] with p hp
  exact hp (expSU p.1 * expSU p.2).2

theorem Gam_left : ∀ᶠ a in 𝓝 (0 : Lie N), Gam (a, 0) = a := by
  filter_upwards [logL_exp] with a ha
  unfold Gam
  change logL (NormedSpace.exp a.mat * NormedSpace.exp (0 : Mat N)) = a
  rw [NormedSpace.exp_zero, mul_one, ha]

theorem Gam_right : ∀ᶠ b in 𝓝 (0 : Lie N), Gam (0, b) = b := by
  filter_upwards [logL_exp] with b hb
  unfold Gam
  change logL (NormedSpace.exp (0 : Mat N) * NormedSpace.exp b.mat) = b
  rw [NormedSpace.exp_zero, one_mul, hb]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem exists_chart (N : ℕ) : ∃ (logMat : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (ρ : ℝ), 0 < ρ ∧ (∀ᶠ X in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), logMat (NormedSpace.exp X) = X) ∧
    (∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), NormedSpace.exp (logMat V) = V) ∧
    ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖X‖ < ρ → logMat (NormedSpace.exp X) = X ∧
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logMat (NormedSpace.exp X) := by
  obtain ⟨g, ρ, hρ, h1, h2, h3⟩ := exists_chart_gen (E := Matrix (Fin N) (Fin N) ℂ) NormedSpace.exp
    (fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt) hasStrictFDerivAt_exp_zero
  refine ⟨g, ρ, hρ, h1, ?_, h3⟩
  rw [NormedSpace.exp_zero] at h2
  exact h2

theorem sqrt_le_self_nat (hN : 0 < N) : Real.sqrt N ≤ N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

theorem norm_sub_one_eq (hN : 0 < N) (V : SU N) : ‖mat V - 1‖ = Real.sqrt N * absSU V := by
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [absSU_eq hN]; field_simp

theorem logSeriesSummable (hN : 0 < N) {c : ℝ} (hcN : (N : ℝ) ^ 2 * c ≤ 1)
    (V : SU N) (hV : absSU V < c) : LogSeriesSummable (mat V) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnn : 0 ≤ absSU V := Real.sqrt_nonneg _
  have hr : ‖mat V - 1‖ < 1 := by
    rw [norm_sub_one_eq hN]
    have h1 : Real.sqrt N * absSU V ≤ N * absSU V :=
      mul_le_mul_of_nonneg_right (sqrt_le_self_nat hN) hnn
    have h2 : (N : ℝ) * absSU V < N * c := mul_lt_mul_of_pos_left hV (by linarith)
    nlinarith
  unfold LogSeriesSummable
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left ‖mat V - 1‖ :)
  rw [norm_smul]
  have h1 : ‖(-1 : ℂ) ^ k / ((k : ℂ) + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
      have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos k
    exact div_le_one_of_le₀ this (by linarith)
  calc ‖(-1 : ℂ) ^ k / ((k : ℂ) + 1)‖ * ‖(mat V - 1) ^ (k + 1)‖
      ≤ 1 * ‖mat V - 1‖ ^ (k + 1) :=
        mul_le_mul h1 (norm_pow_le' _ (Nat.succ_pos k)) (norm_nonneg _) zero_le_one
    _ = ‖mat V - 1‖ * ‖mat V - 1‖ ^ k := by rw [one_mul, pow_succ']

theorem norm_mat_le (hN : 0 < N) (A : Lie N) : ‖A.mat‖ ≤ N * ‖A‖ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := lie_norm_sq_frob A
  have h2 : ‖A.mat‖ ^ 2 = N * ‖A‖ ^ 2 := by rw [h]; field_simp
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [h2, mul_pow]
  nlinarith [sq_nonneg ‖A‖]

theorem logRadius_exists (hN : 0 < N) (hD : YMFlow.Facts.Calc.DiagStmt N) :
    ∃ c₁ : ℝ, LogRadius N c₁ := by
  obtain ⟨logMat, ρ, hρ, h1, h2, h3⟩ := exists_chart N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨min (1 / (N : ℝ) ^ 2) (ρ / (2 * N)), ?_⟩
  set c₁ := min (1 / (N : ℝ) ^ 2) (ρ / (2 * N)) with hc₁
  have hc0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hcN : (N : ℝ) ^ 2 * c₁ ≤ 1 := by
    have : c₁ ≤ 1 / (N : ℝ) ^ 2 := min_le_left _ _
    calc (N : ℝ) ^ 2 * c₁ ≤ (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp
  have hc1 : c₁ ≤ 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    nlinarith
  have hcρ : c₁ ≤ ρ / (2 * N) := min_le_right _ _
  refine ⟨hc0, hc1, fun V hV => log_of_small hN hD hc0 hcN V hV,
    fun A hA => log_exp_small hN hc0 hcN A hA, logMat, h1, h2, fun V hV => ?_⟩
  obtain ⟨hmem, hexp, hnorm⟩ := log_of_small hN hD hc0 hcN V hV
  have hnn : 0 ≤ absSU V := Real.sqrt_nonneg _
  have hX : ‖(logSU V).mat‖ < ρ := by
    have h4 := norm_mat_le hN (logSU V)
    have h5 : ‖logSU V‖ ≤ Real.pi / 2 * c₁ := hnorm.trans
      (mul_le_mul_of_nonneg_left hV.le (by positivity))
    have h6 : (N : ℝ) * ‖logSU V‖ ≤ N * (Real.pi / 2 * (ρ / (2 * N))) :=
      mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left hcρ (by positivity))) hN0.le
    have h7 : (N : ℝ) * (Real.pi / 2 * (ρ / (2 * N))) = Real.pi / 4 * ρ := by field_simp; ring
    nlinarith [Real.pi_lt_four]
  have hV' : mat V = NormedSpace.exp (logSU V).mat := by
    conv_lhs => rw [← hexp]
    rfl
  obtain ⟨e1, e2⟩ := h3 _ hX
  refine ⟨logSeriesSummable hN hcN V hV, ?_, ?_⟩
  · change logMat (mat V) = _
    rw [hV']; exact e1
  · change ContDiffAt ℝ _ logMat (mat V)
    rw [hV']; exact e2

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} (P : Pre N)

/-- The weight `c(h) = 1[h⁻¹ ∈ exp B] |det R_h'(0)|`. -/
def cW (h : SU N) : ℝ≥0∞ :=
  {h : SU N | InT P h⁻¹}.indicator (fun h => ENNReal.ofReal |(fderiv ℝ (Rmap P h) 0).det|) h

/-- The weight `a(Y) = |det a(Y)|`. -/
def aW (Y : Lie N) : ℝ≥0∞ := ENNReal.ofReal |(aMap P Y).det|

theorem image_rmap_eq (g : SU N) (E : Set (Lie N)) :
    Rmap P g '' (E ∩ {Y | InT P (g⁻¹ * expSU Y)}) =
      Metric.ball 0 P.r ∩ {X | g * expSU X ∈ expSU '' E} := by
  ext X
  constructor
  · rintro ⟨Y, ⟨hYE, hYD⟩, rfl⟩
    obtain ⟨h1, h2⟩ := rmap_spec P hYD
    refine ⟨by simpa using h1, Y, hYE, ?_⟩
    rw [h2, mul_inv_cancel_left]
  · rintro ⟨hXB, Y, hYE, hY⟩
    have hXr : ‖X‖ < P.r := by simpa using hXB
    have h1 : g⁻¹ * expSU Y = expSU X := by rw [hY, inv_mul_cancel_left]
    have hD : InT P (g⁻¹ * expSU Y) := by rw [h1]; exact P.mem_T X hXr
    refine ⟨Y, ⟨hYE, hD⟩, ?_⟩
    show P.inv ((g⁻¹ * expSU Y : SU N) : Mat N) = X
    rw [h1]
    exact P.inv_exp X hXr

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology MeasureTheory Measure
open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} (P : Pre N)

/-- The two-variable map `(M, Y) ↦ inv (M * exp Y)`. -/
def Qj (p : Mat N × Lie N) : Lie N := P.inv (p.1 * NormedSpace.exp (iota N p.2))

theorem lintegral_exp_slice (S : Set (SU N)) (hS : MeasurableSet S) (X : Lie N) :
    ∫⁻ g, S.indicator (fun _ => (1 : ℝ≥0∞)) (g * expSU X) ∂(haarSU N) = haarSU N S := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : IsMulRightInvariant (haarSU N) := ⟨YMFlow.Lib.Haar.map_mul_right_haar N⟩
  have h1 : (fun g => S.indicator (fun _ => (1 : ℝ≥0∞)) (g * expSU X)) =
      ((fun g => g * expSU X) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext g
    by_cases h : g * expSU X ∈ S <;> simp [Set.indicator, h]
  rw [h1, lintegral_indicator_const (hS.preimage (measurable_mul_const _)), one_mul,
    measure_preimage_mul_right]

theorem ball_half_sub : Metric.ball (0 : Lie N) (P.r / 2) ⊆ Metric.ball 0 P.r :=
  Metric.ball_subset_ball (by linarith [P.r_pos])

/-- The constant `κ`. -/
def kappa : ℝ := (∫⁻ g, cW P g ∂(haarSU N)).toReal / (volume (Metric.ball (0 : Lie N) P.r)).toReal

/-- The density in the exponential chart. -/
def Jfun (Y : Lie N) : ℝ := kappa P * |(aMap P Y).det|

end YMFlow.Lib.SUChart
