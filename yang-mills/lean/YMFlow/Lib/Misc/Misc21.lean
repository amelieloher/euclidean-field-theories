module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor01

/-!
# YMFlow.Lib.Misc.Misc21

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Data.Terms`
- `YMFlow.M1.Proofs.Taylor.Phi`
- `YMFlow.M1.Proofs.F2_6.LogBound`
- `YMFlow.M1.Proofs.F2_6.LogBound2`
- `YMFlow.M1.Proofs.F2_6`
- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.Fluctuation.Sums`
- `YMFlow.M1.Proofs.Fluctuation.Op`
- `YMFlow.M1.Proofs.Fluctuation.Setup`
- `YMFlow.M1.Proofs.Fluctuation.Poly`
- `YMFlow.M1.Proofs.Interpolation.Psd`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
- `YMFlow.M1.Proofs.Fluctuation.Leg2`
- `YMFlow.M2.Proofs.Covariant.Shift`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- The value (order `0`) of a term is at most `|κ| ‖f‖_∞`. -/
theorem termSlice_bound0 {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S]
    (κ : ℝ) (f : Field S (SU N) → ℝ) (Y : Finset (Link S)) (τ : Link S → Link R) (s : ℝ)
    (A : Field R (Lie N)) {k : ℕ} (es : Fin k → Link R) (Xs : Fin k → Lie N) (t0 : Fin k → ℝ) :
    ENNReal.ofReal ‖iteratedFDeriv ℝ 0 (fun t => κ * sliceFn f τ s A es Xs t) t0‖ ≤
      ENNReal.ofReal |κ| * supDeriv f Y 0 := by
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  exact YMFlow.Lib.OneStep.abs_le_supDeriv_zero f Y _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ} {ε : ℝ}

theorem q_one (K : Construction N ε) (i : Dir) : K.q i 1 = 1 := by
  classical
  let Lc : ℕ+ := 1
  let Lf : ℕ+ := ⟨K.b, by have := K.three_le_b; omega⟩
  have h : (Lf : ℕ) = K.b * Lc := by simp [Lf, Lc]
  have h1 := K.Q_one h (fun _ => 0)
  have hp : ∀ p ∈ plaqNear (coarsePos h ((0 : Pt (Torus Lc)), i)) (K.R₀ * K.b),
      absSU (YMFlow.hol (1 : Field (Torus Lf) (SU N)) p) ≤ K.δ₀ := by
    intro p _
    have : YMFlow.hol (1 : Field (Torus Lf) (SU N)) p = 1 := by simp [YMFlow.hol]
    rw [this, YMFlow.Lib.SUChart.absSU_one (by have := K.two_le_N; omega)]
    exact K.δ₀_pos.le
  have h2 := K.Q_flat h 1 (fun _ => 0) ((0 : Pt (Torus Lc)), i) hp
  rw [h1] at h2
  have h3 : translate (coarseZ K.b (liftPt (0 : Pt (Torus Lc)))) (periodic Lf (1 : Field (Torus Lf) (SU N))) = 1 := by
    funext e; rfl
  rw [h3] at h2
  exact h2.symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace Filter Topology Set
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The logarithm near `1`, as an analytic map. -/
def logG (N : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) : Lie N :=
  YMFlow.Lib.SUChart.skewL_F2_6 N (FormalMultilinearSeries.ofScalarsSum (E := Matrix (Fin N) (Fin N) ℂ) logCoef (V - 1))

theorem logSU_eq (U : SU N) : logSU U = logG N (U : Matrix (Fin N) (Fin N) ℂ) := by
  unfold logSU logG
  rw [logSeries_eq]
  rfl

theorem contDiffAt_logG (n : WithTop ℕ∞) {V : Matrix (Fin N) (Fin N) ℂ} (hV : ‖V - 1‖ < 1) :
    ContDiffAt ℝ n (logG N) V :=
  (YMFlow.Lib.SUChart.skewL_F2_6 N).contDiff.contDiffAt.comp V
    ((analyticAt_logSum hV).contDiffAt.comp V (contDiffAt_id.sub contDiffAt_const))

/-- `φ(t) = exp (s (A + t)) exp (-s A)`. -/
def phi (N : ℕ) (s : ℝ) (A t : Lie N) : Matrix (Fin N) (Fin N) ℂ :=
  exp (scaleMat N s (A + t)) * exp (scaleMat N (-s) A)

theorem logSU_comp (s : ℝ) (A t : Lie N) :
    logSU (expSU (s • (A + t)) * expSU (-(s • A))) = logG N (phi N s A t) := by
  rw [logSU_eq]
  have h : (-(s • A)).mat = scaleMat N (-s) A := by
    show -(s • A.mat) = (-s) • A.mat
    rw [neg_smul]
  show logG N (exp (s • (A + t)).mat * exp (-(s • A)).mat) = _
  rw [h]
  rfl

theorem contDiff_phi (n : WithTop ℕ∞) (s : ℝ) (A : Lie N) : ContDiff ℝ n (phi N s A) := by
  unfold phi
  have h : ContDiff ℝ n (fun t : Lie N => exp (scaleMat N s (A + t))) :=
    (contDiff_exp n).comp ((scaleMat N s).contDiff.comp (contDiff_const.add contDiff_id))
  exact h.mul contDiff_const

theorem phi_zero (s : ℝ) (A : Lie N) : phi N s A 0 = 1 := by
  unfold phi
  rw [add_zero]
  exact exp_scale_mul_neg s A

theorem norm_phi_sub_one_le {s : ℝ} (hs : 0 ≤ s) (A t : Lie N) :
    ‖phi N s A t - 1‖ ≤ Real.sqrt N * s * ‖t‖ := by
  have h1 : phi N s A t - 1 = (exp (scaleMat N s (A + t)) - exp (scaleMat N s A)) *
      exp (scaleMat N (-s) A) := by
    unfold phi
    rw [sub_mul, exp_scale_mul_neg]
  have hu : exp (scaleMat N (-s) A) * star (exp (scaleMat N (-s) A)) = 1 := by
    have : scaleMat N (-s) A = (-s) • A.mat := rfl
    exact (exp_smul_star_mul (A.mat) (YMFlow.Lib.SUChart.lie_star A) (-s)).2
  have hu' : exp (scaleMat N (-s) A) * star (exp (scaleMat N (-s) A)) = 1 := hu
  rw [h1, frob_mul_unitary_right hu']
  have hmem : ∀ B : Lie N, scaleMat N s B ∈ lieSub N := fun B => s • B |>.2
  have := YMFlow.Lib.Misc.norm_exp_sub_le_F2_6 (hmem A) (hmem (A + t))
  refine this.trans ?_
  have e : scaleMat N s (A + t) - scaleMat N s A = scaleMat N s t := by
    rw [map_add]; abel
  rw [e, norm_scaleMat_apply hs]

theorem mapsTo_phi {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : Lie N) :
    Set.MapsTo (phi N s A) (Metric.ball (0 : Lie N) (1 / (Real.sqrt N + 1)))
      (Metric.ball (1 : Matrix (Fin N) (Fin N) ℂ) 1) := by
  intro t ht
  rw [mem_ball_zero_iff] at ht
  rw [mem_ball_iff_norm]
  refine (norm_phi_sub_one_le hs0 A t).trans_lt ?_
  have hq : 0 < Real.sqrt N + 1 := by positivity
  have h2 : ‖t‖ * (Real.sqrt N + 1) < 1 := by
    rwa [lt_div_iff₀ hq] at ht
  have h3 : Real.sqrt N * s * ‖t‖ ≤ Real.sqrt N * ‖t‖ := by
    have : 0 ≤ Real.sqrt N * ‖t‖ := by positivity
    nlinarith
  nlinarith [Real.sqrt_nonneg (N : ℝ), norm_nonneg t]

theorem norm_iteratedFDeriv_phi_le {s : ℝ} (hs : 0 ≤ s) (A : Lie N) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (phi N s A) 0‖ ≤ (Real.sqrt N * s) ^ i := by
  have hc : exp (scaleMat N (-s) A) * star (exp (scaleMat N (-s) A)) = 1 :=
    (exp_smul_star_mul (A.mat) (YMFlow.Lib.SUChart.lie_star A) (-s)).2
  have hphi : phi N s A = rightMul (exp (scaleMat N (-s) A)) ∘
      (fun t : Lie N => (fun B : Lie N => exp (s • B.mat)) (A + t)) := rfl
  have hg : ContDiff ℝ i (fun t : Lie N => (fun B : Lie N => exp (s • B.mat)) (A + t)) :=
    (contDiff_expScale i s).comp (contDiff_const.add contDiff_id)
  rw [hphi]
  have h := (rightMul (exp (scaleMat N (-s) A))).iteratedFDeriv_comp_left (i := i) (x := 0)
    hg.contDiffAt le_rfl
  have e : iteratedFDeriv ℝ i (fun t : Lie N => (fun B : Lie N => exp (s • B.mat)) (A + t)) 0 =
      iteratedFDeriv ℝ i (fun B : Lie N => exp (s • B.mat)) A := by
    have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun B : Lie N => exp (s • B.mat)) i A 0
    rwa [add_zero] at this
  refine (le_of_eq (congrArg norm h)).trans ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun Xs => ?_
  refine (norm_rightMul_apply_le hc _).trans ?_
  rw [e]
  exact norm_iteratedFDeriv_expScale_le hs A hi Xs

theorem contDiffAt_logG_phi (n : WithTop ℕ∞) (s : ℝ) (A : Lie N) :
    ContDiffAt ℝ n (fun t : Lie N => logG N (phi N s A t)) 0 := by
  have h1 : ‖phi N s A 0 - 1‖ < 1 := by rw [phi_zero]; simp
  exact (contDiffAt_logG n h1).comp 0 (contDiff_phi n s A).contDiffAt

theorem norm_iteratedFDeriv_logG_phi_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : Lie N) (j : ℕ)
    {C : ℝ}
    (hC : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i (logG N) 1‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun t : Lie N => logG N (phi N s A t)) 0‖ ≤
      j.factorial * C * (Real.sqrt N * s) ^ j := by
  set B : Set (Lie N) := Metric.ball (0 : Lie N) (1 / (Real.sqrt N + 1)) with hB
  set T : Set (Matrix (Fin N) (Fin N) ℂ) := Metric.ball 1 1 with hT
  have hBo : IsOpen B := Metric.isOpen_ball
  have hTo : IsOpen T := Metric.isOpen_ball
  have h0B : (0 : Lie N) ∈ B := Metric.mem_ball_self (by positivity)
  have hg : ContDiffOn ℝ j (logG N) T := fun V hV =>
    (contDiffAt_logG j (by
      have h : V ∈ Metric.ball (1 : Matrix (Fin N) (Fin N) ℂ) 1 := hV
      rwa [mem_ball_iff_norm] at h)).contDiffWithinAt
  have hf : ContDiffOn ℝ j (phi N s A) B := (contDiff_phi j s A).contDiffOn
  have key := norm_iteratedFDerivWithin_comp_le (n := j) (x := 0) (N := (j : WithTop ℕ∞)) hg hf
    le_rfl hTo.uniqueDiffOn hBo.uniqueDiffOn (mapsTo_phi hs0 hs1 A) h0B (C := C)
    (D := Real.sqrt N * s) (fun i hi => by
      rw [phi_zero, iteratedFDerivWithin_of_isOpen i hTo (by simp [hT])]
      exact hC i hi) (fun i hi1 hi2 => by
      rw [iteratedFDerivWithin_of_isOpen i hBo h0B]
      exact norm_iteratedFDeriv_phi_le hs0 A hi1)
  rwa [iteratedFDerivWithin_of_isOpen j hBo h0B] at key

/-- The bound for the `j`-th derivative of `t ↦ log (exp (s (A + t)) exp (-s A))` at `0`. -/
theorem log_bound (j : ℕ) (_hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ j (fun t : Lie N => logSU (expSU (s • (A + t)) * expSU (-(s • A)))) 0 ∧
      ‖iteratedFDeriv ℝ j (fun t : Lie N => logSU (expSU (s • (A + t)) * expSU (-(s • A)))) 0‖ ≤
        C * s ^ j := by
  set C₀ : ℝ := ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (logG N) 1‖ with hC₀
  have hC : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i (logG N) 1‖ ≤ C₀ + 1 := fun i hi => by
    have := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (logG N) 1‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨j.factorial * (C₀ + 1) * (Real.sqrt N + 1) ^ j, by positivity, fun s hs0 hs1 A => ?_⟩
  have hF : (fun t : Lie N => logSU (expSU (s • (A + t)) * expSU (-(s • A)))) =
      fun t : Lie N => logG N (phi N s A t) := funext fun t => logSU_comp s A t
  rw [hF]
  refine ⟨contDiffAt_logG_phi j s A, ?_⟩
  refine (norm_iteratedFDeriv_logG_phi_le hs0.le hs1 A j hC).trans ?_
  have h1 : Real.sqrt N ^ j ≤ (Real.sqrt N + 1) ^ j := by gcongr; linarith
  have hp : 0 ≤ (j.factorial : ℝ) * (C₀ + 1) := by positivity
  have hsj : 0 ≤ s ^ j := by positivity
  calc (j.factorial : ℝ) * (C₀ + 1) * (Real.sqrt N * s) ^ j
      = ((j.factorial : ℝ) * (C₀ + 1)) * (Real.sqrt N ^ j) * s ^ j := by rw [mul_pow]; ring
    _ ≤ ((j.factorial : ℝ) * (C₀ + 1)) * ((Real.sqrt N + 1) ^ j) * s ^ j := by gcongr
    _ = _ := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow Facts

theorem expBounds (N : ℕ) : Calc.ExpBoundsStmt N := by
  refine ⟨expDeriv N, fun j hj => ⟨fun s hs A => ⟨?_, fun Xs hXs => ?_⟩, log_bound j hj⟩⟩
  · exact (contDiff_expScale j s).contDiffAt
  · refine (norm_iteratedFDeriv_expScale_le hs.le A hj Xs).trans ?_
    have h : ∏ i, ‖Xs i‖ ≤ 1 := Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => hXs i
    have h0 : 0 ≤ (Real.sqrt N * s) ^ j := by positivity
    exact mul_le_of_le_one_right h0 h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

/-- The component `i` of a summable real field, as an element of `ℓ²`. -/
def aseq (A : Field ℤ ℝ) (hA : Summable fun e => |A e|) (i : Dir) : FourierSeq :=
  ⟨fun x => (A (x, i) : ℂ), by
    have : Memℓp (fun x : Pt ℤ => (A (x, i) : ℂ)) 1 :=
      memℓp_gen (by simpa using YMFlow.Lib.Series.summable_dir hA i)
    exact this.of_exponent_ge (by norm_num)⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem kact_bound {β γ : Type} {X : β → γ → ℝ} {S : ℝ} (hX : RowB X S) {A : γ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hA : ∀ j, |A j| ≤ a) (i : β) :
    Summable (fun j => |X i j * A j|) ∧ |kact X A i| ≤ S * a := by
  have hs := summable_mul_of_bdd (hX i).1 hA
  refine ⟨hs, ?_⟩
  calc |kact X A i| ≤ ∑' j, |X i j * A j| := YMFlow.Lib.Series.abs_tsum_le hs
    _ ≤ ∑' j, |X i j| * a := Summable.tsum_le_tsum
        (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA j) (abs_nonneg _)) hs
        ((hX i).1.mul_right a)
    _ = (∑' j, |X i j|) * a := tsum_mul_right
    _ ≤ S * a := mul_le_mul_of_nonneg_right (hX i).2 ha

/-- Schur: a kernel with bounded row and column sums maps square summable functions to square
summable functions, `Σ (XA)² ≤ S S' Σ A²`. -/
theorem kact_sq {β γ : Type} {X : β → γ → ℝ} {S S' : ℝ} (hS : 0 ≤ S) (hX : RowB X S)
    (hX' : RowB (ktr X) S') {A : γ → ℝ} (hA : Summable fun j => A j ^ 2) :
    Summable (fun i => kact X A i ^ 2) ∧ ∑' i, kact X A i ^ 2 ≤ S * S' * ∑' j, A j ^ 2 := by
  set Q := ∑' j, A j ^ 2
  have hQ : 0 ≤ Q := tsum_nonneg fun _ => sq_nonneg _
  -- pointwise Cauchy–Schwarz
  have hrow : ∀ i, Summable (fun j => |X i j| * A j ^ 2) := fun i =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (abs_le_of_sq_summable hA j) (abs_nonneg _))
      ((hX i).1.mul_right Q)
  have hpt : ∀ i, kact X A i ^ 2 ≤ S * ∑' j, |X i j| * A j ^ 2 := by
    intro i
    obtain ⟨hs, hcs⟩ := sq_tsum_le (w := fun j => |X i j|) (a := A) (fun _ => abs_nonneg _)
      (hX i).1 (hrow i)
    have h1 : |kact X A i| ≤ ∑' j, |X i j| * |A j| := by
      unfold kact
      refine (YMFlow.Lib.Series.abs_tsum_le ?_).trans_eq ?_
      · exact (hs.congr fun j => by rw [abs_mul])
      · exact tsum_congr fun j => by rw [abs_mul]
    have h2 : 0 ≤ ∑' j, |X i j| * A j ^ 2 := tsum_nonneg fun j => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc kact X A i ^ 2 = |kact X A i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑' j, |X i j| * |A j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑' j, |X i j|) * ∑' j, |X i j| * A j ^ 2 := hcs
      _ ≤ S * ∑' j, |X i j| * A j ^ 2 := mul_le_mul_of_nonneg_right (hX i).2 h2
  -- sum over `i`, exchanging the order
  obtain ⟨-, hsum, hcomm⟩ := tsum_comm_nonneg (f := fun i j => |X i j| * A j ^ 2)
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun j => (hX' j).1.mul_right _)
    (Summable.of_nonneg_of_le (fun j => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun j => by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hX' j).2 (sq_nonneg _))
      (hA.mul_left S'))
  have hb : ∑' j, ∑' i, |X i j| * A j ^ 2 ≤ S' * Q := by
    calc ∑' j, ∑' i, |X i j| * A j ^ 2 ≤ ∑' j, S' * A j ^ 2 := by
          refine Summable.tsum_le_tsum (fun j => ?_) ?_ (hA.mul_left S')
          · rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hX' j).2 (sq_nonneg _)
          · exact Summable.of_nonneg_of_le
              (fun j => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
              (fun j => by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hX' j).2 (sq_nonneg _))
              (hA.mul_left S')
      _ = S' * Q := tsum_mul_left
  have hsq : Summable (fun i => kact X A i ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt (hsum.mul_left S)
  refine ⟨hsq, ?_⟩
  calc ∑' i, kact X A i ^ 2 ≤ ∑' i, S * ∑' j, |X i j| * A j ^ 2 :=
        Summable.tsum_le_tsum hpt hsq (hsum.mul_left S)
    _ = S * ∑' j, ∑' i, |X i j| * A j ^ 2 := by rw [tsum_mul_left, hcomm]
    _ ≤ S * (S' * Q) := mul_le_mul_of_nonneg_left hb hS
    _ = S * S' * Q := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι κ : Type}

theorem kact_memℓp (X : ι → ι → ℝ) {S S' : ℝ} (hS : 0 ≤ S) (hX : RowB X S)
    (hX' : RowB (ktr X) S') (x : L2 ι) : Memℓp (kact X x) 2 :=
  memℓp_two_iff.2 (kact_sq hS hX hX' (L2.summable_sq x)).1

theorem kact_add (X : ι → κ → ℝ) {S : ℝ} (hX : RowB X S) (x y : κ → ℝ) {a a' : ℝ} (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (hx : ∀ j, |x j| ≤ a) (hy : ∀ j, |y j| ≤ a') (i : ι) :
    kact X (x + y) i = kact X x i + kact X y i := by
  unfold kact
  rw [← Summable.tsum_add (kact_bound hX ha hx i).1.of_abs (kact_bound hX ha' hy i).1.of_abs]
  exact tsum_congr fun j => by simp [mul_add]

/-- The bounded operator of a Schur kernel. -/
def kop (X : ι → ι → ℝ) {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') (hX : RowB X S)
    (hX' : RowB (ktr X) S') : L2 ι →L[ℝ] L2 ι :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨kact X x, kact_memℓp X hS hX hX' x⟩
      map_add' := fun x y => by
        ext i
        exact kact_add X hX x y (norm_nonneg x) (norm_nonneg y) (L2.abs_le x) (L2.abs_le y) i
      map_smul' := fun c x => by
        ext i
        exact kact_smul X c x i }
    (Real.sqrt (S * S')) fun x => by
      show ‖(⟨kact X x, kact_memℓp X hS hX hX' x⟩ : L2 ι)‖ ≤ Real.sqrt (S * S') * ‖x‖
      have h1 := (kact_sq hS hX hX' (L2.summable_sq x)).2
      have h2 : ‖(⟨kact X x, kact_memℓp X hS hX hX' x⟩ : L2 ι)‖ ^ 2 = ∑' i, kact X x i ^ 2 :=
        L2.norm_sq _
      rw [← L2.norm_sq x] at h1
      rw [← h2] at h1
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul
        (mul_nonneg hS hS')]
      exact Real.sqrt_le_sqrt h1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι κ : Type}
variable (X : ι → ι → ℝ) {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') (hX : RowB X S)
  (hX' : RowB (ktr X) S')

theorem inner_kop (x y : L2 ι) :
    inner ℝ y (kop X hS hS' hX hX' x) = ∑' i, y i * kact X x i := by
  rw [L2.inner_eq]; rfl

theorem kop_symm (hsym : ∀ i j, X i j = X j i) (x y : L2 ι) :
    inner ℝ (kop X hS hS' hX hX' x) y = inner ℝ x (kop X hS hS' hX hX' y) := by
  rw [real_inner_comm, inner_kop, inner_kop]
  obtain ⟨-, -, h⟩ := pair_swap hX hX' (L2.summable_sq x) (L2.summable_sq y)
  rw [h]
  refine tsum_congr fun j => ?_
  have : kact (ktr X) y j = kact X y j := by
    unfold kact ktr; exact tsum_congr fun i => by rw [hsym]
  rw [this, mul_comm]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.Setup

open YMFlow
variable {p : BlockParams} {K : Kern}

/-- Fields: the action of a kernel. -/
theorem act_eq (X : Kern) {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') (hX : RowB X S)
    (hX' : RowB (ktr X) S') (A : Field ℤ ℝ) (hA : Memℓ2 A) :
    X.act A = ⇑(kop X hS hS' hX hX' (ofF A hA)) := by
  funext e
  simp only [Kern.act, smul_eq_mul]
  rfl

end YMFlow.Lib.Misc.Setup

namespace YMFlow.Lib.Misc

open YMFlow

/-- A symmetric Schur kernel with `η‖curl A‖² ≤ ⟨A,KA⟩ ≤ η⁻¹‖curl A‖²` vanishes on gradients. -/
theorem vanishes_on_grad {K : Kern} {η S : ℝ} (hη : 0 < η) (hS : 0 ≤ S) (hsym : K.IsSymm) (hrow : RowB K S)
    (hcol : RowB (ktr K) S)
    (hq : ∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A ∧ K.quad A ≤ η⁻¹ * curlSq A) :
    K.VanishesOnGrad := by
  classical
  intro φ e
  set Kop := kop K hS hS hrow hcol
  have hquad : ∀ A : Link ℤ →₀ ℝ, K.quad A = inner ℝ (ofF A (YMFlow.Lib.Poly.memℓ2_finsupp A))
      (Kop (ofF A (YMFlow.Lib.Poly.memℓ2_finsupp A))) := fun A => by
    rw [← Kern.pair_eq_quad, Kern.pair, Setup.act_eq K hS hS hrow hcol _ (YMFlow.Lib.Poly.memℓ2_finsupp A),
      l2inner_eq _ _ (YMFlow.Lib.Poly.memℓ2_finsupp A) (memℓ2_coe _)]
    rfl
  set A := gradFin φ
  have hcA : curlSq A = 0 := by
    unfold curlSq
    refine Finset.sum_eq_zero fun q _ => ?_
    have : (⇑A : Field ℤ ℝ) = grad ⇑φ := by
      funext e'; simp [A, gradFin, Finsupp.onFinset_apply]
    rw [this, YMFlow.Lib.Poly.curl_grad']; ring
  have hQ0 : K.quad A = 0 := le_antisymm (by have := (hq A).2; rw [hcA, mul_zero] at this; exact this)
    (by have := (hq A).1; rw [hcA, mul_zero] at this; exact this)
  have hcs : ∀ B : Link ℤ →₀ ℝ, 0 ≤ K.quad B := fun B =>
    le_trans (mul_nonneg hη.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hq B).1
  set a := ofF A (YMFlow.Lib.Poly.memℓ2_finsupp A)
  set u : LL := lp.single 2 e 1
  have hsym' : ∀ x y : LL, inner ℝ (Kop x) y = inner ℝ x (Kop y) := kop_symm _ _ _ _ _ hsym
  set L := inner ℝ u (Kop a)
  set c := inner ℝ u (Kop u)
  have hexp : ∀ t : ℝ, 0 ≤ 2 * t * L + t ^ 2 * c := fun t => by
    set B : Link ℤ →₀ ℝ := A + t • Finsupp.single e (1 : ℝ)
    have h := hcs B
    rw [hquad] at h
    have he : ofF ⇑B (YMFlow.Lib.Poly.memℓ2_finsupp B) = a + t • u := by
      ext e'
      rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, ofF_apply, ofF_apply]
      simp only [B, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, u,
        lp.single_apply, Finsupp.single_eq_pi_single]
    rw [he, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left] at h
    have hQ : inner ℝ a (Kop a) = 0 := by rw [← hquad]; exact hQ0
    have hLa : inner ℝ a (Kop u) = L := by rw [← hsym' a u, real_inner_comm]
    have hLb : inner ℝ u (Kop a) = L := rfl
    rw [hQ, hLa, hLb] at h
    nlinarith
  have hL : L = 0 := by
    have h1 := hexp (-L / (|c| + 1))
    have hc1 : 0 < |c| + 1 := by positivity
    have h2 : c ≤ |c| := le_abs_self c
    rw [div_pow, neg_sq] at h1
    have h3 : 0 ≤ (-2 * L ^ 2 * (|c| + 1) + L ^ 2 * c) / (|c| + 1) ^ 2 := by
      convert h1 using 1; field_simp
    rw [le_div_iff₀ (by positivity), zero_mul] at h3
    nlinarith [sq_nonneg L]
  have hL' : L = ∑' e', K e e' * gradFin φ e' := by
    simp only [L, u, a]
    rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one]
    rfl
  rw [← hL', hL]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped Matrix
variable {N : ℕ} {ε : ℝ}

theorem gammaT_posSemidef (p : BlockParams) (Lc Lf : ℕ+) (K : Kern)
    (h : (stepMatT p Lc Lf K).PosDef) :
    (Matrix.of (gammaT p Lc Lf K) : Matrix (Link (Torus Lf)) (Link (Torus Lf)) ℝ).PosSemidef := by
  classical
  have hinv := h.inv
  have hH := hinv.isHermitian
  have hsymm : ∀ f f', (stepMatT p Lc Lf K)⁻¹ f f' = (stepMatT p Lc Lf K)⁻¹ f' f := fun f f' => by
    have := hH.apply f f'
    simpa using this.symm
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext fun e e' => ?_
    simp only [Matrix.of_apply, star_trivial, gammaT]
    by_cases h1 : ¬ inTreeT p.b e ∧ ¬ inTreeT p.b e'
    · rw [dif_pos h1, dif_pos ⟨h1.2, h1.1⟩]
      exact hsymm _ _
    · rw [dif_neg h1, dif_neg (fun h2 => h1 ⟨h2.2, h2.1⟩)]
  · have h2 := hinv.posSemidef.dotProduct_mulVec_nonneg (fun f : FreeT p.b Lf => x f.1)
    have key : star x ⬝ᵥ (Matrix.of (gammaT p Lc Lf K) *ᵥ x) =
        star (fun f : FreeT p.b Lf => x f.1) ⬝ᵥ ((stepMatT p Lc Lf K)⁻¹ *ᵥ fun f => x f.1) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Pi.star_apply]
      rw [YMFlow.Lib.Series.sum_free p.b]
      · refine Finset.sum_congr rfl fun f _ => ?_
        congr 1
        rw [YMFlow.Lib.Series.sum_free p.b]
        · refine Finset.sum_congr rfl fun f' _ => ?_
          simp [gammaT, f.2, f'.2]
        · intro e he; simp [gammaT, he]
      · intro e he
        simp [gammaT, he]
    rw [key]
    exact h2

theorem gamma_psd {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K)
    (hKF : KForm.Stmt N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    (covMatT (N := N) (F.GammaL m hm1)).PosSemidef :=
  covMatT_posSemidef _ (gammaT_posSemidef _ _ _ _ (stepMat_posDef hFl hKF F m hm1))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow

/-- The weighted column sums of a kernel with `‖K‖_ν ≤ C`. -/
theorem wcol {K : Kern} {ν C : ℝ} (hC : 0 ≤ C) (hK : K.wnorm ν ≤ ENNReal.ofReal C) (e : Link ℤ) :
    Summable (fun e' => Real.exp (ν * ldist e' e) * |K e' e|) ∧
      ∑' e', Real.exp (ν * ldist e' e) * |K e' e| ≤ C := by
  refine YMFlow.Lib.Series.real_of_ennreal_tsum (fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hC ?_
  refine le_trans ?_ hK
  unfold Kern.wnorm
  refine le_trans ?_ (le_iSup _ e)
  refine le_trans ?_ (le_max_right _ _)
  exact le_of_eq (tsum_congr fun e' => (ofReal_exp_mul_nnnorm _ _).symm)

theorem colB_of_wnorm {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) : RowB (ktr K) C := fun e => by
  obtain ⟨hs, hle⟩ := wcol hC hK e
  have h1 : Summable fun e' => |K e' e| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e' => abs_le_exp_mul_abs hν _ _) hs
  exact ⟨h1, (Summable.tsum_le_tsum (fun e' => abs_le_exp_mul_abs hν _ _) h1 hs).trans hle⟩

theorem rowB_of_wnorm {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) : RowB K C := fun e => by
  obtain ⟨hs, hle⟩ := YMFlow.Lib.OneStep.wrow hC hK e
  have h1 : Summable fun e' => |K e e'| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e' => abs_le_exp_mul_abs hν _ _) hs
  exact ⟨h1, (Summable.tsum_le_tsum (fun e' => abs_le_exp_mul_abs hν _ _) h1 hs).trans hle⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KData

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

def ofClass {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K) :
    KData K where
  S := η⁻¹
  hS := (inv_pos.2 hη).le
  row := rowB_of_wnorm hν.le (inv_pos.2 hη).le hK.2.2.1
  col := colB_of_wnorm hν.le (inv_pos.2 hη).le hK.2.2.1
  symm := hK.1
  vog := vanishes_on_grad hη (inv_pos.2 hη).le hK.1 (rowB_of_wnorm hν.le (inv_pos.2 hη).le hK.2.2.1)
    (colB_of_wnorm hν.le (inv_pos.2 hη).le hK.2.2.1) hK.2.2.2
  psd A := by
    have h1 := (hK.2.2.2 A).1
    have h2 : 0 ≤ curlSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith

end YMFlow.Lib.Misc.KData

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem legHyp {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K) :
    Legendre.Hyp η K := by
  set G := KData.ofClass hη hν hK
  exact ⟨hK.1, hK.2.1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wnorm0_le G.row G.col), G.vog,
    fun A => (hK.2.2.2 A).1⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Set Function Complex YMFlow

theorem shift_one {c : ℝ} {f : (Fin 4 → ℂ) → ℂ} (hc : 0 < c)
    (hf : YMFlow.Facts.IsSepHolo f {k | ∀ i, |(k i).im| < c})
    (hper : ∀ k, (∀ i, |(k i).im| < c) → ∀ i, f (k + Pi.single i (2 * Real.pi : ℂ)) = f k)
    (b : Fin 4 → ℝ) (hb : ∀ i, |b i| < c) (j : Fin 4) {s : ℝ} (hs : |s| < c) :
    ∫ k in kbox, f (cvec k (update b j s)) = ∫ k in kbox, f (cvec k (update b j 0)) := by
  have hbu : ∀ t : ℝ, |t| < c → ∀ i, |update b j t i| < c := by
    intro t ht i
    by_cases hi : i = j
    · subst hi; simpa using ht
    · rw [update_of_ne hi]; exact hb i
  have e : kbox = Set.Icc (fun _ : Fin 4 => -Real.pi) (fun _ => Real.pi) := rfl
  rw [e, integral_cube_split j _ (by rw [← e]; exact integrableOn_cvec hf (hbu s hs)),
    integral_cube_split j _ (by rw [← e]; exact integrableOn_cvec hf (hbu 0 (by simpa using hc)))]
  refine setIntegral_congr_fun measurableSet_Icc (fun k' _ => ?_)
  simp only [slice_eq]
  apply YMFlow.Lib.Taylor.slice_shift hf hper _ j _ hs (by simpa using hc)
  intro i hi
  simpa [cvec, hi] using hb i

end YMFlow.Lib.Misc
