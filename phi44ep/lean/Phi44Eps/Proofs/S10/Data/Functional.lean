module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Statements.S1112.ScalingStatements
public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.Tilted
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.PathPosed.FreeMean

/-!
# The functional `W_R` on `C_c(ℝ³)`

Paper `paper/phi44eps.tex`, Step 2 of the proof of Proposition 10.1 (line 3526) and the proof of Lemma 10.3 (line 3540).

* `abs_runningW_sub_le`: `|W_R(f) - W_R(f')| ≤ B sup |f - f'|` for functions that are bounded by `M` and vanish outside a cube, with a constant `B` that depends on the cube, on `M` and on `χ̄_R`. The proof does not use the
  derivative: `W_R` is convex, `W_R ≥ 0`, and `W_R(p) ≤ ½⟨|p^R|, G_R |p^R|⟩` (e.ferro.gauss).
* `runningW_translate`: `W_R` does not change if the function is translated by a point of `R⁻¹ℤ³`.
* `hasDerivAt_runningW`: the derivative of `t ↦ W_R(tq)` is `dW_R(tq)[q]`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedData

open GrowingSource LogZ ScalingMoments

variable {ε : ℝ} {g : ℝ≥0∞} {lam R a M δ : ℝ} {f f' q : Space → ℝ}

private theorem range_eps (hp : IsFlowParam ε g lam) : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩

private theorem kernel (hp : IsFlowParam ε g lam) (hR : 0 < R) : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) :=
  FlowSeries.isInteractionKernel_cutKernel (range_eps hp) lam hR

private theorem expMoments (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : HasExpMoments (cutLaw ε g lam R 0) :=
  (cutLaw_exists (range_eps hp) hp.2.2 hR hχ (h := 0) ⟨0, fun x => by simp⟩).2

private theorem runningW_eq (hf : SupportedInCube a f) (hR : 1 ≤ R) :
    runningW ε g lam R f = Real.log (∫ φ, Real.exp (linearSum (testBox a R) (unitSource ε R f) φ) ∂cutLaw ε g lam R 0) := by
  have h (φ : Field) : fieldPairing (unitSource ε R f) φ = linearSum (testBox a R) (unitSource ε R f) φ :=
    fieldPairing_eq_linearSum (fun x hx => unitSource_eq_zero hf hR hx) φ
  simp only [runningW, h]

/-! ### Three properties of `log E[e^X]` -/

section Law

variable {μ : Measure Field} (hμ : HasExpMoments μ) (S : Finset Site) (u v : Field)
include hμ

private theorem laplace_pos : 0 < ∫ φ, Real.exp (linearSum S u φ) ∂μ := by
  have := hμ.1
  exact integral_exp_pos ((isLocal_exp_linearSum S u).integrable hμ)

private theorem log_nonneg_of_mean (h0 : ∀ x, ∫ φ, φ x ∂μ = 0) : 0 ≤ Real.log (∫ φ, Real.exp (linearSum S u φ) ∂μ) := by
  have := hμ.1
  refine Real.log_nonneg ?_
  have h1 : ∫ φ, linearSum S u φ ∂μ = 0 := by
    simp only [linearSum]
    rw [integral_finsetSum _ fun x _ => ((isLocal_apply x).integrable hμ).const_mul _]
    simp [integral_const_mul, h0]
  have hi := (isLocal_linearSum S u).integrable hμ
  calc (1 : ℝ) = ∫ φ, (linearSum S u φ + 1) ∂μ := by rw [integral_add hi (integrable_const _), h1]; simp
    _ ≤ _ := integral_mono (hi.add (integrable_const _)) ((isLocal_exp_linearSum S u).integrable hμ) fun φ => Real.add_one_le_exp _

/-- `X ↦ log E[e^X]` is convex. -/
private theorem log_convex (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.log (∫ φ, Real.exp (linearSum S (fun x => (1 - δ) * u x + δ * v x) φ) ∂μ) ≤
    (1 - δ) * Real.log (∫ φ, Real.exp (linearSum S u φ) ∂μ) + δ * Real.log (∫ φ, Real.exp (linearSum S v φ) ∂μ) := by
  have hu := laplace_pos hμ S u
  have hv := laplace_pos hμ S v
  have iu := (isLocal_exp_linearSum S u).integrable hμ
  have iv := (isLocal_exp_linearSum S v).integrable hμ
  set A := ∫ φ, Real.exp (linearSum S u φ) ∂μ
  set B := ∫ φ, Real.exp (linearSum S v φ) ∂μ
  rw [Real.log_le_iff_le_exp (laplace_pos hμ S _)]
  set c := (1 - δ) * Real.log A + δ * Real.log B
  have key (φ : Field) : Real.exp (linearSum S (fun x => (1 - δ) * u x + δ * v x) φ) ≤
      Real.exp c * ((1 - δ) * (A⁻¹ * Real.exp (linearSum S u φ)) + δ * (B⁻¹ * Real.exp (linearSum S v φ))) := by
    have e : linearSum S (fun x => (1 - δ) * u x + δ * v x) φ = c + ((1 - δ) * (linearSum S u φ - Real.log A) + δ * (linearSum S v φ - Real.log B)) := by
      have e1 : linearSum S (fun x => (1 - δ) * u x + δ * v x) φ = (1 - δ) * linearSum S u φ + δ * linearSum S v φ := by
        simp only [linearSum, add_mul, sum_add_distrib, mul_sum, mul_assoc]
      rw [e1]; ring
    have h2 := convexOn_exp.2 (Set.mem_univ (linearSum S u φ - Real.log A)) (Set.mem_univ (linearSum S v φ - Real.log B)) (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul] at h2
    rw [e, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (h2.trans_eq ?_) (Real.exp_pos _).le
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hu, Real.exp_log hv]
    ring
  refine (integral_mono ((isLocal_exp_linearSum S _).integrable hμ) ((((iu.const_mul _).const_mul _).add ((iv.const_mul _).const_mul _)).const_mul _) key).trans_eq ?_
  rw [integral_const_mul]
  have e2 : ∫ φ, ((1 - δ) * (A⁻¹ * Real.exp (linearSum S u φ)) + δ * (B⁻¹ * Real.exp (linearSum S v φ))) ∂μ = 1 := by
    rw [integral_add ((iu.const_mul _).const_mul _) ((iv.const_mul _).const_mul _)]
    simp only [integral_const_mul]
    change (1 - δ) * (A⁻¹ * A) + δ * (B⁻¹ * B) = 1
    rw [inv_mul_cancel₀ hu.ne', inv_mul_cancel₀ hv.ne']
    ring
  simp only [Pi.add_apply]
  rw [e2, mul_one]

end Law

/-! ### The bound in the supremum norm -/

/-- `W_R(p) ≤ C χ̄_R` (e.ferro.gauss). -/
private theorem runningW_le (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hf : SupportedInCube a f) (hM : ∀ x, |f x| ≤ M) :
    runningW ε g lam R f ≤ 27 * max a 1 ^ 3 * M ^ 2 * scaledChi ε g lam R := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hμ := expMoments hp hR0 hχ
  have hG (x : Site) : 0 ≤ twoPoint (cutLaw ε g lam R 0) x := FlowRunning.twoPoint_nonneg hp hR0 x
  have hS : Summable (twoPoint (cutLaw ε g lam R 0)) := by
    have h := ENNReal.summable_toReal hχ.ne
    simpa only [ENNReal.toReal_ofReal (hG _)] using h
  have hsum : ∑' x, twoPoint (cutLaw ε g lam R 0) x = cutChi ε g lam R := by
    rw [cutChi, cutSusceptibility, susceptibility, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun x => (ENNReal.toReal_ofReal (hG x)).symm
  have hχ0 : 0 ≤ cutChi ε g lam R := ENNReal.toReal_nonneg
  set S := testBox a R
  set u := unitSource ε R f
  set m := M * R ^ (-((3 + alphaExp ε) / 2)) with hm
  have hu (x : Site) : |u x| ≤ m := abs_unitSource_le hM hR x
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hu 0)
  have h1 : absQuadratic (cutLaw ε g lam R 0) S u ≤ (S.card : ℝ) * (m ^ 2 * cutChi ε g lam R) := by
    rw [absQuadratic, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    calc ∑ y ∈ S, |u x| * pairMoment (cutLaw ε g lam R 0) x y * |u y| ≤ ∑ y ∈ S, m ^ 2 * twoPoint (cutLaw ε g lam R 0) (y - x) := by
          refine sum_le_sum fun y _ => ?_
          rw [FlowRunning.pairMoment_cut hp hR0]
          have h2 := mul_le_mul (hu x) (hu y) (abs_nonneg _) hm0
          calc _ = |u x| * |u y| * twoPoint (cutLaw ε g lam R 0) (y - x) := by ring
            _ ≤ m * m * twoPoint (cutLaw ε g lam R 0) (y - x) := mul_le_mul_of_nonneg_right h2 (hG _)
            _ = _ := by ring
      _ = m ^ 2 * ∑ y ∈ S, twoPoint (cutLaw ε g lam R 0) (y - x) := (mul_sum _ _ _).symm
      _ ≤ m ^ 2 * cutChi ε g lam R := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← hsum, ← (Equiv.subRight x).tsum_eq (twoPoint (cutLaw ε g lam R 0))]
          exact ((Equiv.subRight x).summable_iff.2 hS).sum_le_tsum S fun y _ => hG _
  have h3 : ∫ φ, Real.exp (linearSum S u φ) ∂cutLaw ε g lam R 0 ≤ Real.exp (absQuadratic (cutLaw ε g lam R 0) S u / 2) :=
    ((freeStateInequalities g (-lam) _ hp.2.2 (kernel hp hR0)).2.gaussian S u).2
  rw [runningW_eq hf hR, Real.log_le_iff_le_exp (laplace_pos hμ S u)]
  refine h3.trans (Real.exp_le_exp.2 ?_)
  have h4 : R ^ 3 * (R ^ (-((3 + alphaExp ε) / 2))) ^ 2 = R ^ (-alphaExp ε) := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  have h5 : (S.card : ℝ) * (m ^ 2 * cutChi ε g lam R) ≤ 27 * max a 1 ^ 3 * M ^ 2 * scaledChi ε g lam R := by
    refine (mul_le_mul_of_nonneg_right (card_testBox_le a hR) (by positivity)).trans_eq ?_
    rw [scaledChi, ← h4, hm]
    ring
  have h6 : 0 ≤ (S.card : ℝ) * (m ^ 2 * cutChi ε g lam R) := by positivity
  linarith

private theorem runningW_nonneg (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hf : SupportedInCube a f) : 0 ≤ runningW ε g lam R f := by
  have hR0 : 0 < R := one_pos.trans_le hR
  rw [runningW_eq hf hR]
  exact log_nonneg_of_mean (expMoments hp hR0 hχ) _ _ fun x => PathPosed.fieldMean_zero hp.2.2 (kernel hp hR0) x

private theorem runningW_sub_le (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hf : SupportedInCube a f) (hf' : SupportedInCube a f')
    (hM : ∀ x, |f x| ≤ M) (h0 : 0 < δ) (h1 : δ ≤ 1) (hd : ∀ x, |f x - f' x| ≤ δ) :
    runningW ε g lam R f' - runningW ε g lam R f ≤ 27 * max a 1 ^ 3 * (M + 1) ^ 2 * scaledChi ε g lam R * δ := by
  have hμ := expMoments hp (one_pos.trans_le hR) hχ
  let p : Space → ℝ := fun x => f x + δ⁻¹ * (f' x - f x)
  have hps : SupportedInCube a p := fun x hx => by simp only [p, hf x hx, hf' x hx]; ring
  have hpM (x : Space) : |p x| ≤ M + 1 := by
    refine (abs_add_le _ _).trans (add_le_add (hM x) ?_)
    rw [abs_mul, abs_of_pos (inv_pos.2 h0), abs_sub_comm, inv_mul_le_iff₀ h0, mul_one]
    exact hd x
  have h2 := runningW_le hp hR hχ hps hpM
  have h3 := runningW_nonneg hp hR hχ hf
  have h4 := log_convex hμ (testBox a R) (unitSource ε R f) (unitSource ε R p) h0.le h1
  have e : (fun x => (1 - δ) * unitSource ε R f x + δ * unitSource ε R p x) = unitSource ε R f' := by
    funext x
    simp only [unitSource, p]
    field_simp
    ring
  rw [e, ← runningW_eq hf hR, ← runningW_eq hf' hR, ← runningW_eq hps hR] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 h0.le
  have h6 := mul_nonneg h0.le h3
  linarith

/-- **`W_R` is Lipschitz for the supremum norm** (line 3529) on the functions that are bounded by `M` and vanish outside `[-a,a]³`. -/
theorem abs_runningW_sub_le (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hf : SupportedInCube a f) (hf' : SupportedInCube a f')
    (hM : ∀ x, |f x| ≤ M) (hM' : ∀ x, |f' x| ≤ M) (h0 : 0 < δ) (h1 : δ ≤ 1) (hd : ∀ x, |f x - f' x| ≤ δ) :
    |runningW ε g lam R f - runningW ε g lam R f'| ≤ 27 * max a 1 ^ 3 * (M + 1) ^ 2 * scaledChi ε g lam R * δ :=
  abs_sub_le_iff.2 ⟨runningW_sub_le hp hR hχ hf' hf hM' h0 h1 fun x => by rw [abs_sub_comm]; exact hd x, runningW_sub_le hp hR hχ hf hf' hM h0 h1 hd⟩

/-! ### Translations -/

/-- `W_R` is invariant under the translations by points of `R⁻¹ℤ³` (line 3540). -/
theorem runningW_translate (hp : IsFlowParam ε g lam) (hR : 0 < R) (f : Space → ℝ) (n : Site) :
    runningW ε g lam R (fun x => f (x - scaledSite R n)) = runningW ε g lam R f := by
  have hJ := kernel hp hR
  have hm : (cutLaw ε g lam R 0).map (fun φ x => φ (x + n)) = cutLaw ε g lam R 0 :=
    (freeStateInvariant.1 g (-lam) _ 0 hp.2.2 hJ le_rfl (freeStateLimit g (-lam) _ hp.2.2 hJ).1).1 n
  have hs (φ : Field) : fieldPairing (unitSource ε R fun x => f (x - scaledSite R n)) φ = fieldPairing (unitSource ε R f) fun x => φ (x + n) := by
    simp only [fieldPairing]
    rw [← (Equiv.addRight n).tsum_eq]
    refine tsum_congr fun x => ?_
    have e : scaledSite R (x + n) - scaledSite R n = scaledSite R x := by
      rw [scaledSite, scaledSite, scaledSite, ← smul_sub, ← siteToSpace_sub, add_sub_cancel_right]
    simp only [Equiv.coe_addRight, unitSource, e]
  let e : Field ≃ᵐ Field :=
    { toFun := fun φ x => φ (x + n)
      invFun := fun φ x => φ (x - n)
      left_inv := fun φ => funext fun x => by simp
      right_inv := fun φ => funext fun x => by simp
      measurable_toFun := Measurable.of_eval fun x => measurable_pi_apply (x + n)
      measurable_invFun := Measurable.of_eval fun x => measurable_pi_apply (x - n) }
  have key := e.measurableEmbedding.integral_map (μ := cutLaw ε g lam R 0) fun φ => Real.exp (fieldPairing (unitSource ε R f) φ)
  have hm' : (cutLaw ε g lam R 0).map e = cutLaw ε g lam R 0 := hm
  rw [hm'] at key
  simp only [runningW, hs]
  exact congrArg Real.log key.symm

/-! ### The derivative along a ray -/

/-- `d/dt W_R(tq) = dW_R(tq)[q]` for `q` with compact support. -/
theorem hasDerivAt_runningW (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hq : SupportedInCube a q) (t : ℝ) :
    HasDerivAt (fun t : ℝ => runningW ε g lam R (t • q)) (runningWDeriv ε g lam R (t • q) ![q]) t := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hμ := expMoments hp hR0 hχ
  have hP := hμ.1
  set μ := cutLaw ε g lam R 0 with hμdef
  set u := unitSource ε R q
  have hu : u.support.Finite := (testBox a R).finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (unitSource_eq_zero hq hR h)
  let X : Field → ℝ := fieldPairing u
  have hs (t : ℝ) : unitSource ε R (t • q) = t • u := by
    funext x
    simp only [u, unitSource, Pi.smul_apply, smul_eq_mul]
    ring
  have hpair (t : ℝ) (φ : Field) : fieldPairing (t • u) φ = t * X φ := by
    simp only [X, fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  have hset : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall fun t => by
    refine ((isLocal_exp_linearSum hu.toFinset (t • u)).integrable hμ).congr (ae_of_all _ fun φ => congrArg Real.exp ?_)
    rw [← hpair]
    exact (fieldPairing_eq_linearSum (fun x hx => by simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx; simp [hx]) φ).symm
  have ht : t ∈ interior (integrableExpSet X μ) := by rw [hset, interior_univ]; trivial
  have hW : (fun t : ℝ => runningW ε g lam R (t • q)) = cgf X μ := by
    funext t
    simp only [runningW, hs, hpair, cgf, mgf, hμdef]
  have hlaw : cutLaw ε g lam R (t • u) = μ.tilted (t * X ·) := by
    have key := (sourceWeight.2 ε (range_eps hp) g lam (ENNReal.ofReal R) 0 (t • u) hp.2.2 (ENNReal.ofReal_pos.2 hR0) (.inl (by simp))
      (hu.subset (Function.support_const_smul_subset t u))).2.2
    rw [cutLawTop_ofReal ε g lam hR0, cutLawTop_ofReal ε g lam hR0, zero_add] at key
    rw [key]
    exact congrArg _ (funext fun φ => hpair t φ)
  have hd : runningWDeriv ε g lam R (t • q) ![q] = deriv (cgf X μ) t := by
    rw [← integral_tilted_mul_self ht, runningWDeriv, logZDeriv, jointCumulant_fin_one, hs, hlaw]
    rfl
  rw [hW, hd]
  exact (analyticAt_cgf ht).differentiableAt.hasDerivAt

end Phi44Eps.Proofs.FixedData
