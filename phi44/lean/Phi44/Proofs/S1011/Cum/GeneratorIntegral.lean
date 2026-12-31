module

public import Phi44.Proofs.S1011.Cum.IntegralJet
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Differentiating the exponential generating integral

The exponential growth conditions are sufficient to pass the four derivatives
through the Gaussian integral at paper lines 3712 and 3728.
-/

public section

open MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace Phi44.Proofs.Cum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem linear_iteratedFDeriv_norm_le (L : F →L[ℝ] ℝ) (i : ℕ) (hi : 1 ≤ i) (x : F) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  cases j with
  | zero =>
    rw [Nat.add_zero, ← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero,
      ContinuousLinearMap.fderiv]
  | succ j =>
    rw [Nat.add_succ, ← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (L : F → ℝ) = fun _ => L :=
      funext fun _ => L.fderiv
    rw [he, iteratedFDeriv_const_of_ne (by omega : 1 + j ≠ 0)]
    simpa only [Pi.zero_apply, norm_zero] using norm_nonneg L

private theorem abs_generator_derivs_bound (Q : F → ℝ) (l : E →L[ℝ] F →L[ℝ] ℝ)
    (n : ℕ) (hQ : ContDiff ℝ ∞ Q) [ProperSpace F] (z : F) :
    ∃ B > (0 : ℝ), ∃ b ≥ (0 : ℝ), ∀ j ≤ n, ∀ w ∈ Metric.ball z 1, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun y => Real.exp (l x y + Q y)) w‖ ≤
        B * Real.exp (b * ‖x‖) := by
  classical
  have hq (j : ℕ) : BddAbove ((fun y => ‖iteratedFDeriv ℝ j Q y‖) '' Metric.closedBall z 1) :=
    (isCompact_closedBall z 1).bddAbove_image
      ((hQ.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))).norm.continuousOn)
  choose q hq using hq
  let K := 1 + ∑ j ∈ Finset.range (n + 1), |q j|
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hu (j : ℕ) (hj : j ≤ n) (w : F) (hw : w ∈ Metric.ball z 1) :
      ‖iteratedFDeriv ℝ j Q w‖ ≤ K := by
    refine (hq j ⟨w, Metric.ball_subset_closedBall hw, rfl⟩).trans
      ((le_abs_self _).trans ?_)
    exact (Finset.single_le_sum (f := fun j => |q j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (by linarith only [hK])
  let D := K + ‖l‖
  let b := ‖l‖ * (‖z‖ + 1) + n
  refine ⟨(n.factorial : ℝ) * Real.exp K * D ^ n, by positivity, b, by positivity, ?_⟩
  intro j hj w hw x
  have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
    have hh := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hh
    calc
      ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hh]
  let S (y : F) := l x y + Q y
  have hS : ContDiff ℝ ∞ S := (l x).contDiff.add hQ
  have hD : 1 ≤ D := by linarith only [hK, norm_nonneg l]
  have he : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg _)
  have hDe : 1 ≤ D * Real.exp ‖x‖ := one_le_mul_of_one_le_of_one_le hD he
  have hpot : S w ≤ K + ‖l‖ * (‖z‖ + 1) * ‖x‖ := by
    have hlinear := (le_abs_self (l x w)).trans
      (((l x).le_opNorm w).trans (mul_le_mul (l.le_opNorm x) hw' (norm_nonneg _) (by positivity)))
    have hq0 : Q w ≤ K := (le_abs_self _).trans (by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu 0 (Nat.zero_le n) w hw)
    dsimp only [S]
    nlinarith only [hlinear, hq0]
  have hdiff (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i S w‖ ≤ (D * Real.exp ‖x‖) ^ i := by
    rw [show S = (l x : F → ℝ) + Q from rfl, iteratedFDeriv_add_apply
      (contDiff_infty.mp (l x).contDiff i).contDiffAt (contDiff_infty.mp hQ i).contDiffAt]
    calc
      _ ≤ ‖iteratedFDeriv ℝ i (l x) w‖ + ‖iteratedFDeriv ℝ i Q w‖ := norm_add_le _ _
      _ ≤ ‖l‖ * ‖x‖ + K :=
        add_le_add ((linear_iteratedFDeriv_norm_le (l x) i hi w).trans (l.le_opNorm x))
          (hu i (hij.trans hj) w hw)
      _ ≤ D * Real.exp ‖x‖ := by
        dsimp only [D]
        rw [add_mul, add_comm (K * Real.exp ‖x‖)]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg l)) ?_
        · linarith only [Real.add_one_le_exp ‖x‖]
        · exact le_mul_of_one_le_right (by linarith only [hK]) he
      _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ hDe hi
  have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hS
    (show (j : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) w
    (C := Real.exp (S w)) (D := D * Real.exp ‖x‖) (by
      intro i _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have h := congrFun (iteratedDeriv_exp_const_mul i 1) (S w)
      simpa only [one_mul, one_pow, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using le_of_eq (congrArg abs h)) hdiff
  refine hcomp.trans ?_
  calc
    _ ≤ (n.factorial : ℝ) * Real.exp (K + ‖l‖ * (‖z‖ + 1) * ‖x‖) * (D * Real.exp ‖x‖) ^ n := by
      gcongr
    _ = _ := by
      dsimp only [b]
      have harg : ‖l‖ * (‖z‖ + 1) * ‖x‖ + n * ‖x‖ =
          (‖l‖ * (‖z‖ + 1) + n) * ‖x‖ := by ring
      rw [mul_pow, ← Real.exp_nat_mul, Real.exp_add K,
        show (n.factorial : ℝ) * (Real.exp K * Real.exp (‖l‖ * (‖z‖ + 1) * ‖x‖)) *
            (D ^ n * Real.exp ((n : ℝ) * ‖x‖)) =
          (n.factorial : ℝ) * Real.exp K * D ^ n *
            (Real.exp (‖l‖ * (‖z‖ + 1) * ‖x‖) * Real.exp ((n : ℝ) * ‖x‖)) by ring,
        ← Real.exp_add, harg]

/-- Real exponential generating integrals with a fixed test function admit
all parameter derivatives justified by the exponential moments of the law. -/
theorem iteratedFDeriv_integral_generator [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace F]
    (μ : Measure E) (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    (Q : F → ℝ) (l : E →L[ℝ] F →L[ℝ] ℝ) (hQ : ContDiff ℝ ∞ Q)
    (H : E → ℝ) (hH : Measurable H) (C a : ℝ)
    (hg : ∀ x, |H x| ≤ C * Real.exp (a * ‖x‖)) (n : ℕ) (z : F) :
    Integrable (fun x => H x • iteratedFDeriv ℝ n (fun w => Real.exp (l x w + Q w)) z) μ ∧
      iteratedFDeriv ℝ n (fun w => ∫ x, Real.exp (l x w + Q w) * H x ∂μ) z =
        ∫ x, H x • iteratedFDeriv ℝ n (fun w => Real.exp (l x w + Q w)) z ∂μ := by
  let G (p : F × E) := Real.exp (l p.2 p.1 + Q p.1)
  let L : F →L[ℝ] F × E := (ContinuousLinearMap.id ℝ F).prod 0
  have hG : ContDiff ℝ ∞ G :=
    (((l.contDiff.comp contDiff_snd).clm_apply contDiff_fst).add (hQ.comp contDiff_fst)).exp
  have hs (x : E) (j : ℕ) : ContDiff ℝ j (fun w => Real.exp (l x w + Q w)) :=
    contDiff_infty.mp (((l x).contDiff.add hQ).exp) j
  have hshift (j : ℕ) (x : E) (w : F) :
      iteratedFDeriv ℝ j (fun y => Real.exp (l x y + Q y)) w =
        (iteratedFDeriv ℝ j G (w, x)).compContinuousLinearMap (fun _ => L) := by
    have hh : ContDiff ℝ j (G ∘ ((0, x) + ·)) :=
      (contDiff_infty.mp hG j).comp (contDiff_const.add contDiff_id)
    rw [show (fun y => Real.exp (l x y + Q y)) = (G ∘ ((0, x) + ·)) ∘ L by
      funext y
      simp [G, L],
      L.iteratedFDeriv_comp_right hh w le_rfl]
    simp only [Function.comp_def, iteratedFDeriv_comp_add_left]
    simp [L]
  have hweight (j : ℕ) (x : E) (w : F) :
      iteratedFDeriv ℝ j (fun y => Real.exp (l x y + Q y) * H x) w =
        H x • iteratedFDeriv ℝ j (fun y => Real.exp (l x y + Q y)) w := by
    simp_rw [mul_comm _ (H x)]
    change iteratedFDeriv ℝ j (fun y => (H x : ℝ) • Real.exp (l x y + Q y)) w = _
    exact iteratedFDeriv_const_smul_apply' (hs x j).contDiffAt
  have hm (j : ℕ) (w : F) :
      AEStronglyMeasurable (fun x => iteratedFDeriv ℝ j (fun y => Real.exp (l x y + Q y) * H x) w) μ := by
    simp_rw [hweight, hshift]
    refine (hH.aestronglyMeasurable.smul ?_)
    exact ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin j => L)).continuous.comp
      ((hG.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hd (j : ℕ) (hj : j ≤ n) (w : F) :
      ∃ U ∈ 𝓝 w, ∃ B : E → ℝ, Integrable B μ ∧
        ∀ᵐ x ∂μ, ∀ y ∈ U, ‖iteratedFDeriv ℝ j (fun v => Real.exp (l x v + Q v) * H x) y‖ ≤ B x := by
    obtain ⟨B, hB, b, _, hb⟩ := abs_generator_derivs_bound Q l n hQ w
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hg 0)) (Real.exp_pos _)
    refine ⟨Metric.ball w 1, Metric.ball_mem_nhds w zero_lt_one,
      (fun x => (B * C) * Real.exp ((b + a) * ‖x‖)), (hexp (b + a)).const_mul _, .of_forall fun x y hy => ?_⟩
    rw [hweight, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (C * Real.exp (a * ‖x‖)) * (B * Real.exp (b * ‖x‖)) :=
        mul_le_mul (hg _) (hb j hj y hy x) (norm_nonneg _) (by positivity)
      _ = _ := by
        change _ = B * C * Real.exp ((b + a) * ‖x‖)
        rw [add_mul, Real.exp_add]
        ring
  constructor
  · obtain ⟨U, hU, B, hB, hbound⟩ := hd n le_rfl z
    have hi := hB.mono' (hm n z) (hbound.mono fun x hx => hx z (mem_of_mem_nhds hU))
    simpa only [hweight] using hi
  · rw [iteratedFDeriv_integral_eq μ (fun w x => Real.exp (l x w + Q w) * H x) n
      (fun x => (hs x n).mul contDiff_const) (fun j _ => hm j) hd]
    simp_rw [hweight]

end Phi44.Proofs.Cum
