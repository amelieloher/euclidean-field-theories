module

public import SigmaModel.Proofs.Loc.LogDetCorrection.Cauchy
public import SigmaModel.Proofs.Obs.FreeStep.Taylor
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Complex smoothness of the form symbols for `LocLogDetCorrection.Stmt` (L3136).
The local series argument follows Mathlib, `Mathlib/Analysis/Calculus/SmoothSeries.lean`
(Apache 2.0). -/

public section

namespace SigmaModel.LocLogDetCorrectionAnalysis

open Filter Function Metric Set FreeStep
open scoped Topology

private theorem contDiffOn_tsum_of_bounds {ι E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {s : Set E} (hs : IsOpen s) (hc : IsPreconnected s)
    {f : ι → E → V} (hf : ∀ i, ContDiff ℂ (↑(⊤ : ℕ∞)) (f i))
    {b : ℕ → ι → ℝ} (hb : ∀ n, Summable (b n))
    (hbound : ∀ n i x, x ∈ s → ‖iteratedFDeriv ℂ n (f i) x‖ ≤ b n i) :
    ContDiffOn ℂ (↑(⊤ : ℕ∞)) (fun x => ∑' i, f i x) s := by
  let g (n : ℕ) (x : E) := ∑' i, iteratedFDeriv ℂ n (f i) x
  have hd (n : ℕ) (x : E) (hx : x ∈ s) :
      HasFDerivAt (g n) (∑' i, fderiv ℂ (iteratedFDeriv ℂ n (f i)) x) x := by
    refine hasFDerivAt_tsum_of_isPreconnected (hb (n + 1)) hs hc ?_ ?_ hx ?_ hx
    · intro i y _
      exact ((hf i).differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).differentiableAt.hasFDerivAt
    · intro i y hy
      rw [norm_fderiv_iteratedFDeriv]
      exact hbound _ _ _ hy
    · exact Summable.of_norm_bounded (hb n) (fun i => hbound n i x hx)
  have he (n : ℕ) : EqOn (iteratedFDeriv ℂ n (fun x => ∑' i, f i x)) (g n) s := by
    induction n with
    | zero =>
      intro x _
      simp only [g, iteratedFDeriv_zero_eq_comp, comp_apply]
      exact (continuousMultilinearCurryFin0 ℂ E V).symm.toContinuousLinearEquiv.map_tsum
    | succ n ih =>
      intro x hx
      have heq := (ih.eventuallyEq_of_mem (hs.mem_nhds hx)).fderiv_eq (𝕜 := ℂ)
      rw [iteratedFDeriv_succ_eq_comp_left, comp_apply, heq, (hd n x hx).fderiv]
      simp only [g, iteratedFDeriv_succ_eq_comp_left, comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℂ
        (fun _ : Fin (n + 1) => E) V).symm.toContinuousLinearEquiv.map_tsum
  apply contDiffOn_of_differentiableOn
  intro n _ x hx
  apply ((hd n x hx).differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hs.mem_nhds hx] with y hy
  rw [iteratedFDerivWithin_of_isOpen _ hs hy, he n hy]

private theorem wave_norm_le (b : ℝ) (p : Fin 2 → ℂ) (x : Lattice)
    (hp : ∀ i, |(p i).im| ≤ b) : ‖Bg.latticeWave p x‖ ≤ Real.exp (b * latticeSize x) := by
  rw [Bg.latticeWave, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.re_sum, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.mul_im, Complex.intCast_im, Complex.intCast_re, mul_zero, zero_add,
    latticeSize, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ |(p i).im * (x i : ℝ)| := neg_le_abs _
    _ ≤ b * |(x i : ℝ)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)

theorem waveSymbol_contDiffOn {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    ContDiffOn ℂ (↑(⊤ : ℕ∞)) (waveSymbol κ) (Bg.momentumStrip (F.rate / 8)) := by
  intro p hp
  let R := F.rate / 16
  have hR : 0 < R := by dsimp [R]; have := F.rate_pos; positivity
  let f (x : Lattice) (z : Fin 2 → ℂ) := (κ x : ℂ) * Bg.latticeWave z x
  have hf (x : Lattice) : ContDiff ℂ (↑(⊤ : ℕ∞)) (f x) := by unfold f Bg.latticeWave; fun_prop
  let M (x : Lattice) := |κ x| * Real.exp (F.rate / 4 * latticeSize x)
  have hM : Summable M := by simpa [M] using (form_moments hκ 0).1
  let b (n : ℕ) (x : Lattice) := M x * (4 ^ n / R) ^ n
  have hbound (n : ℕ) (x : Lattice) (q : Fin 2 → ℂ) (hq : q ∈ ball p R) :
      ‖iteratedFDeriv ℂ n (f x) q‖ ≤ b n x := by
    apply norm_iteratedFDeriv_complex_ball hR (hf x).contDiffOn _ n
    intro z hz
    have hzp : ‖z - p‖ < 2 * R := by
      rw [← dist_eq_norm]
      exact (dist_triangle z q p).trans_lt (by linarith [mem_ball.mp hz, mem_ball.mp hq])
    have hi (i : Fin 2) : |(z i).im| ≤ F.rate / 4 := by
      have hcoord := (Complex.abs_im_le_norm ((z - p) i)).trans (norm_le_pi_norm (z - p) i)
      simp only [Pi.sub_apply, Complex.sub_im] at hcoord
      have hh := (abs_sub_abs_le_abs_sub (z i).im (p i).im).trans hcoord
      have hpi := hp i
      change |(p i).im| < F.rate / 8 at hpi
      dsimp [R] at hzp
      linarith only [hh, hpi, hzp]
    dsimp [f, M]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (wave_norm_le _ z x hi) (abs_nonneg _)
  have hs := contDiffOn_tsum_of_bounds (s := ball p R) isOpen_ball
    (convex_ball p R).isPreconnected hf (fun n => hM.mul_right ((4 ^ n / R) ^ n)) hbound
  exact (hs.contDiffAt (ball_mem_nhds _ hR)).contDiffWithinAt

end SigmaModel.LocLogDetCorrectionAnalysis
