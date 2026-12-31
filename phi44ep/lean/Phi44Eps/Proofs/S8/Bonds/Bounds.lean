module

public import Phi44Eps.Statements.S8.Replica
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Bounds
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Comparison of the bond and smoothing kernels

For (e.crit.kernels), lines 2376–2382, compare the heat kernels using the factorial bounds
from the walk on the line. Off the origin the time integrand gains a power of `t` near zero.
For the lower bound use the heat times in `(R_*², 4R_*²]`. For the upper bound apply the
cutoff derivative (line 201) after bounding the bond kernel at `R_*`.
-/

open MeasureTheory Set

namespace Phi44Eps.Proofs

/-- The shortest walk contributes the term with only one direction of steps. -/
private theorem line_factorial_lower {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    Real.exp (-(2 * t)) * (t ^ n.natAbs / (n.natAbs.factorial : ℝ)) ≤ lineHeatKernel t n := by
  have h := HeatLine.pairWeight_le_lineHeatKernel ht n
  cases n <;> simpa [HeatLine.pairWeight] using h

private theorem heat_factorial_bounds {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    Real.exp (-(6 * t)) * (t ^ siteOneNorm x / ∏ k, ((x k).natAbs.factorial : ℝ)) ≤ heatKernel t x ∧
      heatKernel t x ≤ t ^ siteOneNorm x / ∏ k, ((x k).natAbs.factorial : ℝ) := by
  have hprod : ∏ k : Fin 3, (t ^ (x k).natAbs / ((x k).natAbs.factorial : ℝ)) =
      t ^ siteOneNorm x / ∏ k, ((x k).natAbs.factorial : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, siteOneNorm]
  rw [heatKernelProduct t x, ← hprod]
  constructor
  · have hExp : ∏ _ : Fin 3, Real.exp (-(2 * t)) = Real.exp (-(6 * t)) := by
      rw [Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← hExp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => line_factorial_lower ht (x k))
  · exact Finset.prod_le_prod₀ (fun k _ => HeatLine.lineHeatKernel_nonneg ht (x k))
      (fun k _ => lineHeatKernelBounds.2.2 t ht (x k))

private theorem heat_le_at_start {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    {x : Site} (hx : x ≠ 0) : heatKernel t x ≤ Real.exp (6 * s) / s * t * heatKernel s x := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hn : siteOneNorm x ≠ 0 := by
    intro h
    exact hk (Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp h k (Finset.mem_univ k)))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let d : ℝ := ∏ k, ((x k).natAbs.factorial : ℝ)
  have hd : 0 < d := Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
  have hpow : t ^ siteOneNorm x ≤ (t / s) * s ^ siteOneNorm x := by
    rw [hm, pow_succ' t, pow_succ' s, div_mul_eq_mul_div, mul_comm s, mul_div_assoc,
      mul_div_cancel_right₀ _ hs.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hts m) ht
  calc
    heatKernel t x ≤ t ^ siteOneNorm x / d := (heat_factorial_bounds ht x).2
    _ ≤ (t / s) * (s ^ siteOneNorm x / d) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hpow hd.le
    _ = (Real.exp (6 * s) / s * t) * (Real.exp (-(6 * s)) * (s ^ siteOneNorm x / d)) := by
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (heat_factorial_bounds hs.le x).1 (by positivity)

private theorem heat_ge_on_window {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 4 * s)
    (x : Site) : Real.exp (-(24 * s)) * heatKernel s x ≤ heatKernel t x := by
  have ht0 := hs.le.trans hst
  refine le_trans (mul_le_mul_of_nonneg_left (heat_factorial_bounds hs.le x).2 (by positivity)) ?_
  refine le_trans ?_ (heat_factorial_bounds ht0 x).1
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hst _) (by positivity))
    (by positivity) (by positivity)

private theorem exists_subord_lower :
    ∃ c > (0 : ℝ), ∀ ε ∈ Icc (0 : ℝ) (1 / 5), c ≤ subordConst ε := by
  obtain ⟨ε, hε, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) (1 / 5)).Nonempty from ⟨0, by norm_num⟩) Interaction.continuousOn_subordConst
  exact ⟨_, Interaction.subordConst_pos hε, fun _ h => hmin h⟩

private theorem start_bond_upper {Rstar : ℝ} (hRstar : 0 < Rstar) :
    ∃ U : ℝ, ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ x : Site, x ≠ 0 →
      bondKernel ε Rstar x ≤ U * smoothingKernel Rstar x := by
  obtain ⟨B, -, hsub⟩ := Interaction.exists_subordConst_le
  let s := Rstar ^ 2
  have hs : 0 < s := by dsimp [s]; positivity
  let E := Real.exp (6 * s) / s
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨B * E * (5 * max 1 s), fun ε hε x hx => ?_⟩
  let β := alphaExp ε / 2
  have hβ0 : 0 ≤ β := by dsimp [β, alphaExp]; linarith [hε.1]
  have hβ1 : β ≤ 4 / 5 := by dsimp [β, alphaExp]; linarith [hε.2]
  have hi := ((kernelRowSums ε hε).2.1 x hx).1.mono_set
    (Ioc_subset_Ioi_self : Ioc 0 s ⊆ Ioi 0)
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-β)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow : ∫ t in Ioc 0 s, t ^ (-β) ≤ 5 * max 1 s := by
    rw [← intervalIntegral.integral_of_le hs.le, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, div_le_iff₀ (by linarith)]
    have hb : s ^ (-β + 1) ≤ max 1 s := by
      rcases le_total s 1 with h | h
      · exact (Real.rpow_le_one hs.le h (by linarith)).trans (le_max_left _ _)
      · calc s ^ (-β + 1) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
          _ = max 1 s := by rw [Real.rpow_one, max_eq_right h]
    calc s ^ (-β + 1) ≤ max 1 s := hb
      _ = 5 * max 1 s * (1 / 5 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hx0 := Kernels.heatKernel_nonneg hs.le x
  have hcmp : ∫ t in Ioc 0 s, heatKernel t x * t ^ (-1 - β) ≤
      (E * heatKernel s x) * (5 * max 1 s) := by
    have hp' := (hp.1.const_mul (E * heatKernel s x))
    refine (setIntegral_mono_on hi hp' measurableSet_Ioc fun t ht => ?_).trans ?_
    · calc heatKernel t x * t ^ (-1 - β) ≤ (E * t * heatKernel s x) * t ^ (-1 - β) :=
            mul_le_mul_of_nonneg_right (heat_le_at_start hs ht.1.le ht.2 hx) (Real.rpow_nonneg ht.1.le _)
        _ = E * heatKernel s x * t ^ (-β) := by
          rw [show -β = 1 + (-1 - β) by ring, Real.rpow_add ht.1, Real.rpow_one]
          ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hE hx0)
  rw [bondKernel_eq_interactionKernel ε 0 Rstar hx, Interaction.interactionKernel_eq_integral hε 0 hx]
  change subordConst ε * (∫ t in Ioc 0 s, heatKernel t x * t ^ (-1 - β)) ≤
    B * E * (5 * max 1 s) * heatKernel s x
  calc subordConst ε * (∫ t in Ioc 0 s, heatKernel t x * t ^ (-1 - β))
      ≤ subordConst ε * ((E * heatKernel s x) * (5 * max 1 s)) :=
        mul_le_mul_of_nonneg_left hcmp (Interaction.subordConst_pos hε).le
    _ ≤ B * ((E * heatKernel s x) * (5 * max 1 s)) :=
        mul_le_mul_of_nonneg_right (hsub ε hε) (by positivity)
    _ = _ := by ring

private theorem bond_lower {Rstar : ℝ} (hRstar : 0 < Rstar) :
    ∃ L > (0 : ℝ), ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ (R : ℝ) (x : Site), x ≠ 0 →
      2 * Rstar ≤ R → L * smoothingKernel Rstar x ≤ bondKernel ε R x := by
  obtain ⟨c, hc, hsub⟩ := exists_subord_lower
  let s := Rstar ^ 2
  have hs : 0 < s := by dsimp [s]; positivity
  let M := max 1 (4 * s)
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let q := Real.exp (-(24 * s)) * M ^ (-2 : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hlen : 0 < 4 * s - s := by linarith
  refine ⟨c * ((4 * s - s) * q), by positivity, fun ε hε R x hx hR => ?_⟩
  let β := alphaExp ε / 2
  have hβ0 : 0 ≤ β := by dsimp [β, alphaExp]; linarith [hε.1]
  have hβ1 : β ≤ 4 / 5 := by dsimp [β, alphaExp]; linarith [hε.2]
  let f : ℝ → ℝ := fun t => heatKernel t x * t ^ (-1 - β)
  have hwindow : Ioc s (4 * s) ⊆ Ioc 0 (R ^ 2) := by
    intro t ht
    have hsR := pow_le_pow_left₀ (show 0 ≤ 2 * Rstar by positivity) hR 2
    exact ⟨hs.trans ht.1, ht.2.trans (by dsimp [s]; nlinarith only [hsR])⟩
  have hi : IntegrableOn f (Ioc 0 (R ^ 2)) :=
    ((kernelRowSums ε hε).2.1 x hx).1.mono_set Ioc_subset_Ioi_self
  have hmono : ∫ t in Ioc s (4 * s), f t ≤ ∫ t in Ioc 0 (R ^ 2), f t :=
    setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      mul_nonneg (Kernels.heatKernel_nonneg ht.1.le x) (Real.rpow_nonneg ht.1.le _)) hwindow.eventuallyLE
  have hx0 := Kernels.heatKernel_nonneg hs.le x
  have hcmp : (4 * s - s) * (q * heatKernel s x) ≤ ∫ t in Ioc s (4 * s), f t := by
    have hi' : IntegrableOn (fun _ : ℝ => q * heatKernel s x) (Ioc s (4 * s)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : s ≤ 4 * s)).mp intervalIntegrable_const
    have hm := setIntegral_mono_on hi' (hi.mono_set hwindow) measurableSet_Ioc (fun t ht => by
      have ht0 := hs.trans ht.1
      have hpow : M ^ (-2 : ℝ) ≤ t ^ (-1 - β) := by
        calc M ^ (-2 : ℝ) ≤ M ^ (-1 - β) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht0 (ht.2.trans (le_max_right _ _)) (by linarith)
      calc q * heatKernel s x = (Real.exp (-(24 * s)) * heatKernel s x) * M ^ (-2 : ℝ) := by dsimp [q]; ring
        _ ≤ f t := mul_le_mul (heat_ge_on_window hs ht.1.le ht.2 x) hpow (by positivity)
          (Kernels.heatKernel_nonneg ht0.le x))
    simpa only [setIntegral_const, Real.volume_real_Ioc, max_eq_left (show 0 ≤ 4 * s - s by linarith), smul_eq_mul] using hm
  rw [bondKernel_eq_interactionKernel ε 0 R hx, Interaction.interactionKernel_eq_integral hε 0 hx]
  change c * ((4 * s - s) * q) * heatKernel s x ≤ subordConst ε * ∫ t in Ioc 0 (R ^ 2), f t
  calc c * ((4 * s - s) * q) * heatKernel s x = c * ((4 * s - s) * (q * heatKernel s x)) := by ring
    _ ≤ subordConst ε * ((4 * s - s) * (q * heatKernel s x)) :=
      mul_le_mul_of_nonneg_right (hsub ε hε) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcmp.trans hmono) (Interaction.subordConst_pos hε).le

/-- The bond increases by the integral of `α d_r K_r / r` between positive cutoffs. -/
private theorem bond_increment {ε a b : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5))
    (ha : 0 < a) (hab : a ≤ b) {x : Site} (hx : x ≠ 0) :
    IntervalIntegrable (fun r => flowKernel ε r x / r) volume a b ∧
      bondKernel ε b x = bondKernel ε a x + ∫ r in a..b, flowKernel ε r x / r := by
  have hpos : ∀ r ∈ uIcc a b, 0 < r := by
    rw [uIcc_of_le hab]
    exact fun r hr => ha.trans_le hr.1
  have hc : ContinuousOn (fun r => flowKernel ε r x / r) (uIcc a b) := by
    intro r hr
    have hr0 := (hpos r hr).ne'
    have hm : ContinuousAt (cutMass ε) r :=
      (Real.continuousAt_rpow_const r _ (Or.inl hr0)).div_const _
    have hk : Continuous (fun r => smoothingKernel r x) :=
      (Kernels.continuous_heatKernel x).comp (continuous_id.pow 2)
    exact (((continuousAt_const.mul hm).mul hk.continuousAt).div continuousAt_id hr0).continuousWithinAt
  have hi := hc.intervalIntegrable (μ := volume)
  have hd (r : ℝ) (hr : r ∈ uIcc a b) :
      HasDerivAt (fun r => bondKernel ε r x) (flowKernel ε r x / r) r := by
    have h := (cutKernelMass ε hε.1 (by linarith [hε.2]) r (hpos r hr)).2.2 x
    have he : (fun r => bondKernel ε r x) = -(fun r => kineticKernel ε x + cutKernel ε r x) := by
      funext r
      simp only [bondKernel, hx, ite_false, Pi.neg_apply]
    rw [he]
    simpa only [flowKernel, neg_div, neg_neg] using (h.const_add (kineticKernel ε x)).neg
  refine ⟨hi, ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  linarith

/-- The two comparisons in (e.crit.kernels), line 2381. -/
public theorem bondKernelBounds : Phi44Eps.BondKernelBounds.Stmt := by
  intro Rstar hRstar
  obtain ⟨U, hU⟩ := start_bond_upper hRstar
  obtain ⟨L, hL, hlower⟩ := bond_lower hRstar
  refine ⟨max L⁻¹ U, fun ε hε R x hx => ?_⟩
  have hk := Kernels.heatKernel_nonneg (sq_nonneg Rstar) x
  constructor
  · intro hR
    have hb := hlower ε hε R x hx hR
    have hb0 : 0 ≤ bondKernel ε R x := (mul_nonneg hL.le hk).trans hb
    calc smoothingKernel Rstar x = L⁻¹ * (L * smoothingKernel Rstar x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
      _ ≤ L⁻¹ * bondKernel ε R x := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hb0
  · intro hR
    obtain ⟨hi, he⟩ := bond_increment hε hRstar hR hx
    refine ⟨hi, ?_⟩
    rw [he]
    exact add_le_add_left ((hU ε hε x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk)) _
