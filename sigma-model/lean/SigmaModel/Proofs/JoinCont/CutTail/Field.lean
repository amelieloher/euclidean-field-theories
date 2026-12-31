module

public import SigmaModel.Defs.JoinCont.Cut
public import SigmaModel.Proofs.Geom.Mobius.Smooth
public import SigmaModel.Proofs.Geom.Energy.CutoffBasics
import Mathlib.Analysis.Calculus.MeanValue

/-! # `JoinContCutTail`: facts on the reciprocal cut (P2:L4129–4144, C4)
The half-space action with `y = 0` and an arbitrary real multiplier, the radial cutoff
about a point, and a criterion for `JoinContHomotopy` from joint smoothness.
-/

public section

open Set

namespace SigmaModel.JoinContCutTail

/-- The multiplier one acts as the identity. -/
theorem mobius_zero_one (w : Amb 3) : halfSpaceMobius 0 1 w = w := by
  have hd : halfSpaceMobiusDenom 0 1 w = 2 := by
    simp only [halfSpaceMobiusDenom, inner_zero_right, norm_zero]; ring
  ext i
  fin_cases i <;> simp [halfSpaceMobius, hd]
  ring

/-- The half-space action fixes the north pole. -/
theorem mobius_north (y : E2) (η : ℝ) : halfSpaceMobius y η joinNorth = joinNorth := by
  have hd : halfSpaceMobiusDenom y η joinNorth = 2 := by
    have h0 : (WithLp.toLp 2 ![joinNorth 0, joinNorth 1] : E2) = 0 := by
      ext i; fin_cases i <;> simp [joinNorth]
    have h2 : joinNorth 2 = 1 := by simp [joinNorth]
    simp only [halfSpaceMobiusDenom, h0, h2, inner_zero_left]; ring
  ext i
  fin_cases i <;> simp [halfSpaceMobius, hd] <;> simp [joinNorth]

private theorem sum_sq_three {w : Amb 3} (hw : ‖w‖ = 1) :
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq w
  rw [hw, Fin.sum_univ_three] at h
  linarith

/-- The denominator of a cut is positive away from the south pole, and everywhere if the
multiplier does not vanish. -/
theorem denom_zero_pos {w : Amb 3} (hw : ‖w‖ = 1) {l : ℝ} (h : 0 < 1 + w 2 ∨ l ≠ 0) :
    0 < halfSpaceMobiusDenom 0 l w := by
  have h1 := sum_sq_three hw
  have h2 : w 2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2 - 1)]
  have h3 : -1 ≤ w 2 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2 + 1)]
  have hd : halfSpaceMobiusDenom 0 l w = (1 + w 2) + l ^ 2 * (1 - w 2) := by
    simp only [halfSpaceMobiusDenom, inner_zero_right, norm_zero]; ring
  rw [hd]
  rcases h with h | h
  · nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.2 h2)]
  · have hl : 0 < l ^ 2 := by positivity
    rcases h3.lt_or_eq with h3 | h3
    · nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.2 h2)]
    · rw [← h3]; linarith

/-- A cut of a unit spin is a unit spin. -/
theorem norm_mobius_zero {w : Amb 3} (hw : ‖w‖ = 1) {l : ℝ}
    (hd : 0 < halfSpaceMobiusDenom 0 l w) : ‖halfSpaceMobius 0 l w‖ = 1 := by
  have h1 := sum_sq_three hw
  have he : halfSpaceMobiusDenom 0 l w = (1 + w 2) + l ^ 2 * (1 - w 2) := by
    simp only [halfSpaceMobiusDenom, inner_zero_right, norm_zero]; ring
  have hsq : ‖halfSpaceMobius 0 l w‖ ^ 2 = 1 := by
    have hne := hd.ne'
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [halfSpaceMobius, PiLp.zero_apply, zero_mul, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hne),
      he]
    linear_combination (4 * l ^ 2) * h1
  have h0 := norm_nonneg (halfSpaceMobius 0 l w)
  nlinarith

/-- Joint smoothness of the half-space action, composed with a multiplier and a field. -/
theorem contDiffAt_mobius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E2}
    {l : E → ℝ} {w : E → Amb 3} {a : E} (hl : ContDiffAt ℝ 2 l a) (hw : ContDiffAt ℝ 2 w a)
    (hd : halfSpaceMobiusDenom y (l a) (w a) ≠ 0) :
    ContDiffAt ℝ 2 (fun b => halfSpaceMobius y (l b) (w b)) a := by
  have h := HalfSpaceMobiusSmooth.proof
  have hΦ := (h.2.2.1.contDiffAt (h.1.mem_nhds (x := ((y, l a), w a)) hd)).of_le
    (m := 2) (WithTop.coe_le_coe.2 le_top)
  exact hΦ.comp (f := fun b => ((y, l b), w b)) a ((contDiffAt_const.prodMk hl).prodMk hw)

/-- The radial cutoff about `z` is smooth: it is constant near `z`. -/
theorem contDiff_cutoff {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {s : ℝ} (hs : 0 < s) (z : E2) :
    ContDiff ℝ 2 (fun x : E2 => ψ (‖x - z‖ / s)) := by
  have h := InsertionEnergyAux.cutoff_amplitude_smooth hψ hs 1
  simp only [one_mul] at h
  exact (h.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_id.sub contDiff_const)

private theorem deriv_cutoff_bound {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |deriv ψ u| ≤ B ∧ (deriv ψ u ≠ 0 → u ≤ 2) := by
  have hc : Continuous (deriv ψ) := hψ.1.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have h2 : ∀ u, 2 < u → deriv ψ u = 0 := fun u hu => by
    have : ψ =ᶠ[nhds u] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds hu] with y hy using hψ.2.2.2 y hy.le
    rw [this.deriv_eq, deriv_const]
  have h1 : ∀ u, u < 1 → deriv ψ u = 0 := fun u hu => by
    have : ψ =ᶠ[nhds u] fun _ => 1 := by
      filter_upwards [eventually_lt_nhds hu] with y hy using hψ.2.2.1 y hy.le
    rw [this.deriv_eq, deriv_const]
  refine ⟨max B 0, le_max_right _ _, fun u => ⟨?_, fun h => not_lt.1 fun hu => h (h2 u hu)⟩⟩
  by_cases hu : u ∈ Icc (1 : ℝ) 2
  · exact (hB u hu).trans (le_max_left _ _)
  · rcases not_and_or.1 hu with hu | hu
    · rw [h1 u (not_le.1 hu), abs_zero]; exact le_max_right _ _
    · rw [h2 u (not_le.1 hu), abs_zero]; exact le_max_right _ _

/-- The scale invariant bound for the gradient of the radial cutoff. -/
theorem fderiv_cutoff_le {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → ∀ z x : E2, x ≠ z →
      ‖fderiv ℝ (fun w : E2 => ψ (‖w - z‖ / s)) x‖ ≤ B * ‖x - z‖⁻¹ := by
  obtain ⟨B, hB, h⟩ := deriv_cutoff_bound hψ
  refine ⟨2 * B, by positivity, fun s hs z x hx => ?_⟩
  have hxz : x - z ≠ 0 := sub_ne_zero.2 hx
  have hn : 0 < ‖x - z‖ := norm_pos_iff.2 hxz
  have hdiff : DifferentiableAt ℝ (fun w : E2 => ‖w - z‖) x :=
    (differentiableAt_id.sub_const z).norm ℝ hxz
  have hlip : LipschitzWith 1 (fun w : E2 => ‖w - z‖) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← dist_sub_right a b z, dist_eq_norm (a - z)]
      exact abs_norm_sub_norm_le _ _
  have hle : ‖fderiv ℝ (fun w : E2 => ‖w - z‖) x‖ ≤ 1 := by
    exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hlip
  have hψd : HasDerivAt ψ (deriv ψ (‖x - z‖ * s⁻¹)) (‖x - z‖ * s⁻¹) :=
    (hψ.1.differentiable (by simp) _).hasDerivAt
  have hF := hψd.comp_hasFDerivAt (f := fun w : E2 => ‖w - z‖ * s⁻¹) x
    (hdiff.hasFDerivAt.mul_const s⁻¹)
  have he : (fun w : E2 => ψ (‖w - z‖ / s)) = ψ ∘ fun w : E2 => ‖w - z‖ * s⁻¹ := by
    funext w; simp [div_eq_mul_inv]
  rw [he, hF.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg
    (inv_nonneg.2 hs.le)]
  by_cases h0 : deriv ψ (‖x - z‖ * s⁻¹) = 0
  · rw [h0, abs_zero, zero_mul]; positivity
  have hu : ‖x - z‖ ≤ 2 * s := by
    have := (h _).2 h0
    rwa [← div_eq_mul_inv, div_le_iff₀ hs] at this
  have hs' : s⁻¹ ≤ 2 * ‖x - z‖⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hn, inv_mul_le_iff₀ hs, mul_comm]
    exact hu
  calc |deriv ψ (‖x - z‖ * s⁻¹)| * (s⁻¹ * ‖fderiv ℝ (fun w : E2 => ‖w - z‖) x‖)
      ≤ B * (s⁻¹ * 1) := by
        gcongr
        exact (h _).1
    _ ≤ B * (2 * ‖x - z‖⁻¹) := by rw [mul_one]; gcongr
    _ = 2 * B * ‖x - z‖⁻¹ := by ring

/-- A family which is jointly `C²` near `[0,1] × region`, has unit values and is stationary
near the outer boundary of the region is a `JoinContHomotopy`. -/
theorem homotopy_of_contDiffAt {R H ρ : ℝ} {S : Set E2} {p : ℝ → JoinContField}
    (hat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R,
      ContDiffAt ℝ 2 (fun tx : ℝ × E2 => p tx.1 tx.2) (t, x))
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R, ‖p t x‖ = 1) (hρ : ρ < R + 2)
    (hstat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, ρ < ‖x‖ → p s x = p t x)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (p t) (p 0) Sᶜ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, joinContEnergy (p t) (joinContDisk R) ≤ H) :
    JoinContHomotopy R S H (p 0) (p 1) p := by
  have hd : ContinuousOn (fderiv ℝ (fun tx : ℝ × E2 => p tx.1 tx.2))
      (Icc (0 : ℝ) 1 ×ˢ joinContRegion R) := fun tx htx =>
    ((hat tx.1 htx.1 tx.2 htx.2).continuousAt_fderiv (by norm_num)).continuousWithinAt
  refine ⟨rfl, rfl, fun t ht => ⟨⟨fun x hx => ?_, hunit t ht⟩, hout t ht, hE t ht⟩,
    fun tx htx => (hat tx.1 htx.1 tx.2 htx.2).continuousAt.continuousWithinAt, ?_, ?_⟩
  · exact ((hat t ht x hx).comp (f := fun z : E2 => (t, z)) x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · refine (hd.clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E2))).congr fun tx htx => ?_
    exact (((hat tx.1 htx.1 tx.2 htx.2).differentiableAt (by norm_num)).hasFDerivAt.comp
      (f := fun z : E2 => (tx.1, z)) tx.2 (hasFDerivAt_prodMk_right tx.1 tx.2)).fderiv
  · have hball : Metric.closedBall (0 : E2) ρ ⊆ joinContRegion R :=
      Metric.closedBall_subset_ball hρ
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E2) ρ)
      ).exists_bound_of_continuousOn
        (hd.mono (prod_mono_right (s := Icc (0 : ℝ) 1) hball))
    refine ⟨max C 0, le_max_right _ _, fun s hs t ht x hx => ?_⟩
    by_cases h : ‖x‖ ≤ ρ
    swap
    · rw [hstat s hs t ht x (not_le.1 h), sub_self, norm_zero]; positivity
    have hder : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun a => p a x)
        (fderiv ℝ (fun tx : ℝ × E2 => p tx.1 tx.2) (u, x) (1, 0)) (Icc 0 1) u := fun u hu =>
      (((hat u hu x hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (f := fun a : ℝ => (a, x)) u
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))).hasDerivWithinAt
    have hb : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fun tx : ℝ × E2 => p tx.1 tx.2) (u, x) (1, 0)‖ ≤ max C 0 := fun u hu => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖((1 : ℝ), (0 : E2))‖ = 1 := by simp [Prod.norm_def]
      rw [h1, mul_one]
      exact (hC (u, x) ⟨hu, by simpa using h⟩).trans (le_max_left _ _)
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb ht hs
    rwa [Real.norm_eq_abs] at this

end SigmaModel.JoinContCutTail
