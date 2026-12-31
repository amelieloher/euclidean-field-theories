module

public import SigmaModel.Proofs.Euclid.Pair.Blocks
public import SigmaModel.Proofs.Euclid.Propagator.LinearODE
public import SigmaModel.Proofs.Euclid.Propagator.Energy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forced linear equation with weighted coercivity
P2:L2566–2573. The terminal adjoint test propagates a unit vector in one block.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ}

private def action (H : EuclidCoord ι d → EuclidCoord ι d → ℝ) :
    EuclidCoords ι d →L[ℝ] EuclidCoords ι d :=
  ContinuousLinearMap.pi fun i => ∑ k, H i k • ContinuousLinearMap.proj k

private theorem action_apply (H : EuclidCoord ι d → EuclidCoord ι d → ℝ)
    (v : EuclidCoords ι d) (i : EuclidCoord ι d) :
    action H v i = ∑ k, H i k * v k := by
  simp [action, smul_eq_mul]

private theorem action_bound (H : EuclidCoord ι d → EuclidCoord ι d → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (h : ∀ i k, |H i k| ≤ K) (v : EuclidCoords ι d) :
    ‖action H v‖ ≤ (Fintype.card (EuclidCoord ι d) * K) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [action_apply]
  calc
    _ ≤ ∑ k, ‖H i k * v k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : EuclidCoord ι d, K * ‖v‖ := by
      apply sum_le_sum
      intro k _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hK
    _ = _ := by simp [mul_assoc]

/-- Bounded continuous matrix coefficients admit a solution at any terminal time. -/
theorem terminal_adjoint
    (H : ℝ → EuclidCoord ι d → EuclidCoord ι d → ℝ)
    (hc : ∀ i k, Continuous (fun t => H t i k))
    (hb : ∃ K ≥ 0, ∀ t i k, |H t i k| ≤ K)
    (T : ℝ) (v : EuclidCoords ι d) :
    ∃ q : ℝ → EuclidCoords ι d, q T = v ∧
      ∀ t i, HasDerivAt (fun s => q s i) (∑ k, H t k i * q t k) t := by
  obtain ⟨K,hK,hb⟩ := hb
  let A : Unit → ℝ → EuclidCoords ι d →L[ℝ] EuclidCoords ι d :=
    fun _ t => action (fun i k => H t k i)
  have hA : ∀ p : Unit, Continuous (fun z : ℝ × EuclidCoords ι d => A p z.1 z.2) := by
    intro _
    apply continuous_pi
    intro i
    simp only [A, action_apply]
    exact continuous_finsetSum _ fun k _ =>
      ((hc k i).comp continuous_fst).mul ((continuous_apply k).comp continuous_snd)
  have hm : Measurable (fun z : Unit × ℝ × EuclidCoords ι d => A z.1 z.2.1 z.2.2) := by
    exact (hA ()).measurable.comp measurable_snd
  obtain ⟨q,_,hq,hd⟩ := LinearODE.exists_solution A (fun _ => v) (fun _ => T)
    hm hA measurable_const measurable_const
    (Fintype.card (EuclidCoord ι d) * K) (by positivity)
    (fun _ t u => action_bound _ K hK (fun i k => hb t k i) u)
  refine ⟨q (), hq (), fun t i => ?_⟩
  have he := (hasDerivAt_pi.mp (hd () t)) i
  simpa only [A, action_apply] using he

/-- The weighted terminal adjoint decays backwards, block by block. -/
theorem terminal_adjoint_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace ι] {d : ℕ}
    {H : ℝ → EuclidCoord ι d → EuclidCoord ι d → ℝ} {γ r : ℝ} (hr : 0 ≤ r)
    (hH : ∀ (w : ι → ℝ), (∀ x y, |w x - w y| ≤ r * dist x y) →
      ∀ t (v : EuclidCoords ι d), γ / 2 * (∑ c, v c ^ 2) ≤
        ∑ c, ∑ e, Real.exp (w c.1 - w e.1) * v c * H t c e * v e)
    {q : ℝ → EuclidCoords ι d} {T : ℝ} {x : ι} (v : Fin d → ℝ)
    (hinit : ∀ i, q T i = if i.1 = x then v i.2 else 0)
    (hd : ∀ t i, HasDerivAt (fun s => q s i) (∑ k, H t k i * q t k) t)
    (s : ℝ) (hs : s ≤ T) (y : ι) :
    ‖euclidSite (q s) y‖ ≤ Real.exp (-γ * (T-s) / 2 - r * dist x y) *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  let w : ι → ℝ := fun y => r * dist y x
  let u (t : ℝ) (c : EuclidCoord ι d) := Real.exp (w c.1) * q (T-t) c
  let du (t : ℝ) (c : EuclidCoord ι d) :=
    -(∑ e, Real.exp (w c.1 - w e.1) * H (T-t) e c * u t e)
  have hw (i j : ι) : |(-w i) - (-w j)| ≤ r * dist i j := by
    dsimp [w]
    rw [show -(r * dist i x) - -(r * dist j x) = -(r * (dist i x - dist j x)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le i j x) hr
  have hdu (t : ℝ) (c : EuclidCoord ι d) :
      HasDerivAt (fun t => u t c) (du t c) t := by
    have hh := ((hd (T-t) c).comp t ((hasDerivAt_id t).const_sub T)).const_mul
      (Real.exp (w c.1))
    convert hh using 1
    · rfl
    change -(∑ e, Real.exp (w c.1 - w e.1) * H (T-t) e c *
      (Real.exp (w e.1) * q (T-t) e)) = _
    simp only [Real.exp_sub, mul_neg, mul_one, mul_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    field_simp
  have henergy (t : ℝ) : 2 * (∑ c, u t c * du t c) ≤ -γ * ∑ c, u t c ^ 2 := by
    have hh := hH (fun i => -w i) hw (T-t) (u t)
    dsimp [du]
    simp only [mul_neg, sum_neg_distrib, mul_sum]
    rw [sum_comm] at hh
    have heq : (∑ c, ∑ e, Real.exp (-w e.1 - -w c.1) * u t e *
        H (T-t) e c * u t c) =
        ∑ c, ∑ e, u t c * (Real.exp (w c.1 - w e.1) * H (T-t) e c * u t e) := by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro e _
      rw [show -w e.1 - -w c.1 = w c.1 - w e.1 by ring]
      ring
    rw [heq] at hh
    simpa only [mul_neg, sum_neg_distrib, mul_sum] using
      (by linarith only [hh] : 2 * -(∑ c, ∑ e, u t c *
        (Real.exp (w c.1 - w e.1) * H (T-t) e c * u t e)) ≤ -γ * ∑ c, u t c ^ 2)
  have hzero : (∑ c, u 0 c ^ 2) =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [u, sub_zero, hinit, Fintype.sum_prod_type]
    simp [w, ite_pow, mul_ite]
  have hdec := PropagatorEnergy.decay u du γ 0 (T-s) (sub_nonneg.mpr hs) hdu henergy
  rw [hzero, sub_zero, Fintype.sum_prod_type] at hdec
  have hlocal := (single_le_sum (f := fun y : ι => ∑ k, u (T-s) (y,k) ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ y)).trans hdec
  have hlocal' : (Real.exp (w y) * ‖euclidSite (q s) y‖)^2 ≤
      (Real.exp (-γ * (T-s)/2) *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖)^2 := by
    rw [mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq (euclidSite (q s) y),
      ← Real.exp_nat_mul (n := 2) (-γ * (T-s)/2),
      show (↑(2 : ℕ) : ℝ) * (-γ * (T-s)/2) = -γ * (T-s) by norm_num; ring]
    simp only [u, sub_sub_cancel, mul_pow, ← mul_sum] at hlocal
    exact hlocal
  have hlocal'' := le_of_sq_le_sq hlocal' (by positivity)
  -- Divide out the spatial weight.
  have hdivide := (le_div_iff₀ (Real.exp_pos (w y))).2
    (show ‖euclidSite (q s) y‖ * Real.exp (w y) ≤ _ from by simpa [mul_comm] using hlocal'')
  convert hdivide using 1
  rw [Real.exp_sub, dist_comm x y]
  dsimp [w]
  ring

theorem dot_le (u v : EuclidCoords ι d) :
    |∑ c, u c * v c| ≤ ∑ x, ‖euclidSite u x‖ * ‖euclidSite v x‖ := by
  rw [Fintype.sum_prod_type]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  calc
    _ ≤ ∑ k : Fin d, |u (x,k)| * |v (x,k)| := by
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun k : Fin d => u (x,k)*v (x,k)) univ
    _ ≤ _ := by
      simpa only [euclidSite, EuclideanSpace.norm_eq, Real.norm_eq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt univ (fun k : Fin d => |u (x,k)|) (fun k => |v (x,k)|)

/-- Pairing the forced equation with its terminal adjoint gives the local estimate. -/
theorem forced_path_bound {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    {d : ℕ} {γ r : ℝ} (hr : 0 ≤ r)
    (H : ℝ → EuclidCoord ι d → EuclidCoord ι d → ℝ)
    (hc : ∀ i k, Continuous (fun t => H t i k))
    (hb : ∃ K ≥ 0, ∀ t i k, |H t i k| ≤ K)
    (hH : ∀ (w : ι → ℝ), (∀ x y, |w x - w y| ≤ r * dist x y) →
      ∀ t (v : EuclidCoords ι d), γ / 2 * (∑ c, v c ^ 2) ≤
        ∑ c, ∑ e, Real.exp (w c.1 - w e.1) * v c * H t c e * v e)
    (u f : ℝ → EuclidCoords ι d) (hu : Continuous u) (hf : Continuous f)
    (hd : ∀ t > 0, ∀ i, HasDerivAt (fun s => u s i)
      (-(∑ k, H t i k * u t k) - f t i) t)
    (T : ℝ) (hT : 0 ≤ T) (x : ι) :
    ‖euclidSite (u T) x‖ ≤
      (∑ y, Real.exp (-γ * T / 2 - r * dist x y) * ‖euclidSite (u 0) y‖) +
      ∫ s in (0 : ℝ)..T, ∑ y, Real.exp (-γ * (T-s) / 2 - r * dist x y) *
        ‖euclidSite (f s) y‖ := by
  let A := fun s => ∑ y, Real.exp (-γ * (T-s) / 2 - r * dist x y) *
    ‖euclidSite (f s) y‖
  have hAc : Continuous A := continuous_finsetSum _ fun y _ =>
    (Real.continuous_exp.comp (by fun_prop)).mul
      (((site_continuous y).comp hf).norm)
  have hA0 (s : ℝ) : 0 ≤ A s := sum_nonneg fun _ _ => by positivity
  apply norm_le_of_bilinear_test (add_nonneg (sum_nonneg fun y _ => by positivity)
    (intervalIntegral.integral_nonneg hT fun s _ => hA0 s))
  intro v
  let e : EuclidCoords ι d := fun i => if i.1 = x then v i.2 else 0
  obtain ⟨q,hq,hqd⟩ := terminal_adjoint H hc hb T e
  have hqb (s : ℝ) (hs : s ≤ T) (y : ι) :=
    terminal_adjoint_bound hr hH v (fun i => congrFun hq i) hqd s hs y
  have hqc : Continuous q := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun t => (hqd t i).continuousAt
  let J : ℝ → ℝ := fun s => ∑ c, q s c * u s c
  let D : ℝ → ℝ := fun s => -(∑ c, q s c * f s c)
  have hJ : Continuous J := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hqc).mul ((continuous_apply i).comp hu)
  have hD : Continuous D := (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hqc).mul ((continuous_apply i).comp hf)).neg
  have hder (s : ℝ) (hs : 0 < s) : HasDerivAt J (D s) s := by
    convert HasDerivAt.fun_sum (u := (univ : Finset (EuclidCoord ι d)))
      (fun i _ => (hqd s i).mul (hd s hs i)) using 1
    dsimp [D]
    simp only [mul_sub, mul_neg, mul_sum, sum_mul, sum_sub_distrib, sum_add_distrib,
      sum_neg_distrib]
    rw [sum_comm (s := (univ : Finset (EuclidCoord ι d)))]
    have he : (∑ i, ∑ k, H s i k * q s i * u s k) =
        ∑ i, ∑ k, q s i * (H s i k * u s k) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    linarith [he]
  have hij : (∫ s in (0 : ℝ)..T, D s) = J T - J 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hJ.continuousOn
      (fun s hs => hder s hs.1) (hD.intervalIntegrable _ _)
  have hJT : J T = ∑ i, v i * u T (x,i) := by
    simp only [J, hq, e, Fintype.sum_prod_type]
    simp [ite_mul]
  rw [hJT] at hij
  have hJT' : (∑ i, v i * u T (x,i)) = J 0 + ∫ s in (0 : ℝ)..T, D s := by linarith
  change |∑ i, v i * u T (x,i)| ≤ _
  rw [hJT']
  have h0 := (dot_le (q 0) (u 0)).trans
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hqb 0 hT y) (norm_nonneg _))
  have h1 : |∫ s in (0 : ℝ)..T, D s| ≤
      (∫ s in (0 : ℝ)..T, A s) *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
    rw [← intervalIntegral.integral_mul_const]
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hT _
      ((hAc.mul continuous_const).intervalIntegrable _ _)
    filter_upwards with s hs
    rw [Real.norm_eq_abs]
    simp only [D, abs_neg]
    refine (dot_le (q s) (f s)).trans ?_
    dsimp [A]
    rw [sum_mul]
    exact sum_le_sum fun y _ =>
      (mul_le_mul_of_nonneg_right (hqb s hs.2 y) (norm_nonneg _)).trans_eq (by ring)
  have h0' : |J 0| ≤ (∑ y, Real.exp (-γ * T / 2 - r * dist x y) *
      ‖euclidSite (u 0) y‖) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
    refine h0.trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by rw [sub_zero]; ring
  exact ((abs_add_le _ _).trans (add_le_add h0' h1)).trans_eq (by ring)

end

end SigmaModel.EuclidPair
