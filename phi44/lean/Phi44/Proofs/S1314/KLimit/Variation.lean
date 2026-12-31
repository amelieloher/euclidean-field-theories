module

public import Phi44.Statements.S1314.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Phi44.Proofs.P1.Walk.Kernel
import Phi44.Proofs.P1.DynExist.ExpSummable
import Phi44.Proofs.P1.DynExist.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The lattice first variation

For the linear equation at paper line 4474, iterate the scalar integrating
factor at each site. A term with (n) nearest-neighbour transitions is
bounded by the free walk term with (n) transitions.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

namespace Phi44.Proofs.KLimit

noncomputable section

private def adj (u : Field) (x : Site) : ℝ :=
  ∑ i : Fin 4, (u (x - unitVec i) + u (x + unitVec i))

private def primitive (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

private theorem intervalIntegrable_of_halfline {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t :=
  (hf.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable

private theorem primitive_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (primitive f) (f t) (Ici 0) t := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
      (intervalIntegrable_of_halfline hf le_rfl)
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hf 0 le_rfl).mono Ioi_subset_Ici_self)
  · have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht'
    have hmeas := hf.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ici t
    rw [nhdsWithin_eq_nhds.mpr hmem] at hmeas
    exact (intervalIntegral.integral_hasStrictDerivAt_right
      (intervalIntegrable_of_halfline hf ht) hmeas ((hf t ht).continuousAt hmem)).hasDerivAt.hasDerivWithinAt

private theorem primitive_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (primitive f) (Ici 0) := fun _ h => (primitive_deriv hf h).continuousWithinAt

private def rate (V : ℝ → Field) (x : Site) (t : ℝ) : ℝ := 8 + V t x

private def factor (V : ℝ → Field) (x : Site) (t : ℝ) : ℝ :=
  Real.exp (-primitive (rate V x) t)

private def term (V : ℝ → Field) : ℕ → ℝ → Field
  | 0 => fun t x => factor V x t * (Pi.single 0 1 : Field) x
  | n + 1 => fun t x => factor V x t * primitive
      (fun s => Real.exp (primitive (rate V x) s) * adj (term V n s) x) t

variable {V : ℝ → Field}

private theorem rate_cont (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0)) (x : Site) :
    ContinuousOn (rate V x) (Ici 0) := continuousOn_const.add (hV x)

private theorem factor_cont (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0)) (x : Site) :
    ContinuousOn (factor V x) (Ici 0) := (primitive_cont (rate_cont hV x)).neg.rexp

private theorem adj_cont {u : ℝ → Field} (hu : ∀ x, ContinuousOn (fun t => u t x) (Ici 0)) (x : Site) :
    ContinuousOn (fun t => adj (u t) x) (Ici 0) :=
  continuousOn_finsetSum _ fun _i _ => (hu _).add (hu _)

private theorem term_cont (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0)) :
    ∀ n x, ContinuousOn (fun t => term V n t x) (Ici 0)
  | 0, x => (factor_cont hV x).mul continuousOn_const
  | n + 1, x => (factor_cont hV x).mul (primitive_cont
      ((primitive_cont (rate_cont hV x)).rexp.mul (adj_cont (term_cont hV n) x)))

private theorem kernel_factor_le {lam t s : ℝ} (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) (hs : 0 ≤ s) (hst : s ≤ t) (x : Site) :
    factor V x t * Real.exp (primitive (rate V x) s) ≤ Real.exp (-(8 + lam) * (t - s)) := by
  rw [factor, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (rate V x) volume a b :=
    ((rate_cont hV x).mono
      (by rw [uIcc_of_le hab]; exact fun _ hy => ha.trans hy.1)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hs) (hi hs hst)
  have hlo : (∫ r in s..t, (8 + lam)) ≤ ∫ r in s..t, rate V x r :=
    intervalIntegral.integral_mono_on hst (intervalIntegrable_const) (hi hs hst) fun r hr =>
      add_le_add_right (hl r (hs.trans hr.1) x) 8
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
  unfold primitive
  linarith only [hsplit, hlo]

private def major (lam : ℝ) (n : ℕ) (t : ℝ) (x : Site) : ℝ :=
  Real.exp (-(8 + lam) * t) * (t ^ n / (n.factorial : ℝ) * (walkCount n x : ℝ))

private theorem adj_major (lam : ℝ) (n : ℕ) (t : ℝ) (x : Site) :
    adj (major lam n t) x =
      Real.exp (-(8 + lam) * t) * (t ^ n / (n.factorial : ℝ) * walkCount (n + 1) x) := by
  simp only [adj, major, walkCount, Nat.cast_sum, Nat.cast_add, Finset.mul_sum, mul_add]

private theorem term_estimate {lam : ℝ} (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    0 ≤ term V n t x ∧ term V n t x ≤ major lam n t x := by
  induction n generalizing t x with
  | zero =>
    have h := kernel_factor_le hV hl le_rfl ht x
    simp only [primitive, intervalIntegral.integral_same, Real.exp_zero, mul_one, sub_zero] at h
    by_cases hx : x = 0
    · subst x
      simp only [term, major, Pi.single_eq_same, mul_one, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, walkCount, ite_true]
      exact ⟨(Real.exp_pos _).le, h⟩
    · simp [term, major, walkCount, hx]
  | succ n ih =>
    let f := fun s => factor V x t * (Real.exp (primitive (rate V x) s) * adj (term V n s) x)
    let b := fun s => Real.exp (-(8 + lam) * t) *
      (s ^ n / (n.factorial : ℝ) * walkCount (n + 1) x)
    have hfc : ContinuousOn f (Ici 0) := continuousOn_const.mul
      ((primitive_cont (rate_cont hV x)).rexp.mul (adj_cont (term_cont hV n) x))
    have hbc : Continuous b := by fun_prop
    have hterm : term V (n + 1) t x = ∫ s in (0 : ℝ)..t, f s := by
      simp only [term]
      unfold primitive
      exact (intervalIntegral.integral_const_mul _ _).symm
    rw [hterm]
    refine ⟨intervalIntegral.integral_nonneg ht (fun s hs => ?_), ?_⟩
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun i _ => add_nonneg (ih hs.1 _).1 (ih hs.1 _).1))
    · have hbound s (hs : s ∈ Icc 0 t) : f s ≤ b s := by
        have ha : adj (term V n s) x ≤ adj (major lam n s) x :=
          Finset.sum_le_sum fun i _ => add_le_add (ih hs.1 _).2 (ih hs.1 _).2
        have hpos : 0 ≤ adj (term V n s) x :=
          Finset.sum_nonneg fun i _ => add_nonneg (ih hs.1 _).1 (ih hs.1 _).1
        calc
          f s ≤ Real.exp (-(8 + lam) * (t - s)) * adj (term V n s) x := by
            dsimp only [f]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (kernel_factor_le hV hl hs.1 hs.2 x) hpos
          _ ≤ Real.exp (-(8 + lam) * (t - s)) * adj (major lam n s) x :=
            mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
          _ = b s := by
            rw [adj_major, ← mul_assoc, ← Real.exp_add]
            congr 2
            ring
      refine (intervalIntegral.integral_mono_on ht (intervalIntegrable_of_halfline hfc ht)
        (hbc.intervalIntegrable _ _) hbound).trans_eq ?_
      unfold b major
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.factorial_succ, Nat.cast_mul]
      push_cast
      congr 2
      exact div_div _ _ _

/-- The sum over all numbers of nearest-neighbour transitions. -/
public def latticeVariation (V : ℝ → Field) (t : ℝ) (x : Site) : ℝ :=
  ∑' n : ℕ, term V n t x

private theorem walkCount_le_pow (n : ℕ) (x : Site) : walkCount n x ≤ 8 ^ n := by
  simpa using Walk.count_sum_le n {x}

private theorem factorial_majorant {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (n : ℕ) :
    t ^ n / (n.factorial : ℝ) * (8 : ℝ) ^ n ≤ (8 * T) ^ n / (n.factorial : ℝ) := by
  rw [div_mul_eq_mul_div, ← mul_pow, mul_comm t]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) ht) (mul_le_mul_of_nonneg_left hT (by norm_num)) _)
    (Nat.cast_nonneg _)

private theorem term_uniform_bound {lam T : ℝ}
    (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Site) :
    ‖term V n t x‖ ≤ Real.exp (|8 + lam| * T) * ((8 * T) ^ n / (n.factorial : ℝ)) := by
  obtain ⟨hn, hu⟩ := term_estimate hV hl n ht.1 x
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  refine hu.trans (mul_le_mul ?_ ?_ (by positivity [ht.1]) (Real.exp_pos _).le)
  · apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast walkCount_le_pow n x)
      (by positivity [ht.1] : 0 ≤ t ^ n / (n.factorial : ℝ))).trans
      (factorial_majorant ht.1 ht.2 n)

private theorem summable_term {lam : ℝ} (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    Summable fun n => term V n t x :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => term_uniform_bound hV hl n ⟨ht, le_rfl⟩ x)
    ((Real.summable_pow_div_factorial (8 * t)).mul_left _)).of_norm

public theorem latticeVariation_continuousOn {lam : ℝ}
    (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) (x : Site) :
    ContinuousOn (fun t => latticeVariation V t x) (Ici 0) := by
  intro t ht
  have hu := tendstoUniformlyOn_tsum_nat ((Real.summable_pow_div_factorial (8 * (t + 1))).mul_left
      (Real.exp (|8 + lam| * (t + 1))))
    (s := Icc 0 (t + 1)) (fun n s hs => term_uniform_bound hV hl n hs x)
  have hc := hu.continuousOn (Filter.Eventually.of_forall fun N =>
    continuousOn_finsetSum _ fun n _ => (term_cont hV n x).mono Icc_subset_Ici_self).frequently
  unfold latticeVariation
  exact (hc t ⟨ht, (lt_add_one _).le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one t)))

private theorem variation_eq {lam : ℝ} (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    latticeVariation V t x = factor V x t * ((Pi.single 0 1 : Field) x +
      primitive (fun s => Real.exp (primitive (rate V x) s) * adj (latticeVariation V s) x) t) := by
  let F (n : ℕ) (s : ℝ) :=
    factor V x t * (Real.exp (primitive (rate V x) s) * adj (term V n s) x)
  let B (n : ℕ) := (Real.exp (-(8 + lam) * t) * 8) * ((8 * t) ^ n / (n.factorial : ℝ))
  have hsF (n : ℕ) : ContinuousOn (F n) (Ici 0) := continuousOn_const.mul
    ((primitive_cont (rate_cont hV x)).rexp.mul (adj_cont (term_cont hV n) x))
  have hB (n : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 t) : ‖F n s‖ ≤ B n := by
    have hu (z : Site) := term_estimate hV hl n hs.1.le z
    have ha : adj (term V n s) x ≤ adj (major lam n s) x :=
      Finset.sum_le_sum fun i _ => add_le_add (hu (x - unitVec i)).2 (hu (x + unitVec i)).2
    have hpos : 0 ≤ adj (term V n s) x :=
      Finset.sum_nonneg fun i _ => add_nonneg (hu (x - unitVec i)).1 (hu (x + unitVec i)).1
    have hc : (walkCount (n + 1) x : ℝ) ≤ (8 : ℝ) ^ (n + 1) := by
      exact_mod_cast walkCount_le_pow (n + 1) x
    have hexp : -(8 + lam) * (t - s) + -(8 + lam) * s = -(8 + lam) * t := by ring
    have hF0 : 0 ≤ F n s := mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le hpos)
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    calc
      F n s ≤ Real.exp (-(8 + lam) * (t - s)) * adj (term V n s) x := by
        dsimp only [F]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (kernel_factor_le hV hl hs.1.le hs.2 x) hpos
      _ ≤ Real.exp (-(8 + lam) * (t - s)) * adj (major lam n s) x :=
        mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
      _ = Real.exp (-(8 + lam) * t) * (s ^ n / (n.factorial : ℝ) * walkCount (n + 1) x) := by
        rw [adj_major, ← mul_assoc, ← Real.exp_add, hexp]
      _ ≤ B n := by
        unfold B
        have hprod := (mul_le_mul_of_nonneg_left hc
          (by positivity [hs.1.le] : 0 ≤ s ^ n / (n.factorial : ℝ))).trans_eq
          (show s ^ n / (n.factorial : ℝ) * (8 : ℝ) ^ (n + 1) =
            (s ^ n / (n.factorial : ℝ) * (8 : ℝ) ^ n) * 8 by rw [pow_succ, mul_assoc])
        have hscale := mul_le_mul_of_nonneg_right (factorial_majorant hs.1.le hs.2 n)
          (by norm_num : (0 : ℝ) ≤ 8)
        rw [mul_assoc, mul_comm 8]
        exact mul_le_mul_of_nonneg_left (hprod.trans hscale) (Real.exp_pos _).le
  have hsum (s : ℝ) (hs : s ∈ Ioc 0 t) :
      HasSum (fun n => F n s) (factor V x t *
        (Real.exp (primitive (rate V x) s) * adj (latticeVariation V s) x)) := by
    apply HasSum.mul_left
    apply HasSum.mul_left
    unfold adj latticeVariation
    exact hasSum_sum fun i _ =>
      ((summable_term hV hl hs.1.le (x - unitVec i)).hasSum).add
        ((summable_term hV hl hs.1.le (x + unitVec i)).hasSum)
  have hU : Ι (0 : ℝ) t = Ioc 0 t := uIoc_of_le ht
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := t) (fun n _ => B n)
    (fun n => ((hsF n).mono (by rw [hU]; exact fun _ hs => hs.1.le)).aestronglyMeasurable measurableSet_uIoc)
    (fun n => Filter.Eventually.of_forall fun s hs => hB n s (by simpa only [hU] using hs))
    (Filter.Eventually.of_forall fun _ _ => (Real.summable_pow_div_factorial (8 * t)).mul_left _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs => hsum s (hU ▸ hs))
  simp_rw [intervalIntegral.integral_const_mul] at hint
  have htail : ∑' n, term V (n + 1) t x =
      factor V x t * primitive (fun s => Real.exp (primitive (rate V x) s) *
        adj (latticeVariation V s) x) t := by
    have hFint (n : ℕ) : (∫ s in (0 : ℝ)..t, F n s) = term V (n + 1) t x := by
      unfold F
      rw [intervalIntegral.integral_const_mul, term]
      rfl
    simp_rw [hFint] at hint
    exact hint.tsum_eq
  rw [latticeVariation, (summable_term hV hl ht x).tsum_eq_zero_add, htail, term, mul_add]

public theorem isLatticeWalkSolution_latticeVariation {lam : ℝ}
    (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) :
    IsLatticeWalkSolution V (latticeVariation V) := by
  refine ⟨funext fun x => ?_, fun x t ht => ?_⟩
  · rw [variation_eq hV hl le_rfl, factor]
    simp [primitive]
  · have hfac := ((primitive_deriv (rate_cont hV x) ht).neg.exp)
    have hI := primitive_deriv ((primitive_cont (rate_cont hV x)).rexp.mul
      (adj_cont (latticeVariation_continuousOn hV hl) x)) ht
    have hd := hfac.mul (hI.const_add ((Pi.single 0 1 : Field) x))
    refine (hd.congr (fun s hs => variation_eq hV hl hs x) (variation_eq hV hl ht x)).congr_deriv ?_
    have hf : factor V x t * Real.exp (primitive (rate V x) t) = 1 := by
      rw [factor, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hΔ : latticeLaplacian (latticeVariation V t) x =
        adj (latticeVariation V t) x - 8 * latticeVariation V t x := by
      simp only [latticeLaplacian, adj, add_comm, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hΔ, variation_eq hV hl ht x]
    let G := (Pi.single 0 1 : Field) x +
      primitive (fun s => Real.exp (primitive (rate V x) s) * adj (latticeVariation V s) x) t
    change factor V x t * -(rate V x t) * G +
      factor V x t * (Real.exp (primitive (rate V x) t) * adj (latticeVariation V t) x) =
        adj (latticeVariation V t) x - 8 * (factor V x t * G) - V t x * (factor V x t * G)
    rw [← mul_assoc (factor V x t), hf, one_mul]
    unfold rate
    ring

/-- The pathwise free-walk upper bound at paper line 4477. -/
public theorem latticeVariation_bounds {lam : ℝ} (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    0 ≤ latticeVariation V t x ∧
      latticeVariation V t x ≤ Real.exp (|lam| * t) * walkKernel t x := by
  unfold latticeVariation
  refine ⟨tsum_nonneg (fun n => (term_estimate hV hl n ht x).1), ?_⟩
  have hm : Summable fun n => major lam n t x :=
    (Walk.summable_count_term t x).mul_left _
  have hsum := (summable_term hV hl ht x).tsum_le_tsum
    (fun n => (term_estimate hV hl n ht x).2) hm
  have he : (∑' n, major lam n t x) = Real.exp (-(8 + lam) * t) * Walk.rawKernel t x := by
    simp only [major, tsum_mul_left, Walk.rawKernel, Walk.generating, Walk.term]
  rw [he] at hsum
  rw [Walk.walkKernel_eq_raw, ← mul_assoc, ← Real.exp_add]
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (Walk.rawKernel_nonneg ht x))
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht
  linarith

public theorem latticeVariation_weightedPathSize {lam : ℝ}
    (hV : ∀ x, ContinuousOn (fun t => V t x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) (t : ℝ) :
    weightedPathSize (latticeVariation V) t < ⊤ := by
  let B := ∑' n : ℕ, Real.exp (|8 + lam| * t) * ((8 * t) ^ n / (n.factorial : ℝ))
  have hpt (s : ℝ) (hs : s ∈ Icc 0 t) (x : Site) : latticeVariation V s x ^ 2 ≤ B ^ 2 := by
    have hpos := (latticeVariation_bounds hV hl hs.1 x).1
    have hbd : latticeVariation V s x ≤ B := by
      unfold latticeVariation
      apply (summable_term hV hl hs.1 x).tsum_le_tsum _
        ((Real.summable_pow_div_factorial (8 * t)).mul_left _)
      intro n
      have hh := term_uniform_bound hV hl n hs x
      rwa [Real.norm_eq_abs, abs_of_nonneg (term_estimate hV hl n hs.1 x).1] at hh
    exact pow_le_pow_left₀ hpos hbd _
  unfold weightedPathSize
  calc
    _ ≤ ∑' x : Site, ENNReal.ofReal (Real.exp (-siteNorm x)) * ENNReal.ofReal (B ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact iSup_le fun s => iSup_le fun hs => ENNReal.ofReal_le_ofReal (hpt s hs x)
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) DynExist.summable_exp_siteNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℝ → Ω → Field}

private theorem aemeasurable_primitive_rate
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun s => U s ω x) (Ici 0))
    (hm : ∀ s, 0 ≤ s → ∀ x, AEMeasurable (fun ω => U s ω x) P)
    {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    AEMeasurable (fun ω => primitive (rate (fun s => U s ω) x) t) P :=
  DynExist.aemeasurable_intervalIntegral ht
    (hc.mono fun _ h => (rate_cont h x).mono Icc_subset_Ici_self)
    (fun s hs => (hm s hs.1 x).const_add 8)

private theorem aemeasurable_term
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun s => U s ω x) (Ici 0))
    (hm : ∀ s, 0 ≤ s → ∀ x, AEMeasurable (fun ω => U s ω x) P) :
    ∀ n t, 0 ≤ t → ∀ x, AEMeasurable (fun ω => term (fun s => U s ω) n t x) P
  | 0, t, ht, x => ((aemeasurable_primitive_rate hc hm ht x).neg.exp).mul_const _
  | n + 1, t, ht, x => by
    refine ((aemeasurable_primitive_rate hc hm ht x).neg.exp).mul
      (DynExist.aemeasurable_intervalIntegral ht ?_ ?_)
    · exact hc.mono fun _ h => (((primitive_cont (rate_cont h x)).rexp).mul
        (adj_cont (term_cont h n) x)).mono Icc_subset_Ici_self
    · intro s hs
      exact (aemeasurable_primitive_rate hc hm hs.1 x).exp.mul
        (Finset.aemeasurable_fun_sum _ fun i _ =>
          (aemeasurable_term hc hm n s hs.1 (x - unitVec i)).add
            (aemeasurable_term hc hm n s hs.1 (x + unitVec i)))

/-- The first variation is measurable at every time slice, using only
measurability of the spin time slices and pathwise continuity. -/
public theorem aemeasurable_latticeVariation {lam : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun s => U s ω x) (Ici 0))
    (hl : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ x, lam ≤ U t ω x)
    (hm : ∀ s, 0 ≤ s → ∀ x, AEMeasurable (fun ω => U s ω x) P)
    {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    AEMeasurable (fun ω => latticeVariation (fun s => U s ω) t x) P := by
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ)
    (fun N => Finset.aemeasurable_fun_sum (Finset.range N)
      (fun n _ => aemeasurable_term hc hm n t ht x)) ?_
  filter_upwards [hc, hl] with ω hω hω'
  exact (summable_term hω hω' ht x).hasSum.tendsto_sum_nat

end Random

end

end Phi44.Proofs.KLimit
