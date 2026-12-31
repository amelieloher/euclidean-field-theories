module

public import YMFlow.M1.Proofs.TreePoly.Norm
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# TreePoly, Step 1: products of exponentials and the matrix logarithm
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.TreePoly

variable {N : ℕ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

theorem exp_hasSum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
  have e : ∀ n, (NormedSpace.expSeries ℝ 𝔸 n) (fun _ => X) =
      ((n.factorial : ℝ)⁻¹) • X ^ n := fun n => NormedSpace.expSeries_apply_eq _ _
  simp only [e] at h
  exact h

theorem real_exp_hasSum (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

theorem exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {X : 𝔸} (h : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 := by
  have h1 := (hasSum_nat_add_iff' 2).2 (exp_hasSum X)
  have h2 := (hasSum_nat_add_iff' 2).2 (real_exp_hasSum ‖X‖)
  have h3 := h1.norm_le_of_bounded h2 (fun n => by
    rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
    gcongr
    exact norm_pow_le' _ (by omega))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
  have h4 := Real.abs_exp_sub_one_sub_id_le (x := ‖X‖) (by rw [abs_of_nonneg (norm_nonneg _)]; exact h)
  simp at h3
  have h5 : NormedSpace.exp X - 1 - X = NormedSpace.exp X - (1 + X) := by abel
  rw [h5]
  refine h3.trans ?_
  have := (le_abs_self _).trans h4
  linarith

theorem norm_exp_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {X : 𝔸} (h : ‖X‖ ≤ 1) : ‖NormedSpace.exp X - 1‖ ≤ 2 * ‖X‖ := by
  have h1 := exp_sub_one_sub_le h
  have h2 : NormedSpace.exp X - 1 = (NormedSpace.exp X - 1 - X) + X := by abel
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg X]

/-- The ordered product of exponentials: `‖∏ exp w_a - 1 - Σ w_a‖ ≤ 5 (Σ‖w_a‖)²` if `Σ‖w_a‖ ≤ 1/5`. -/
theorem prod_exp_bound {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ∀ ws : List 𝔸, (ws.map norm).sum ≤ 1 / 5 →
      ‖(ws.map NormedSpace.exp).prod - 1 - ws.sum‖ ≤ 5 * (ws.map norm).sum ^ 2
  | [], _ => by simp
  | w :: ws, hs => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hs ⊢
    set s' := (ws.map norm).sum with hs'
    have ht := norm_nonneg w
    have hs0 : 0 ≤ s' := List.sum_nonneg (fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact norm_nonneg a)
    have IH := prod_exp_bound ws (by linarith)
    have hSig : ‖ws.sum‖ ≤ s' := norm_list_sum_le' ws
    have hP : ‖(ws.map NormedSpace.exp).prod - 1‖ ≤ 2 * s' := by
      have : (ws.map NormedSpace.exp).prod - 1 =
          ((ws.map NormedSpace.exp).prod - 1 - ws.sum) + ws.sum := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      nlinarith
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have h1 := exp_sub_one_sub_le hw1
    have h2 := norm_exp_sub_one_le hw1
    have e : NormedSpace.exp w * (ws.map NormedSpace.exp).prod - 1 - (w + ws.sum) =
        (NormedSpace.exp w - 1 - w) + ((ws.map NormedSpace.exp).prod - 1 - ws.sum) +
          (NormedSpace.exp w - 1) * ((ws.map NormedSpace.exp).prod - 1) := by noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖(NormedSpace.exp w - 1) * ((ws.map NormedSpace.exp).prod - 1)‖ ≤ 2 * ‖w‖ * (2 * s') :=
      (norm_mul_le _ _).trans (mul_le_mul h2 hP (norm_nonneg _) (by positivity))
    have h4 := (norm_add_le (NormedSpace.exp w - 1 - w)
      ((ws.map NormedSpace.exp).prod - 1 - ws.sum))
    nlinarith [h1, IH, h3, h4]


/-- The `C²` local inverse `logMat` of `exp`: `‖logMat Y - (Y - 1)‖ ≤ K ‖Y - 1‖²` for `‖Y - 1‖ ≤ r`. -/
theorem logMat_taylor {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (logMat : 𝔸 → 𝔸) (h1 : ∀ᶠ X in nhds (0 : 𝔸), logMat (NormedSpace.exp X) = X)
    (hc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logMat 1) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ Y : 𝔸, ‖Y - 1‖ ≤ r → ‖logMat Y - (Y - 1)‖ ≤ K * ‖Y - 1‖ ^ 2 := by
  have hc2 : ContDiffAt ℝ 2 logMat 1 := hc.of_le (WithTop.coe_le_coe.2 le_top)
  have hlog1 : logMat 1 = 0 := by
    have := h1.self_of_nhds
    rwa [NormedSpace.exp_zero] at this
  have hd : HasFDerivAt logMat (fderiv ℝ logMat 1) 1 :=
    (hc2.differentiableAt (by norm_num)).hasFDerivAt
  have hid : fderiv ℝ logMat 1 = ContinuousLinearMap.id ℝ (𝔸) := by
    have hexp : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) 0 :=
      hasFDerivAt_exp_zero
    have hd' : HasFDerivAt logMat (fderiv ℝ logMat 1) (NormedSpace.exp (0 : 𝔸)) := by
      rw [NormedSpace.exp_zero]; exact hd
    have hcomp := hd'.comp (0 : 𝔸) hexp
    have hid' : HasFDerivAt (logMat ∘ NormedSpace.exp) (ContinuousLinearMap.id ℝ (𝔸)) 0 :=
      (hasFDerivAt_id (0 : 𝔸)).congr_of_eventuallyEq (by
        filter_upwards [h1] with X hX using hX)
    have := hcomp.unique hid'
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at this
    exact this
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ logMat) 1 := hc2.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hlip⟩ := hf1.exists_lipschitzOnWith
  have hev : ∀ᶠ y in nhds (1 : 𝔸), ContDiffAt ℝ 2 logMat y := hc2.eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hev)
  refine ⟨ε / 2, K, by positivity, K.2, fun Y hY => ?_⟩
  set ρ := ‖Y - 1‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hsub : Metric.closedBall (1 : 𝔸) ρ ⊆ Metric.ball 1 ε := fun y hy =>
    Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
  have key := (convex_closedBall (1 : 𝔸) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => logMat y - (y - 1)) (f' := fun y => fderiv ℝ logMat y - ContinuousLinearMap.id ℝ (𝔸))
    (C := K * ρ) (s := Metric.closedBall (1 : 𝔸) ρ) (x := 1) (y := Y) ?_ ?_
    (Metric.mem_closedBall_self hρ0) (by rw [Metric.mem_closedBall, dist_eq_norm])
  · simpa [hlog1, ← hρ, sq, mul_assoc, dist_eq_norm] using key
  · intro y hy
    have hy' := hball (hsub hy)
    have hdy : HasFDerivAt logMat (fderiv ℝ logMat y) y :=
      (ContDiffAt.differentiableAt (n := 2) (hy'.2 : ContDiffAt ℝ 2 logMat y) (by norm_num)).hasFDerivAt
    exact ((hdy.sub ((hasFDerivAt_id y).sub_const 1)).hasFDerivWithinAt)
  · intro y hy
    have hy' := hball (hsub hy)
    have := hlip.dist_le_mul y hy'.1 1 (hball (hsub (Metric.mem_closedBall_self hρ0))).1
    rw [hid] at this
    rw [dist_eq_norm, dist_eq_norm] at this
    calc ‖fderiv ℝ logMat y - ContinuousLinearMap.id ℝ (𝔸)‖ ≤ K * ‖y - 1‖ := this
      _ ≤ K * ρ := by
        gcongr
        rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hy

theorem frob_sum (hN : 0 < N) :
    ∀ ws : List (Lie N), ((ws.map Lie.mat).map norm).sum = Real.sqrt N * (ws.map norm).sum
  | [] => by simp
  | w :: ws => by
    simp only [List.map_cons, List.sum_cons]
    rw [frob_lie hN, frob_sum hN ws]
    ring

theorem absSU_one' (hN : 0 < N) : absSU (1 : SU N) = 0 := by
  rw [absSU_eq hN]
  simp

theorem lie_mat_sub (A B : Lie N) : (A - B).mat = A.mat - B.mat := rfl

/-- **Step 1** of the note (note:1790-1800): the product of exponentials of small elements of the Lie
algebra has a logarithm which is the sum, up to `C₁ σ²`. -/
theorem step1 (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) :
    ∃ c' C₁ : ℝ, 0 < c' ∧ c' ≤ 1 ∧ 0 ≤ C₁ ∧ ∀ ws : List (Lie N), (ws.map norm).sum ≤ c' →
      absSU (ws.map expSU).prod < c₁ ∧
        ‖logSU (ws.map expSU).prod - ws.sum‖ ≤ C₁ * (ws.map norm).sum ^ 2 := by
  obtain ⟨hc0, hc1, -, -, logMat, h1, -, h3⟩ := hc
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logMat 1 :=
    (h3 1 (by rw [absSU_one' hN]; exact hc0)).2.2
  obtain ⟨r, K, hr, hK, hT⟩ := logMat_taylor logMat h1 hcd
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  have hsq1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  refine ⟨min (min (1 / (5 * Real.sqrt N)) (c₁ / 4)) (min (r / (2 * Real.sqrt N)) 1),
    Real.sqrt N * (4 * K + 5), by positivity, ?_, by positivity, fun ws hws => ?_⟩
  · exact (min_le_right _ _).trans (min_le_right _ _)
  set σ := (ws.map norm).sum with hσ
  have hσ0 : 0 ≤ σ := List.sum_nonneg (fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg a)
  have hc'1 : σ ≤ 1 / (5 * Real.sqrt N) := hws.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc'2 : σ ≤ c₁ / 4 := hws.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc'3 : σ ≤ r / (2 * Real.sqrt N) := hws.trans ((min_le_right _ _).trans (min_le_left _ _))
  set s := Real.sqrt N * σ with hs
  have hs5 : s ≤ 1 / 5 := by
    have : Real.sqrt N * σ ≤ Real.sqrt N * (1 / (5 * Real.sqrt N)) := by gcongr
    calc s ≤ _ := this
      _ = 1 / 5 := by field_simp
  have hsum : ((ws.map Lie.mat).map norm).sum = s := frob_sum hN ws
  have hB : ‖((ws.map Lie.mat).map NormedSpace.exp).prod - 1 - (ws.map Lie.mat).sum‖ ≤
      5 * ((ws.map Lie.mat).map norm).sum ^ 2 := prod_exp_bound (ws.map Lie.mat) (by rw [hsum]; exact hs5)
  rw [hsum] at hB
  set V := (ws.map expSU).prod with hV
  have hVm : (V : Matrix (Fin N) (Fin N) ℂ) = ((ws.map Lie.mat).map NormedSpace.exp).prod := by
    rw [hV, coe_list_prod, List.map_map, List.map_map]
    rfl
  have hSig : (ws.sum).mat = (ws.map Lie.mat).sum := lie_mat_sum ws
  have hs0 : 0 ≤ s := by positivity
  have hV1 : ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * s := by
    have e : (V : Matrix (Fin N) (Fin N) ℂ) - 1 =
        ((V : Matrix (Fin N) (Fin N) ℂ) - 1 - (ws.map Lie.mat).sum) + (ws.map Lie.mat).sum := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(ws.map Lie.mat).sum‖ ≤ ((ws.map Lie.mat).map norm).sum := norm_list_sum_le' (ws.map Lie.mat)
    rw [hsum] at h2
    rw [hVm]
    have h5 : 5 * s ^ 2 ≤ s := by nlinarith
    linarith
  have habs : absSU V < c₁ := by
    rw [absSU_eq hN, div_lt_iff₀ hsq]
    have : 2 * s = 2 * σ * Real.sqrt N := by rw [hs]; ring
    nlinarith
  refine ⟨habs, ?_⟩
  have hrr : ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r := by
    have : 2 * s ≤ r := by
      have := mul_le_mul_of_nonneg_left hc'3 (by positivity : 0 ≤ 2 * Real.sqrt N)
      calc 2 * s = 2 * Real.sqrt N * σ := by rw [hs]; ring
        _ ≤ 2 * Real.sqrt N * (r / (2 * Real.sqrt N)) := this
        _ = r := by field_simp
    linarith
  have hlog := hT _ hrr
  have hlogm : (logSU V).mat = logMat (V : Matrix (Fin N) (Fin N) ℂ) := ((h3 V habs).2.1).symm
  have hdiff : (logSU V - ws.sum).mat =
      (logMat (V : Matrix (Fin N) (Fin N) ℂ) - ((V : Matrix (Fin N) (Fin N) ℂ) - 1)) +
        ((V : Matrix (Fin N) (Fin N) ℂ) - 1 - (ws.map Lie.mat).sum) := by
    rw [lie_mat_sub, hlogm, hSig]; abel
  have hB' : ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1 - (ws.map Lie.mat).sum‖ ≤ 5 * s ^ 2 := by
    rw [hVm]; exact hB
  have hm : ‖(logSU V - ws.sum).mat‖ ≤ (4 * K + 5) * s ^ 2 := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ^ 2 ≤ (2 * s) ^ 2 := by gcongr
    nlinarith
  rw [frob_lie hN] at hm
  have : Real.sqrt N * ‖logSU V - ws.sum‖ ≤ (4 * K + 5) * (Real.sqrt N * σ) ^ 2 := hm
  have hNs : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN'.le
  rw [mul_pow, hNs] at this
  have h5 : ‖logSU V - ws.sum‖ * Real.sqrt N ≤ (Real.sqrt N * (4 * K + 5) * σ ^ 2) * Real.sqrt N := by
    nlinarith
  exact le_of_mul_le_mul_right h5 hsq

end YMFlow.M1.TreePoly
