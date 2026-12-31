module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A finite system with an additive forcing has exactly one solution

Proof of `ForcedEquation.partExistsUnique.Stmt`. On `[0,T]` the function `v = u - f + f(0) - u(0)` solves `v' = b(t, v + g(t))` with `g = u(0) + f - f(0)`.
* The radial cut-off `v ↦ (R / max(R,‖v‖)) v` makes the drift bounded and globally Lipschitz, so one application of Picard–Lindelöf gives a solution on `[0,T]`.
* The cut-off is radial, so the one-sided bound for `⟨·, Q ·⟩` survives; Grönwall's inequality bounds `⟨v, Q v⟩` on `[0,T]` by a number that does not depend on `R`.
  For `R` above this number the cut-off is not active.
* Two solutions on `[0,T]` agree by Grönwall's inequality, and the solutions on `[0,n]` are glued together.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

namespace Forced

/-- The factor `R / max(R,‖v‖)` of the radial cut-off. -/
private noncomputable def cut {E : Type*} [Norm E] (R : ℝ) (v : E) : ℝ := R / max R ‖v‖

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}

omit [NormedSpace ℝ E] in
private theorem cut_pos (hR : 0 < R) (v : E) : 0 < cut R v := div_pos hR (lt_max_of_lt_left hR)

omit [NormedSpace ℝ E] in
private theorem cut_le_one (hR : 0 < R) (v : E) : cut R v ≤ 1 := (div_le_one (lt_max_of_lt_left hR)).2 (le_max_left _ _)

omit [NormedSpace ℝ E] in
private theorem cut_eq_one (hR : 0 < R) {v : E} (hv : ‖v‖ ≤ R) : cut R v = 1 := by
  rw [cut, max_eq_left hv, div_self hR.ne']

private theorem norm_cut_smul_le (hR : 0 < R) (v : E) : ‖cut R v • v‖ ≤ R := by
  have hm : 0 < max R ‖v‖ := lt_max_of_lt_left hR
  rw [norm_smul, Real.norm_of_nonneg (cut_pos hR v).le, cut, div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

private theorem norm_cut_sub_le (hR : 0 < R) (v w : E) : ‖cut R v • v - cut R w • w‖ ≤ 2 * ‖v - w‖ := by
  have ha : 0 < max R ‖v‖ := lt_max_of_lt_left hR
  have hb : 0 < max R ‖w‖ := lt_max_of_lt_left hR
  have h1 : cut R v • v - cut R w • w = cut R v • (v - w) + (cut R v - cut R w) • w := by
    rw [smul_sub, sub_smul]; abel
  have h2 : |cut R v - cut R w| * ‖w‖ ≤ ‖v - w‖ := by
    have h3 : cut R v - cut R w = cut R v * ((max R ‖w‖ - max R ‖v‖) / max R ‖w‖) := by
      unfold cut; field_simp
    have h4 : |max R ‖w‖ - max R ‖v‖| ≤ ‖v - w‖ := by
      rw [abs_sub_comm, max_comm R, max_comm R]
      exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
    rw [h3, abs_mul, abs_div, abs_of_pos (cut_pos hR v), abs_of_pos hb]
    calc cut R v * (|max R ‖w‖ - max R ‖v‖| / max R ‖w‖) * ‖w‖
        ≤ 1 * (‖v - w‖ / max R ‖w‖) * max R ‖w‖ := by
          gcongr
          · exact cut_le_one hR v
          · exact le_max_right _ _
      _ = ‖v - w‖ := by field_simp
  calc ‖cut R v • v - cut R w • w‖ ≤ ‖cut R v • (v - w)‖ + ‖(cut R v - cut R w) • w‖ := h1 ▸ norm_add_le _ _
    _ = cut R v * ‖v - w‖ + |cut R v - cut R w| * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (cut_pos hR v).le, Real.norm_eq_abs]
    _ ≤ 1 * ‖v - w‖ + ‖v - w‖ := by gcongr; exact cut_le_one hR v
    _ = 2 * ‖v - w‖ := by ring

omit [NormedSpace ℝ E] in
private theorem continuous_cut (hR : 0 < R) : Continuous fun v : E => cut R v := by
  unfold cut
  exact continuous_const.div (by fun_prop) fun v => (lt_max_of_lt_left hR).ne'

end Cut

/-- `u` solves the equation with the initial value `u₀` on the interval `[0,T]`; the time is real. -/
private structure SolvesOn {X : Type} (b : ℝ≥0 → (X → ℝ) → X → ℝ) (f : ℝ≥0 → X → ℝ) (u₀ : X → ℝ) (T : ℝ) (u : ℝ → X → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  eq : ∀ t ∈ Icc 0 T, ∀ x, u t x = u₀ x + (∫ s in (0 : ℝ)..t, b s.toNNReal (u s) x) + (f t.toNNReal x - f 0 x)

variable {X : Type} [Fintype X] {b : ℝ≥0 → (X → ℝ) → X → ℝ} {f : ℝ≥0 → X → ℝ} {u₀ : X → ℝ}

omit [Fintype X] in
private theorem SolvesOn.mono {T S : ℝ} {u : ℝ → X → ℝ} (h : SolvesOn b f u₀ T u) (hS : S ≤ T) : SolvesOn b f u₀ S u :=
  ⟨h.cont.mono (Icc_subset_Icc_right hS), fun t ht => h.eq t ⟨ht.1, ht.2.trans hS⟩⟩

omit [Fintype X] in
private theorem solvesOn_of_isForcedPath {u : ℝ≥0 → X → ℝ} (h0 : u 0 = u₀) (h : IsForcedPath b f u) (T : ℝ) :
    SolvesOn b f u₀ T fun t => u t.toNNReal := by
  refine ⟨(h.continuous.comp continuous_real_toNNReal).continuousOn, fun t ht x => ?_⟩
  have := h.integral_eq t.toNNReal x
  rwa [h0, Real.coe_toNNReal _ ht.1] at this

/-- Two solutions on `[0,T]` with the same initial value agree. -/
private theorem SolvesOn.unique [DecidableEq X] (hb : IsDissipativeDrift b) {T : ℝ} {u v : ℝ → X → ℝ} (hu : SolvesOn b f u₀ T u)
    (hv : SolvesOn b f u₀ T v) : ∀ t ∈ Icc 0 T, u t = v t := by
  obtain ⟨Q, K, hQ, hK⟩ := hb.oneSided
  have hcb : ∀ {w : ℝ → X → ℝ}, ContinuousOn w (Icc 0 T) → ∀ x, ContinuousOn (fun s : ℝ => b s.toNNReal (w s) x) (Icc 0 T) := fun hw x =>
    (continuous_apply x).comp_continuousOn (hb.continuous.comp_continuousOn (continuous_real_toNNReal.continuousOn.prodMk hw))
  have hdiff : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => u s - v s) (b t.toNNReal (u t) - b t.toNNReal (v t)) (Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun x => ?_
    refine ((hasDerivWithinAt_integral (hcb hu.cont x) ht).sub (hasDerivWithinAt_integral (hcb hv.cont x) ht)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE ht.2] with r hr
      simp only [Pi.sub_apply]
      rw [hu.eq r ⟨ht.1.trans hr.1, hr.2⟩ x, hv.eq r ⟨ht.1.trans hr.1, hr.2⟩ x]
      ring
    · simp only [Pi.sub_apply]
      rw [hu.eq t ⟨ht.1, ht.2.le⟩ x, hv.eq t ⟨ht.1, ht.2.le⟩ x]
      ring
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hw : ContinuousOn (fun s => u s - v s) (Icc 0 T) := hu.cont.sub hv.cont
  have hq : Continuous fun w : X → ℝ => w ⬝ᵥ (Q *ᵥ w) := by fun_prop
  have hE := le_gronwall (E := fun s => (u s - v s) ⬝ᵥ (Q *ᵥ (u s - v s))) (δ := 0) (K := 2 * K) (ε := 0) (hq.comp_continuousOn hw)
    (fun s hs => quad_hasDeriv hQ (hdiff s hs))
    (by
      have : u 0 - v 0 = 0 := by
        ext x
        rw [Pi.sub_apply, hu.eq 0 h0 x, hv.eq 0 h0 x]
        simp
      simp [this])
    (fun s _ => by linarith only [hK s.toNNReal (u s) (v s)]) t ht
  rw [gronwallBound_ε0_δ0] at hE
  obtain ⟨c, hc, hcoer⟩ := quad_coercive hQ
  have h1 : c * ‖u t - v t‖ ^ 2 ≤ 0 := (hcoer _).trans hE
  have h2 : ‖u t - v t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
  have h3 : ‖u t - v t‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- Picard–Lindelöf on `[0,T]` for a bounded drift that is globally Lipschitz in the field. -/
private theorem exists_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {T L M : ℝ} (hT : 0 ≤ T)
    (hc : ∀ x, ContinuousOn (fun t => F t x) (Icc 0 T)) (hL : ∀ t ∈ Icc 0 T, ∀ x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ t ∈ Icc 0 T, ∀ x, ‖F t x‖ ≤ M) :
    ∃ v : ℝ → E, v 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt v (F t (v t)) (Icc 0 T) t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩ 0)
  have hPL : IsPicardLindelof F (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ (0 : E) (M.toNNReal * T.toNNReal) 0 M.toNNReal L.toNNReal := by
    refine ⟨fun t ht => (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith, fun x _ => hc x, fun t ht x _ => ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm]
      exact (hL t ht x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
    · exact (hM t ht x).trans (Real.le_coe_toNNReal M)
    · simp [hT, Real.coe_toNNReal _ hT]
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem exists_solvesOn [DecidableEq X] (hb : IsDissipativeDrift b) (hf : Continuous f) (u₀ : X → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, SolvesOn b f u₀ T u := by
  obtain ⟨Q, K, hQ, hK⟩ := hb.oneSided
  obtain ⟨c, hc, hcoer⟩ := quad_coercive hQ
  -- the shift `g`
  set g : ℝ → X → ℝ := fun t => u₀ + (f t.toNNReal - f 0) with hg
  have hgc : Continuous g := by
    have : Continuous fun t : ℝ => f t.toNNReal := hf.comp continuous_real_toNNReal
    fun_prop
  have hbg : Continuous fun t : ℝ => b t.toNNReal (g t) := hb.continuous.comp (continuous_real_toNNReal.prodMk hgc)
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hgc.continuousOn
  have hq : Continuous fun w : X → ℝ => w ⬝ᵥ (Q *ᵥ w) := by fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) (hq.comp hbg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, hT⟩)
  -- the a priori bound and the radius
  set A : ℝ := gronwallBound 0 (2 * |K| + 1) B T with hA
  set R : ℝ := max 1 (A / c) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨L, hL⟩ := hb.locallyLipschitz T.toNNReal (R + G)
  set F : ℝ → (X → ℝ) → X → ℝ := fun t v => b t.toNNReal (cut R v • v + g t) with hF
  have hball : ∀ t ∈ Icc 0 T, ∀ v : X → ℝ, ‖cut R v • v + g t‖ ≤ R + G := fun t ht v =>
    (norm_add_le _ _).trans (add_le_add (norm_cut_smul_le hR0 v) (hG t ht))
  have hFL : ∀ t ∈ Icc 0 T, ∀ v w, ‖F t v - F t w‖ ≤ (|L| * 2) * ‖v - w‖ := by
    intro t ht v w
    calc ‖F t v - F t w‖ ≤ L * ‖(cut R v • v + g t) - (cut R w • w + g t)‖ :=
          hL _ (Real.toNNReal_le_toNNReal ht.2) _ _ (hball t ht v) (hball t ht w)
      _ ≤ |L| * (2 * ‖v - w‖) := by
          rw [add_sub_add_right_eq_sub]
          exact mul_le_mul (le_abs_self L) (norm_cut_sub_le hR0 v w) (norm_nonneg _) (abs_nonneg L)
      _ = _ := by ring
  have hFc : Continuous fun p : ℝ × (X → ℝ) => F p.1 p.2 := by
    refine hb.continuous.comp ((continuous_real_toNNReal.comp continuous_fst).prodMk ?_)
    exact (((continuous_cut hR0).comp continuous_snd).smul continuous_snd).add (hgc.comp continuous_fst)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : X → ℝ) (R + G))).exists_bound_of_continuousOn
    (s := Icc 0 T ×ˢ Metric.closedBall (0 : X → ℝ) (R + G)) (f := fun p : ℝ × (X → ℝ) => b p.1.toNNReal p.2)
    (hb.continuous.comp ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)).continuousOn
  obtain ⟨v, hv0, hv⟩ := exists_of_bounded (F := F) hT (fun w => (hFc.comp (continuous_id.prodMk continuous_const)).continuousOn) hFL
    (fun t ht w => hM (t, cut R w • w + g t) ⟨ht, mem_closedBall_zero_iff.2 (hball t ht w)⟩)
  have hvc : ContinuousOn v (Icc 0 T) := fun t ht => (hv t ht).continuousWithinAt
  -- the energy estimate
  have hstep : ∀ t ∈ Ico 0 T, 2 * (v t ⬝ᵥ (Q *ᵥ F t (v t))) ≤ (2 * |K| + 1) * (v t ⬝ᵥ (Q *ᵥ v t)) + B := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    set a := cut R (v t) with ha
    have ha0 : 0 < a := cut_pos hR0 _
    have ha1 : a ≤ 1 := cut_le_one hR0 _
    have h1 := hK t.toNNReal (a • v t + g t) (g t)
    rw [add_sub_cancel_right, Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Matrix.mulVec_sub, dotProduct_sub] at h1
    have hE := quad_nonneg hQ (v t)
    have h2 : v t ⬝ᵥ (Q *ᵥ F t (v t)) - v t ⬝ᵥ (Q *ᵥ b t.toNNReal (g t)) ≤ K * a * (v t ⬝ᵥ (Q *ᵥ v t)) := by
      refine le_of_mul_le_mul_left ?_ ha0
      calc _ ≤ _ := h1
        _ = _ := by ring
    have h3 : K * a * (v t ⬝ᵥ (Q *ᵥ v t)) ≤ |K| * (v t ⬝ᵥ (Q *ᵥ v t)) := by
      refine mul_le_mul_of_nonneg_right ?_ hE
      calc K * a ≤ |K| * a := mul_le_mul_of_nonneg_right (le_abs_self K) ha0.le
        _ ≤ |K| := mul_le_of_le_one_right (abs_nonneg K) ha1
    have h4 := quad_young hQ (v t) (b t.toNNReal (g t))
    have h5 : b t.toNNReal (g t) ⬝ᵥ (Q *ᵥ b t.toNNReal (g t)) ≤ B := (le_abs_self _).trans (hB t ht')
    linarith only [h2, h3, h4, h5]
  have hEn : ∀ t ∈ Icc 0 T, v t ⬝ᵥ (Q *ᵥ v t) ≤ A := by
    intro t ht
    refine (le_gronwall (E := fun s => v s ⬝ᵥ (Q *ᵥ v s)) (δ := 0) (K := 2 * |K| + 1) (ε := B) (hq.comp_continuousOn hvc) (fun s hs => quad_hasDeriv hQ
      ((hv s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))))
      (by simp [hv0]) hstep t ht).trans ?_
    exact gronwallBound_mono le_rfl hB0 (by positivity) ht.2
  have hvR : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ R := by
    intro t ht
    have h1 : ‖v t‖ ^ 2 ≤ A / c := (le_div_iff₀' hc).2 ((hcoer _).trans (hEn t ht))
    have h2 : ‖v t‖ ^ 2 ≤ R ^ 2 := (h1.trans (le_max_right _ _)).trans (le_self_pow₀ hR1 two_ne_zero)
    exact (sq_le_sq₀ (norm_nonneg _) hR0.le).1 h2
  have hFv : ∀ t ∈ Icc 0 T, F t (v t) = b t.toNNReal (v t + g t) := fun t ht => by
    simp only [hF, cut_eq_one hR0 (hvR t ht), one_smul]
  -- the integral equation
  refine ⟨fun t => v t + g t, hvc.add hgc.continuousOn, fun t ht x => ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hcb : ContinuousOn (fun s : ℝ => b s.toNNReal (v s + g s) x) (Icc 0 t) :=
    (continuous_apply x).comp_continuousOn (hb.continuous.comp_continuousOn
      (continuous_real_toNNReal.continuousOn.prodMk ((hvc.add hgc.continuousOn).mono hsub)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun s => v s x) ht.1
    ((continuous_apply x).comp_continuousOn (hvc.mono hsub))
    (fun s hs => by
      have hsT : s ∈ Icc 0 T := hsub ⟨hs.1.le, hs.2.le⟩
      have h1 := hasDerivWithinAt_pi.1 (hv s hsT) x
      rw [hFv s hsT] at h1
      exact (h1.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
    (hcb.intervalIntegrable_of_Icc ht.1)
  rw [hint, hv0]
  simp only [hg, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  ring

end Forced

open Forced in
/-- **A finite system with an additive forcing has exactly one solution.** -/
theorem forcedEquationExistsUnique : Phi44Eps.ForcedEquation.partExistsUnique.Stmt := by
  intro X _ _ b hb f hf u₀
  choose U hU using fun n : ℕ => exists_solvesOn hb hf u₀ (Nat.cast_nonneg (α := ℝ) n)
  -- the solutions on `[0,n]` agree where both are defined
  have hUU : ∀ {m n : ℕ} {t : ℝ}, 0 ≤ t → t ≤ m → t ≤ n → U m t = U n t := by
    intro m n t ht hm hn
    exact ((hU m).mono hm).unique hb ((hU n).mono hn) t ⟨ht, le_rfl⟩
  set u : ℝ≥0 → X → ℝ := fun t => U (⌈(t : ℝ)⌉₊) t with hu
  have huU : ∀ (n : ℕ) (t : ℝ≥0), (t : ℝ) ≤ n → u t = U n t := fun n t ht => hUU t.2 (Nat.le_ceil _) ht
  have hu0 : u 0 = u₀ := by
    ext x
    have := (hU 0).eq 0 (by simp) x
    rw [huU 0 0 (by simp), NNReal.coe_zero, this]
    simp
  refine ⟨u, ⟨hu0, ?_, ?_⟩, ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    have hc : ContinuousOn (fun s : ℝ≥0 => U n s) {s | (s : ℝ) < n} :=
      (hU n).cont.comp NNReal.continuous_coe.continuousOn fun s hs => ⟨s.2, le_of_lt hs⟩
    have hopen : {s : ℝ≥0 | (s : ℝ) < n} ∈ nhds t := (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds hn
    refine (hc.continuousAt hopen).congr ?_
    filter_upwards [hopen] with s hs
    exact (huU n s (le_of_lt hs)).symm
  · intro t x
    have h := (hU ⌈(t : ℝ)⌉₊).eq t ⟨t.2, Nat.le_ceil _⟩ x
    rw [hu0]
    refine h.trans ?_
    rw [Real.toNNReal_coe]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    have : u s.toNNReal = U ⌈(t : ℝ)⌉₊ s := by
      rw [huU ⌈(t : ℝ)⌉₊ s.toNNReal (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2.trans (Nat.le_ceil _)), Real.coe_toNNReal _ hs.1]
    simp only [this]
  · rintro w ⟨hw0, hw⟩
    ext1 t
    have h1 := solvesOn_of_isForcedPath hw0 hw t
    have h2 := (hU ⌈(t : ℝ)⌉₊).mono (Nat.le_ceil _)
    simpa using h1.unique hb h2 t ⟨t.2, le_rfl⟩

end Phi44Eps.Proofs
