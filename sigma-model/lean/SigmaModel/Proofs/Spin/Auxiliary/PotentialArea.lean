module

public import SigmaModel.Defs.Spins
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Area correction for `SpinAuxPotentialBound.Stmt`
L3300 and L3326. Factor the squared chart scale out of the logarithm before
taking derivatives.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.SpinAuxPotential

open LiftFlatScore

private theorem log_factor :
    ∃ f : ℝ → ℝ, (∀ x, Real.log (1 - x) = x * f x) ∧
      ∀ x, x < 1 → ContDiffAt ℝ 4 f x := by
  have ha : AnalyticAt ℝ (fun x : ℝ => Real.log (1 - x)) 0 := by
    have h : AnalyticAt ℝ (fun x : ℝ => 1 - x) 0 := analyticAt_const.sub analyticAt_id
    exact h.log (by norm_num)
  obtain ⟨f, hf, he⟩ := ha.exists_eq_sum_add_pow_mul 1
  have he' (x : ℝ) : Real.log (1 - x) = x * f x := by simpa using he x
  refine ⟨f, he', fun x hx => ?_⟩
  by_cases hz : x = 0
  · simpa only [hz] using (hf.contDiffAt : ContDiffAt ℝ 4 f 0)
  have hlog : ContDiffAt ℝ 4 (fun y : ℝ => Real.log (1 - y)) x :=
    (contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr hx).ne'
  apply (hlog.div contDiffAt_id hz).congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set ℝ)ᶜ from hz)]
    with y hy
  apply (eq_div_iff (show y ≠ 0 from hy)).mpr
  change f y * y = Real.log (1 - y)
  rw [he', mul_comm]

/-- A site's logarithmic area term has the squared chart scale as a jet factor. -/
theorem area_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
      {t A : ℝ} {u : E → Amb n}, 0 ≤ t → t ≤ 1 / 4096 → 1 ≤ A →
      ‖u p‖ ≤ 1 → JetAt 4 u p A →
      JetAt 4 (fun q => Real.log (1 - t * ‖u q‖ ^ 2)) p (t * (24 * C * A ^ 4)) := by
  obtain ⟨f, hf, hs⟩ := log_factor
  let K := Metric.closedBall (0 : ℝ) (1 / 4096) ×ˢ Metric.closedBall (0 : Amb n) 1
  let F := fun q : ℝ × Amb n => ‖q.2‖ ^ 2 * f (q.1 * ‖q.2‖ ^ 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hd (q : ℝ × Amb n) (hq : q ∈ K) : ContDiffAt ℝ 4 F q := by
    have hu : ‖q.2‖ ≤ 1 := by simpa using hq.2
    have ht : ‖q.1‖ ≤ 1 / 4096 := by simpa using hq.1
    have hq' : q.1 * ‖q.2‖ ^ 2 < 1 := by
      apply lt_of_le_of_lt _ (by norm_num : (1 / 4096 : ℝ) < 1)
      exact (mul_le_mul (le_abs_self q.1 |>.trans ht) (by nlinarith [norm_nonneg q.2])
        (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4096)).trans_eq (mul_one _)
    have hnorm : ContDiffAt ℝ 4 (fun q : ℝ × Amb n => ‖q.2‖ ^ 2) q := by
      simpa only [← real_inner_self_eq_norm_sq] using contDiffAt_snd.inner ℝ contDiffAt_snd
    exact hnorm.mul ((hs _ hq').comp q (contDiffAt_fst.mul hnorm))
  obtain ⟨C, hC, h⟩ := JetAt.compact hK hd
  refine ⟨C, hC, ?_⟩
  intro E _ _ p t A u ht ht' hA hu hj
  have hnorm : ‖t‖ ≤ 1 / 4096 := by rwa [Real.norm_of_nonneg ht]
  have hp : (t, u p) ∈ K := ⟨by simpa using hnorm, by simpa using hu⟩
  have htA : ‖t‖ ≤ A := hnorm.trans ((by norm_num : (1 / 4096 : ℝ) ≤ 1).trans hA)
  have h₁ := ((JetAt.const 4 t p).mono htA).pair hj
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have h₂ : JetAt 4 (fun q => F (t, u q)) p (24 * C * A ^ 4) := by
    simpa only [Function.comp_def, max_self, max_eq_right hA, hfac] using h₁.comp (h _ hp)
  have he : (fun q => t • F (t, u q)) = fun q => Real.log (1 - t * ‖u q‖ ^ 2) := by
    funext q
    rw [hf]
    simp only [F, smul_eq_mul]
    ring
  simpa only [he, Real.norm_of_nonneg ht] using h₂.smul t

end SigmaModel.SpinAuxPotential
