module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# GradResidualPoincare: extension of a test from a chart (P2:L3597–3599)

A test which is smooth on the chart `chart τ` agrees on the smaller chart `chart (11τ/16)`,
together with its first derivative, with a test which is smooth on all spin configurations.
-/

public section

namespace SigmaModel.GradResidualPoincare

open SigmaModel.Compact SigmaModel.Grad Filter Set
open scoped Topology

variable {R n : ℕ} [NeZero R]

/-- The radial normalization of one site is smooth where that site does not vanish. -/
theorem contDiffAt_hat_apply {X : Type*} [Fintype X] {v : X → Amb n} (hv : ∀ x, v x ≠ 0) (x : X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : X → Amb n => hat (w x)) v :=
  ContDiffAt.comp (g := hat) (f := fun w : X → Amb n => w x) v
    (CompactMinimumTools.hat_contDiffAt (hv x)) (contDiff_apply ℝ _ x).contDiffAt

/-- A test which is smooth on a chart has a smooth extension to all configurations which keeps
its values and first derivatives on the chart of radius `11τ/16`. -/
theorem exists_chart_extension {τ : ℝ} (hτ : 0 < τ) (F : Config (Site R R) n → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ))) :
    ∃ G : Config (Site R R) n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart Set.univ) ∧
      ∀ q ∈ chart (11*τ/16), G q = F q ∧ derivative G q = derivative F q := by
  set a : ℝ := (11*τ/16)^2 with ha
  set b : ℝ := (3*τ/4)^2 with hb
  have hab : 0 < b - a := by
    rw [ha, hb]
    nlinarith [mul_pos hτ hτ]
  let ρ : ℝ → ℝ := fun s => Real.smoothTransition ((b - s) / (b - a))
  have hρ1 : ∀ s ≤ a, ρ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div hab).mpr (by linarith))
  have hρ0 : ∀ s, b ≤ s → ρ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hab.le)
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  let G : Config (Site R R) n → ℝ := fun q => (∏ e : Bond R, ρ (chord q e ^ 2)) * F q
  let C : (Site R R → Amb n) → ℝ :=
    fun v => ∏ e : Bond R, ρ (‖hat (v e.1) - hat (v e.tip)‖ ^ 2)
  have hext : ∀ v : Site R R → Amb n, (∀ x, v x ≠ 0) →
      normalizedExtension G v = C v * normalizedExtension F v := by
    intro v hv
    unfold normalizedExtension
    rw [dite_eq_left hv, dite_eq_left hv]
    rfl
  have hG : ∀ q ∈ chart (11*τ/16), G q = F q := by
    intro q hq
    have h1 : (∏ e : Bond R, ρ (chord q e ^ 2)) = 1 :=
      Finset.prod_eq_one fun e _ => hρ1 _ (pow_le_pow_left₀ (norm_nonneg _) (hq e).le 2)
    change (∏ e : Bond R, ρ (chord q e ^ 2)) * F q = F q
    rw [h1, one_mul]
  have hU : IsOpen (ambientChart (Set.univ : Set (Config (Site R R) n))) :=
    CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
  have hC : ∀ v : Site R R → Amb n, (∀ x, v x ≠ 0) → ContDiffAt ℝ (⊤ : ℕ∞) C v := by
    intro v hv
    refine contDiffAt_prod fun e _ => hρ.contDiffAt.comp v (ContDiffAt.norm_sq ℝ ?_)
    exact (contDiffAt_hat_apply hv e.1).sub (contDiffAt_hat_apply hv e.tip)
  refine ⟨G, fun v hv => ContDiffAt.contDiffWithinAt ?_, fun q hq => ⟨hG q hq, ?_⟩⟩
  · obtain ⟨hnz, -⟩ := hv
    have hev : ∀ᶠ w in 𝓝 v, normalizedExtension G w = C w * normalizedExtension F w := by
      filter_upwards [hU.mem_nhds (show v ∈ ambientChart Set.univ from ⟨hnz, trivial⟩)] with w hw
      exact hext w hw.1
    by_cases hc : v ∈ ambientChart (chart τ)
    · have hFv := hF.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _
        (CompactLocalCentres.isOpen_chart τ)).mem_nhds hc)
      exact ((hC v hnz).mul hFv).congr_of_eventuallyEq hev
    · have : ∃ e : Bond R, τ ≤ ‖hat (v e.1) - hat (v e.tip)‖ := by
        by_contra h
        simp only [not_exists, not_le] at h
        exact hc ⟨hnz, fun e => h e⟩
      obtain ⟨e, he⟩ := this
      have hcont : ContinuousAt (fun w : Site R R → Amb n => ‖hat (w e.1) - hat (w e.tip)‖) v := by
        exact ((contDiffAt_hat_apply hnz e.1).continuousAt.sub
          (contDiffAt_hat_apply hnz e.tip).continuousAt).norm
      have hfar : ∀ᶠ w in 𝓝 v, 3*τ/4 < ‖hat (w e.1) - hat (w e.tip)‖ :=
        hcont.eventually_const_lt (lt_of_lt_of_le (by linarith) he)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev, hfar] with w hw hw'
      have h0 : C w = 0 := Finset.prod_eq_zero (Finset.mem_univ e)
        (hρ0 _ (pow_le_pow_left₀ (by positivity) hw'.le 2))
      rw [hw, h0, zero_mul]
  · refine Filter.EventuallyEq.fderiv_eq ?_
    have hopen := CompactLocalCentres.isOpen_ambientChart
      (chart (n := n) (R := R) (11*τ/16)) (CompactLocalCentres.isOpen_chart _)
    filter_upwards [hopen.mem_nhds (CompactLocalCentres.ambientChart_coe _ q hq)] with w hw
    obtain ⟨hnz, hw⟩ := hw
    unfold normalizedExtension
    rw [dite_eq_left hnz, dite_eq_left hnz]
    exact hG _ hw

end SigmaModel.GradResidualPoincare
