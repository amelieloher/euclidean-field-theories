module

public import KPZ.Statements.Sec10.Boxes
public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Kernels
public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.Sec11.Units.Origin
import KPZ.Proofs.Sec11.Units.Height
import KPZ.Proofs.Sec11.Units.Rescale

/-! Proposition 11.3 (Every time scale), from the torus box, high-value, and stationary
height estimates. The origin-height coupling identifies the size and the time-changed
witness gives the strong limit in the new units. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

/-- Proposition 11.3. -/
theorem strong_limit_rescale_and_moments_holds_of
    (h1 : PeriodicBoxBounds.Stmt) (h2 : PeriodicHighValues.Stmt) (h4 : StationaryHeightBounds.Stmt) :
    strong_limit_rescale_and_moments.Stmt := by
  intro η Cw δ cStar G hw hG
  obtain ⟨c, E, hc, _, hE⟩ := Units.origin_limit_bounds (η := η) h1 h2 hw hG
  obtain ⟨Cm, hCm⟩ := Units.stationary_limit_moments (η := η) h4 hw
  let C := max G E
  have hC : 1 ≤ C := hG.2.2.2.1.trans (le_max_left _ _)
  have hCG : C⁻¹ ≤ G⁻¹ := inv_anti₀ (zero_lt_one.trans_le hG.2.2.2.1) (le_max_left _ _)
  refine ⟨C, c, Cm, hC, hc, ?_⟩
  intro Ω _ P _ Z hZ
  obtain ⟨S, hS⟩ := hZ
  let q := limitSize P (fun ω => (Z ω).1)
  change (∀ r hr, _) ∧ q 1 zero_lt_one = 1 ∧ _ ∧ _ ∧ _ ∧ _
  have hratio (r : ℝ) (hr : 0 < r) := Units.origin_ratio h1 hw hG hS r hr
  obtain ⟨hme, hhigh⟩ := hE Ω P Z S hS
  refine ⟨?_, ?_, ?_, hme.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
    hhigh, hCm Ω P Z S hS⟩
  · intro r hr
    obtain ⟨hLp, hq, ht⟩ := hratio r hr
    exact ⟨hLp, hq,
      fun S' hS' => (Units.origin_ratio h1 hw hG hS' r hr).2.2,
      Units.rescale_strong_limit hS hG hr hq ht⟩
  · have hh := (hratio 1 zero_lt_one).2.2
    have hconst : Tendsto (fun n => (S n).size η (1 * (S n).T) / (S n).size η (S n).T)
        atTop (𝓝 (1 : ℝ)) := by
      simpa only [one_mul, div_self (Units.size_pos (η := η) (S _).toKernelScale _).ne'] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique hh hconst
  · intro r r' hr' hrr'
    have hr := hr'.trans_le hrr'
    have htr := (hratio r hr).2.2
    have htr' := (hratio r' hr').2.2
    have hdiv := htr.div htr' (ne_of_gt (hratio r' hr').2.1)
    have hratio' : Tendsto (fun n => (S n).size η (r * (S n).T) / (S n).size η (r' * (S n).T))
        atTop (𝓝 (q r hr / q r' hr')) := by
      refine hdiv.congr' (Eventually.of_forall fun n => ?_)
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ (Units.size_pos (η := η) (S n).toKernelScale _).ne']
    have hh := Units.ratio_bounds hS.1 hG hr' hrr'
    exact ⟨(mul_le_mul_of_nonneg_right hCG (Real.rpow_nonneg (by positivity) _)).trans
        (ge_of_tendsto hratio' (hh.mono fun _ hn => hn.1)),
      (le_of_tendsto hratio' (hh.mono fun _ hn => hn.2)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))⟩

end KPZ
