module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import SigmaModel.Proofs.Grad.CompactLift.Chart

/-!
The test functions of `GradCompactLift.Stmt` (Paper 2) are smooth only near the chart. A cutoff
around the unrotated prediction extends them to all configurations without changing them on the
support of the compact residual law (P2:L3186–3188).
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact SigmaModel.Grad
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

theorem isOpen_ambientChart_chart {n R : ℕ} [NeZero R] {τ : ℝ} :
    IsOpen (ambientChart (chart τ) : Set (Site R R → Amb n)) :=
  isOpen_iff_mem_nhds.mpr fun _ hv =>
    eventually_mem_ambientChart (v := fun v => v) (fun x => (continuous_apply x).continuousAt) hv

/-- The cutoff, equal to one below `(τ/10)²` and to zero above `(τ/9)²`. -/
@[expose] noncomputable def beta (τ s : ℝ) : ℝ :=
  Real.smoothTransition (((τ / 9) ^ 2 - s) / ((τ / 9) ^ 2 - (τ / 10) ^ 2))

theorem beta_den {τ : ℝ} (hτ : 0 < τ) : 0 < (τ / 9) ^ 2 - (τ / 10) ^ 2 := by
  nlinarith [mul_pos hτ hτ]

theorem beta_one {τ s : ℝ} (hτ : 0 < τ) (h : s ≤ (τ / 10) ^ 2) : beta τ s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (beta_den hτ)]
  linarith

theorem beta_zero {τ s : ℝ} (hτ : 0 < τ) (h : (τ / 9) ^ 2 ≤ s) : beta τ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (beta_den hτ).le

theorem contDiff_beta (τ : ℝ) : ContDiff ℝ ∞ (beta τ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The test function multiplied by the cutoff around the configuration `T`. -/
@[expose] noncomputable def cutTest (τ : ℝ) (T : g.X → Amb d) (F : Config g.X d → ℝ)
    (q : Config g.X d) : ℝ :=
  (∏ x, beta τ (‖(q x : Amb d) - T x‖ ^ 2)) * F q

theorem cutTest_eq {τ : ℝ} (hτ : 0 < τ) {T : g.X → Amb d} (F : Config g.X d → ℝ)
    {q : Config g.X d} (h : ∀ x, ‖(q x : Amb d) - T x‖ ≤ τ / 10) : cutTest τ T F q = F q := by
  have h1 : (∏ x, beta τ (‖(q x : Amb d) - T x‖ ^ 2)) = 1 :=
    Finset.prod_eq_one fun x _ => beta_one hτ (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  rw [cutTest, h1, one_mul]

theorem contDiffOn_cutTest {τ : ℝ} (hτ : 0 < τ) {T : g.X → Amb d}
    (hT : ∀ e : Bond g.fine, ‖T e.1 - T e.tip‖ < τ / 2) {F : Config g.X d → ℝ}
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart τ))) :
    ContDiffOn ℝ ∞ (normalizedExtension (cutTest τ T F)) (ambientChart univ) := by
  intro v hv
  refine ContDiffAt.contDiffWithinAt ?_
  have hv0 (x : g.X) : v x ≠ 0 := hv.1 x
  have hne : ∀ᶠ v' in 𝓝 v, ∀ x : g.X, v' x ≠ 0 :=
    eventually_all.mpr fun x => (continuous_apply x).continuousAt.eventually_ne (hv0 x)
  have hhat (x : g.X) : ContDiffAt ℝ ∞ (fun v' : g.X → Amb d => hat (v' x)) v :=
    contDiffAt_hat (f := fun v' : g.X → Amb d => v' x) (a := v) (contDiff_apply ℝ _ x).contDiffAt
      (hv0 x)
  by_cases h : ∀ x, ‖hat (v x) - T x‖ < τ / 8
  · have hmem : v ∈ ambientChart (chart τ) := by
      refine (mem_ambientChart_chart _ _).mpr ⟨hv0, fun e => ?_⟩
      have h1 := h e.1
      have h2 := h e.tip
      have h3 := hT e
      have e1 : hat (v e.1) - hat (v e.tip) = (hat (v e.1) - T e.1) + (T e.1 - T e.tip) -
          (hat (v e.tip) - T e.tip) := by abel
      rw [e1]
      refine (norm_sub_le _ _).trans_lt ?_
      have h4 := norm_add_le (hat (v e.1) - T e.1) (T e.1 - T e.tip)
      linarith
    have h1 := hF.contDiffAt (isOpen_ambientChart_chart.mem_nhds hmem)
    have h2 : ContDiffAt ℝ ∞ (fun v' : g.X → Amb d =>
        (∏ x, beta τ (‖hat (v' x) - T x‖ ^ 2)) * normalizedExtension F v') v := by
      refine (contDiffAt_prod fun x _ => ?_).mul h1
      exact (contDiff_beta τ).contDiffAt.comp v (((hhat x).sub contDiffAt_const).norm_sq ℝ)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hne] with v' hv'
    rw [normalizedExtension_of _ hv', normalizedExtension_of _ hv']
    rfl
  · obtain ⟨x, hx⟩ := not_forall.mp h
    have hx' : τ / 9 < ‖hat (v x) - T x‖ := by linarith [not_lt.mp hx]
    have hev : ∀ᶠ v' in 𝓝 v, τ / 9 < ‖hat (v' x) - T x‖ :=
      ((hhat x).continuousAt.sub continuousAt_const).norm.eventually_const_lt hx'
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hne, hev] with v' hv' hx''
    rw [normalizedExtension_of _ hv']
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ x) ?_) _
    exact beta_zero hτ (pow_le_pow_left₀ (by positivity) hx''.le 2)

/-- The compact residual law is carried by the configurations near the centres. -/
theorem ae_compactResidual (D : ConditionalData g d) (V : Config g.Y (d + 1))
    (hσ : 0 < D.tests.σ) :
    ∀ᵐ q ∂compactResidual D V,
      ∀ x, ‖(q x : Amb (d + 1)) - (D.centres V x : Amb (d + 1))‖ < 2 * D.tests.σ := by
  rw [ae_iff]
  set N : Set (Config g.X (d + 1)) := {q | ¬∀ x,
    ‖(q x : Amb (d + 1)) - (D.centres V x : Amb (d + 1))‖ < 2 * D.tests.σ} with hN
  have hNm : MeasurableSet N := by
    refine (IsOpen.measurableSet ?_).compl
    have e : {q : Config g.X (d + 1) | ∀ x,
        ‖(q x : Amb (d + 1)) - (D.centres V x : Amb (d + 1))‖ < 2 * D.tests.σ} =
        ⋂ x, {q : Config g.X (d + 1) |
          ‖(q x : Amb (d + 1)) - (D.centres V x : Amb (d + 1))‖ < 2 * D.tests.σ} := by
      ext q
      simp
    change IsOpen {q : Config g.X (d + 1) | ∀ x,
      ‖(q x : Amb (d + 1)) - (D.centres V x : Amb (d + 1))‖ < 2 * D.tests.σ}
    rw [e]
    exact isOpen_iInter_of_finite fun x => isOpen_lt
      ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm
      continuous_const
  unfold compactResidual Grid.conditionalFine
  rw [withDensity_apply _ hNm]
  refine setLIntegral_eq_zero hNm fun q hq => ?_
  obtain ⟨x, hx⟩ := not_forall.mp hq
  have hr : 2 * D.tests.σ ≤ residualChord q (D.centres V) x := not_lt.mp hx
  have hξ : D.tests.ξ (residualChord q (D.centres V) x) = 0 := by
    unfold Tests.ξ
    refine ite_eq_right ?_
    have := pow_le_pow_left₀ (by positivity) hr 2
    nlinarith
  have h0 : g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V = 0 := by
    unfold Grid.regularIntegrand
    rw [Finset.prod_eq_zero (Finset.mem_univ x) hξ, mul_zero]
  change ENNReal.ofReal _ = 0
  rw [h0, zero_div, ENNReal.ofReal_zero]

namespace Setup

variable (S : Setup g d)

theorem q_zero (x : g.X) : S.D.q S.V S.E 0 x = S.T0 x := by
  have h : euclidSite (0 : EuclidCoords g.X d) x = 0 := rfl
  have h' : S.E x 0 = 0 := by rw [← S.F0_apply, map_zero]
  unfold ConditionalData.q spinAt cutCoord
  rw [h, smul_zero, norm_zero, h', add_zero]
  simp only [T0]
  norm_num

theorem T0_bond (e : Bond g.fine) : ‖S.T0 e.1 - S.T0 e.tip‖ < S.D.tests.τ / 2 := by
  have h := (mem_ambientChart_chart _ _).mp (S.chartq 0).2
  have h1 := h.2 e
  have hn (x : g.X) : hat (S.D.q S.V S.E 0 x) = S.T0 x := by
    rw [S.q_zero]
    exact hat_eq_self (S.norm_T0 x)
  rwa [hn, hn] at h1

/-- Near the base point the centres stay close to the unrotated prediction. -/
theorem eventually_centres : ∀ᶠ v in 𝓝 S.v0, ∀ x : g.X,
    ‖normalizedExtension (fun V => (S.D.centres V x : Amb (d + 1))) v - S.T0 x‖ +
      2 * S.D.tests.σ < S.D.tests.τ / 16 := by
  refine eventually_all.mpr fun x => ?_
  have hτ := S.tau_pos
  have h4 : S.v0 ∈ ambientChart (chart (4 * S.D.tests.τ)) := by
    refine (mem_ambientChart_chart _ _).mpr
      ⟨fun Y => ne_zero_of_norm_one (norm_config S.V Y), fun e => ?_⟩
    have h := S.hV e
    simp only [S.hat_v0]
    unfold chord at h
    exact h.trans (by linarith)
  have hopen : IsOpen (ambientChart (chart (4 * S.D.tests.τ)) :
      Set (g.Y → Amb (d + 1))) := isOpen_ambientChart_chart
  have hc := ((S.smooth_centres x).continuousOn.continuousAt (hopen.mem_nhds h4))
  have h0 : normalizedExtension (fun V => (S.D.centres V x : Amb (d + 1))) S.v0 =
      (S.D.centres S.V x : Amb (d + 1)) := normalizedExtension_config _ S.V
  refine ((hc.sub continuousAt_const).norm.add continuousAt_const).eventually_lt_const ?_
  change ‖normalizedExtension (fun V => (S.D.centres V x : Amb (d + 1))) S.v0 - S.T0 x‖ +
    2 * S.D.tests.σ < S.D.tests.τ / 16
  rw [h0]
  have := S.margin x
  have h5 : S.D.pred S.V x = S.T0 x := rfl
  rw [h5] at this
  linarith

/-- The cut test function and the test function have the same compact expectation near the base
point. -/
theorem compact_eventually (F : Config g.X (d + 1) → ℝ) :
    normalizedExtension (fun V' => ∫ q, cutTest S.D.tests.τ S.T0 F q ∂compactResidual S.D V')
      =ᶠ[𝓝 S.v0] normalizedExtension (fun V' => ∫ q, F q ∂compactResidual S.D V') := by
  have h1 : ∀ᶠ v : g.Y → Amb (d + 1) in 𝓝 S.v0, ∀ Y, v Y ≠ 0 :=
    eventually_all.mpr fun Y => (continuous_apply Y).continuousAt.eventually_ne
      (ne_zero_of_norm_one (norm_config S.V Y))
  filter_upwards [h1, S.eventually_centres] with v hv hc
  unfold normalizedExtension
  rw [dite_eq_left hv, dite_eq_left hv]
  refine integral_congr_ae ?_
  filter_upwards [ae_compactResidual S.D (fun Y => unitSpin (v Y) (hv Y)) S.sigma_pos] with q hq
  have hτ := S.tau_pos
  refine cutTest_eq hτ F fun x => ?_
  have h2 := hc x
  have h3 : normalizedExtension (fun V => (S.D.centres V x : Amb (d + 1))) v =
      (S.D.centres (fun Y => unitSpin (v Y) (hv Y)) x : Amb (d + 1)) := by
    unfold normalizedExtension
    rw [dite_eq_left hv]
  rw [h3] at h2
  have h4 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d + 1))
    (S.D.centres (fun Y => unitSpin (v Y) (hv Y)) x : Amb (d + 1)) (S.T0 x)
  linarith [hq x]

end Setup

end SigmaModel.GradCompactLift
