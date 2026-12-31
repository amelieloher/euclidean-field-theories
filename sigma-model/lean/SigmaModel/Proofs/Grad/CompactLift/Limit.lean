module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import SigmaModel.Proofs.Grad.CompactLift.Joint
public import SigmaModel.Proofs.Grad.CompactLift.Cutoff
public import SigmaModel.Proofs.Grad.CompactLift.Weak
public import SigmaModel.Proofs.Grad.FrameRule.NormalizedWallLimit
public import SigmaModel.Proofs.Prob.Limits.WeakPairing

/-!
`GradCompactLift.Stmt`, Paper 2, l.grad.lift/compact, P2:L3184–3188: the joint laws of the
coordinates and of the velocities of the wall approximations are tight at fixed volume, and every
limit gives the compact lift of the derivative. The limit of the normalized finite wall laws and
of their first jets is `GradNormalizedWallLimit.proof`.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact SigmaModel.Grad
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

-- `SigmaModel.SpinVelocity` (window variations) would otherwise shadow the pair type used here
local notation "SpinVelocity" => SigmaModel.Grad.SpinVelocity

variable {g : Grid} {d : ℕ}

theorem continuous_test {X : Type*} [Fintype X] {n : ℕ} {F : Config X n → ℝ}
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ)) : Continuous F := by
  have hmem (q : Config X n) : (fun x => (q x : Amb n)) ∈ ambientChart (univ : Set (Config X n)) :=
    ⟨fun x => ne_zero_of_norm_one (norm_config q x), mem_univ _⟩
  have h1 : F = fun q => normalizedExtension F (fun x => (q x : Amb n)) :=
    funext fun q => (normalizedExtension_config F q).symm
  rw [h1]
  exact hF.continuousOn.comp_continuous
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)) hmem

/-- The frame carried to the base point is the frame. -/
theorem localFrame_self (D : ConditionalData g d) (V : Config g.Y (d + 1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (D.pred V) E) : D.localFrame V E V = E := by
  funext x u
  unfold ConditionalData.localFrame transport
  rw [(hE x).2.2 u, zero_div, zero_smul, sub_zero]

/-- A conditional coupling makes the unregularized Gibbs weight integrable. -/
theorem integrable_weight_of_coupling {D : ConditionalData g d} {V : Config g.Y (d + 1)}
    {E : Frame d g.X} {N : ℕ} {a CE : ℝ} {Cp cp : ℝ≥0 → ℝ}
    (h : ConditionalCoupling D V E N a CE Cp cp) : Integrable (weight D.b (D.W V E)) := by
  obtain ⟨ν, hν, hc, -⟩ := h
  have hp : IsProbabilityMeasure (euclidLaw D.b (D.W V E)) := by
    rw [← hc.1]
    infer_instance
  by_contra hn
  have h0 : euclidPartition D.b (D.W V E) = 0 := integral_undef hn
  have h1 := hp.measure_univ
  unfold euclidLaw at h1
  rw [h0, inv_zero, ENNReal.ofReal_zero, zero_smul] at h1
  simp at h1

/-- A bound in `L²` with a finite real constant. -/
theorem memLp_two_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {f : α → Amb n} {c : ℝ} (hc : 0 ≤ c) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal c) :
    MemLp f 2 μ ∧ euclidLp μ 2 f ≤ c := by
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  unfold euclidLp
  rw [ENNReal.coe_ofNat]
  exact ENNReal.toReal_le_of_le_ofReal hc h

namespace Setup

variable (S : Setup g d) (w : g.Y → Amb (d + 1))

/-- Test functions of the output configuration have the same derivative as their cut versions
near the support of the compact residual law. -/
theorem fderiv_cutTest (F : Config g.X (d + 1) → ℝ) (q : Config g.X (d + 1))
    (h : ∀ x, ‖(q x : Amb (d + 1)) - S.T0 x‖ < S.D.tests.τ / 16) :
    fderiv ℝ (normalizedExtension (cutTest S.D.tests.τ S.T0 F)) (Bg.ambientConfig q) =
      fderiv ℝ (normalizedExtension F) (Bg.ambientConfig q) := by
  have hτ := S.tau_pos
  refine Filter.EventuallyEq.fderiv_eq ?_
  have h1 : ∀ᶠ v : g.X → Amb (d + 1) in 𝓝 (Bg.ambientConfig q), ∀ x, v x ≠ 0 :=
    eventually_all.mpr fun x => (continuous_apply x).continuousAt.eventually_ne
      (ne_zero_of_norm_one (norm_config q x))
  have h2 : ∀ᶠ v : g.X → Amb (d + 1) in 𝓝 (Bg.ambientConfig q),
      ∀ x, ‖hat (v x) - S.T0 x‖ < S.D.tests.τ / 10 := by
    refine eventually_all.mpr fun x => ?_
    have hc : ContinuousAt (fun v : g.X → Amb (d + 1) => hat (v x)) (Bg.ambientConfig q) :=
      continuousAt_hat (f := fun v : g.X → Amb (d + 1) => v x)
        (continuous_apply x).continuousAt (ne_zero_of_norm_one (norm_config q x))
    refine ((hc.sub continuousAt_const).norm).eventually_lt_const ?_
    have h3 : hat (Bg.ambientConfig q x) = (q x : Amb (d + 1)) :=
      hat_eq_self (norm_config q x)
    change ‖hat (Bg.ambientConfig q x) - S.T0 x‖ < S.D.tests.τ / 10
    rw [h3]
    linarith [h x]
  filter_upwards [h1, h2] with v hv hv'
  rw [normalizedExtension_of _ hv, normalizedExtension_of _ hv]
  exact cutTest_eq hτ F fun x => (hv' x).le

/-! ### The limit of the finite walls -/

/-- The normalized limit of the finite walls, for the value and the first derivative. -/
theorem tendsto_jet_familyMean
    (hZ : 0 < g.regularFactor S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z S.V)
    {F : Config g.X (d + 1) → ℝ}
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ))
    (k : ℕ) (hk : k ≤ 1) (I : Fin k → g.Y) (v : Fin k → Amb (d + 1)) :
    Tendsto (fun m => jet (S.familyMean m F) S.V I v) atTop
      (𝓝 (jet (fun V' => ∫ q, F q ∂compactResidual S.D V') S.V I v)) := by
  have hjet := GradNormalizedWallLimit.proof d S.hd g S.D
  obtain ⟨c₁, B₁, a₁, csp, M', p, Cc, ac, Ch, ch, vh, M, Ader, j, hin⟩ := S.input
  exact hjet c₁ B₁ a₁ csp M' p Cc ac Ch ch vh M Ader j hin S.V S.hV S.E S.frame
    S.margin S.chartq S.conv hZ F hF k hk I v

theorem tendsto_familyMean
    (hZ : 0 < g.regularFactor S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z S.V)
    {F : Config g.X (d + 1) → ℝ}
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ)) :
    Tendsto (fun m => S.familyMean m F S.V) atTop
      (𝓝 (∫ q, F q ∂compactResidual S.D S.V)) := by
  have h2 := S.tendsto_jet_familyMean hZ hF 0 zero_le_one Fin.elim0 Fin.elim0
  have h3 (U : Config g.Y (d + 1) → ℝ) :
      jet U S.V (Fin.elim0 : Fin 0 → g.Y) (Fin.elim0 : Fin 0 → Amb (d + 1)) = U S.V := by
    unfold jet
    rw [iteratedFDeriv_zero_apply]
    exact normalizedExtension_config U S.V
  simpa only [h3] using h2

theorem tendsto_fderiv_familyMean
    (hZ : 0 < g.regularFactor S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z S.V)
    {F : Config g.X (d + 1) → ℝ}
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ)) :
    Tendsto (fun m => fderiv ℝ (normalizedExtension (S.familyMean m F)) S.v0 w) atTop
      (𝓝 (fderiv ℝ (normalizedExtension fun V' => ∫ q, F q ∂compactResidual S.D V')
        S.v0 w)) := by
  have hsum (U : Config g.Y (d + 1) → ℝ) :
      ∑ Y, jet U S.V (fun _ : Fin 1 => Y) (fun _ => w Y) =
        fderiv ℝ (normalizedExtension U) S.v0 w := by
    conv_rhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    unfold jet
    rw [iteratedFDeriv_one_apply]
    rfl
  have h : Tendsto (fun m => ∑ Y, jet (S.familyMean m F) S.V
        (fun _ : Fin 1 => Y) (fun _ => w Y)) atTop
      (𝓝 (∑ Y, jet (fun V' => ∫ q, F q ∂compactResidual S.D V') S.V
        (fun _ : Fin 1 => Y) (fun _ => w Y))) :=
    tendsto_finsetSum _ fun Y _ =>
      S.tendsto_jet_familyMean hZ hF 1 le_rfl (fun _ => Y) (fun _ => w Y)
  simpa only [hsum] using h

variable {u : EuclidCoords g.X d → EuclidCoords g.X d} {a : ℝ} {Cp cp : ℝ≥0 → ℝ} {m : ℕ → ℕ}
  (W : ∀ n, S.WallData w u a Cp cp (m n))
  {lam : ProbabilityMeasure (EuclidCoords g.X d × SpinVelocity g d)}
  (hlim : Tendsto (fun n => S.jointP w (W n)) atTop (𝓝 lam))

include hlim

theorem limit_fst : lam.toMeasure.map Prod.fst = euclidLaw S.D.b (S.D.W S.V S.E) := by
  have : IsFiniteMeasure (euclidLaw S.D.b (S.D.W S.V S.E)) := by
    rw [← S.joint_fst w (W 0)]
    have := S.isProbabilityMeasure_joint w (W 0)
    infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    (f.compContinuous ⟨Prod.fst, continuous_fst⟩)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
  change ∫ z, f z ∂euclidLaw S.D.b (S.D.W S.V S.E) = ∫ z, f z.1 ∂(S.joint w (W n))
  rw [← S.joint_fst w (W n), integral_map measurable_fst.aemeasurable
    f.continuous.aestronglyMeasurable]

theorem limit_spin (hm : Tendsto m atTop atTop)
    (hZ : 0 < g.regularFactor S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z S.V) :
    lam.toMeasure.map (fun z => z.2.1) = compactResidual S.D S.V := by
  have hsp : Continuous fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.1 :=
    continuous_fst.comp continuous_snd
  have hmean (F : Config g.X (d + 1) → ℝ)
      (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ)) :
      ∫ q, F q ∂(lam.toMeasure.map fun z => z.2.1) = ∫ q, F q ∂compactResidual S.D S.V := by
    have hFc : Continuous F := continuous_test hF
    rw [integral_map hsp.aemeasurable hFc.aestronglyMeasurable]
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
      ((BoundedContinuousFunction.mkOfCompact ⟨F, hFc⟩).compContinuous ⟨_, hsp⟩)
    refine tendsto_nhds_unique h1 (((S.tendsto_familyMean hZ hF).comp hm).congr fun n => ?_)
    change (∫ z, normalizedExtension F (S.D.q S.V (S.D.localFrame S.V S.E S.V) z)
        ∂euclidLaw S.D.b (S.D.WM S.V (S.D.localFrame S.V S.E S.V) (m n))) =
      ∫ z, F z.2.1 ∂(S.joint w (W n))
    rw [localFrame_self S.D S.V S.E S.frame, S.integral_joint_spin w (W n) hFc]
    have h4 (z : EuclidCoords g.X d) :
        normalizedExtension F (S.D.q S.V S.E z) = F (S.spin z) :=
      normalizedExtension_config F (S.spin z)
    simp only [h4]
  have hcr1 : compactResidual S.D S.V univ = 1 := by
    have h1c : ContDiffOn ℝ ∞ (normalizedExtension fun _ : Config g.X (d + 1) => (1 : ℝ))
        (ambientChart univ) := by
      refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
      rw [normalizedExtension_of _ hv.1]
    have : IsProbabilityMeasure (lam.toMeasure.map fun z => z.2.1) :=
      (inferInstance : IsProbabilityMeasure (lam.toMeasure.map fun z => z.2.1))
    have h := hmean _ h1c
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
    exact (ENNReal.toReal_eq_one_iff _).mp h.symm
  have : IsProbabilityMeasure (compactResidual S.D S.V) := ⟨hcr1⟩
  exact config_measure_ext _ _ hmean

theorem limit_tangent : ∀ᵐ z ∂lam.toMeasure, Grad.Tangent z.2.1 z.2.2 := by
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
    (isClosed_tangentSet (g := g) (d := d))
  have h3 : (fun n => (S.jointP w (W n)).toMeasure (tangentSet g d)) = fun _ => (1 : ℝ≥0∞) :=
    funext fun n => S.joint_tangentSet w (W n)
  rw [h3, limsup_const] at h2
  have h4 : lam.toMeasure (tangentSet g d) = 1 := le_antisymm prob_le_one h2
  rw [ae_iff]
  change lam.toMeasure (tangentSet g d)ᶜ = 0
  rw [prob_compl_eq_zero_iff isClosed_tangentSet.measurableSet]
  exact h4

theorem limit_spin_le {K : ℝ≥0} (hK : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord S.D.trunc τ z - cutCoord S.D.trunc τ z'‖ ≤ K * ‖z - z'‖) (x : g.X) :
    eLpNorm (fun z : EuclidCoords g.X d × SpinVelocity g d =>
      (z.2.1 x : Amb (d + 1)) - S.D.q S.V S.E z.1 x) 2 lam.toMeasure ≤
      ENNReal.ofReal (2 * K * (Cp 2 * Real.exp (-cp 2 * S.D.b))) := by
  have hfc : Continuous fun z : EuclidCoords g.X d × SpinVelocity g d =>
      (z.2.1 x : Amb (d + 1)) - S.D.q S.V S.E z.1 x :=
    (continuous_subtype_val.comp ((continuous_apply x).comp
      (continuous_fst.comp continuous_snd))).sub ((S.continuous_q_site x).comp continuous_fst)
  exact eLpNorm_two_le_of_tendsto hlim hfc _ fun n => S.eLpNorm_spin_joint_le w (W n) hK x

/-- The velocities are close to the Euclidean lift also in the limit; the lift is only in `L²`,
so it is first replaced by a continuous function. -/
theorem limit_vel_le (x : g.X) :
    eLpNorm (fun z : EuclidCoords g.X d × SpinVelocity g d =>
      z.2.2 x - liftVelocity S.D S.V S.E w u z.1 x) 2 lam.toMeasure ≤
      ENNReal.ofReal (Cp 2 * S.D.H a w x * Real.exp (-cp 2 * S.D.b)) := by
  set A : ℝ≥0∞ := ENNReal.ofReal (Cp 2 * S.D.H a w x * Real.exp (-cp 2 * S.D.b)) with hA
  set L : EuclidCoords g.X d → Amb (d + 1) :=
    fun z => liftVelocity S.D S.V S.E w u z x with hLdef
  set μ := euclidLaw S.D.b (S.D.W S.V S.E) with hμ
  have hL : MemLp L 2 μ := ((W 0).lift2 x).1
  have : IsProbabilityMeasure μ := by
    rw [hμ, ← S.joint_fst w (W 0)]
    have := S.isProbabilityMeasure_joint w (W 0)
    infer_instance
  have hfst : lam.toMeasure.map Prod.fst = μ := S.limit_fst w W hlim
  have hvc : Continuous fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x :=
    (continuous_apply x).comp (continuous_snd.comp continuous_snd)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 :=
    (ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')).ne'
  obtain ⟨gc, -, hgc, hgcc, -⟩ := hL.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε2
  have hgm (ρ : Measure (EuclidCoords g.X d × SpinVelocity g d))
      (hρ : ρ.map Prod.fst = μ) :
      eLpNorm (fun z => L z.1 - gc z.1) 2 ρ ≤ (ε : ℝ≥0∞) / 2 := by
    have h := eLpNorm_comp_measurePreserving (p := 2) (g := L - gc) (f := Prod.fst) (μ := ρ)
      (ν := μ) (hL.aestronglyMeasurable.sub hgcc.aestronglyMeasurable) ⟨measurable_fst, hρ⟩
    exact h.le.trans hgc
  have hfc : Continuous fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x - gc z.1 :=
    hvc.sub (hgcc.comp continuous_fst)
  have h1 : eLpNorm (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x - gc z.1)
      2 lam.toMeasure ≤ A + (ε : ℝ≥0∞) / 2 := by
    refine eLpNorm_two_le_of_tendsto hlim hfc _ fun n => ?_
    change eLpNorm (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x - gc z.1) 2
      (S.joint w (W n)) ≤ _
    have e : (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x - gc z.1) =
        (fun z => z.2.2 x - L z.1) + fun z => L z.1 - gc z.1 := by
      funext z
      simp
    rw [e]
    exact (eLpNorm_add_le one_le_two).trans
      (add_le_add (S.eLpNorm_vel_joint_le w (W n) x) (hgm _ (S.joint_fst w (W n))))
  have e : (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x - L z.1) =
      (fun z => z.2.2 x - gc z.1) - fun z => L z.1 - gc z.1 := by
    funext z
    simp
  change eLpNorm (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x - L z.1) 2
    lam.toMeasure ≤ A + ε
  rw [e]
  refine (eLpNorm_sub_le one_le_two).trans ((add_le_add h1 (hgm _ hfst)).trans_eq ?_)
  rw [add_assoc, ENNReal.add_halves]

/-- The derivative identity in the limit. -/
theorem limit_derivative (hm : Tendsto m atTop atTop)
    (hZ : 0 < g.regularFactor S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z S.V)
    (hρ : Integrable (weight S.D.b (S.D.W S.V S.E))) {γ : ℝ}
    (hconv : ∀ n, EuclidPotential (S.D.WM S.V S.E (m n)) γ)
    (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0) (F : Config g.X (d + 1) → ℝ)
    (hF : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart S.D.tests.τ))) :
    Integrable (fun z => Grad.derivative F z.2.1 z.2.2) lam.toMeasure ∧
      Grad.derivative (fun V' => ∫ q, F q ∂compactResidual S.D V') S.V w =
        ∫ z, Grad.derivative F z.2.1 z.2.2 ∂lam.toMeasure := by
  set Fc := cutTest S.D.tests.τ S.T0 F with hFcdef
  have hFc : ContDiffOn ℝ ∞ (normalizedExtension Fc) (ambientChart univ) :=
    contDiffOn_cutTest S.tau_pos S.T0_bond hF
  have hsp : Continuous fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.1 :=
    continuous_fst.comp continuous_snd
  -- the cut test has the same derivative on the support of the limit
  have hae : ∀ᵐ z ∂lam.toMeasure, testD Fc z = Grad.derivative F z.2.1 z.2.2 := by
    have h1 : ∀ᵐ q ∂(lam.toMeasure.map fun z => z.2.1), ∀ x,
        ‖(q x : Amb (d + 1)) - (S.D.centres S.V x : Amb (d + 1))‖ < 2 * S.D.tests.σ := by
      rw [S.limit_spin w W hlim hm hZ]
      exact ae_compactResidual S.D S.V S.sigma_pos
    filter_upwards [ae_of_ae_map hsp.aemeasurable h1] with z hz
    have h2 (x : g.X) : ‖(z.2.1 x : Amb (d + 1)) - S.T0 x‖ < S.D.tests.τ / 16 := by
      have h3 := S.margin x
      have h4 : S.D.pred S.V x = S.T0 x := rfl
      rw [h4] at h3
      have h5 := norm_sub_le_norm_sub_add_norm_sub (z.2.1 x : Amb (d + 1))
        (S.D.centres S.V x : Amb (d + 1)) (S.T0 x)
      have h6 := S.tau_pos
      linarith [hz x]
    change fderiv ℝ (normalizedExtension Fc) (Bg.ambientConfig z.2.1) z.2.2 =
      fderiv ℝ (normalizedExtension F) (Bg.ambientConfig z.2.1) z.2.2
    rw [hFcdef, S.fderiv_cutTest F z.2.1 h2]
  -- uniform integrability
  obtain ⟨C, -, hC⟩ := exists_bound_testD (g := g) (d := d) hFc
  set C0 := S.momentConst w a Cp cp with hC0
  have hbound (n : ℕ) : ∫⁻ z, ENNReal.ofReal (|testD Fc z| ^ 2) ∂(S.jointP w (W n)).toMeasure ≤
      ENNReal.ofReal (C ^ 2) * C0 ^ 2 := by
    refine (lintegral_mono hC).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (S.lintegral_joint_le w (W n)) _
  obtain ⟨-, hint, hcv⟩ := ProbWeakPairing.proof (EuclidCoords g.X d × SpinVelocity g d)
    (fun n => S.jointP w (W n)) lam hlim (testD Fc) _ (continuous_testD hFc)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top (S.momentConst_ne_top w a Cp cp).lt_top)) hbound
  refine ⟨hint.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  have hGG : fderiv ℝ (normalizedExtension fun V' => ∫ q, Fc q ∂compactResidual S.D V') S.v0 =
      fderiv ℝ (normalizedExtension fun V' => ∫ q, F q ∂compactResidual S.D V') S.v0 :=
    (S.compact_eventually F).fderiv_eq
  change fderiv ℝ (normalizedExtension fun V' => ∫ q, F q ∂compactResidual S.D V') S.v0 w =
    ∫ z, testD Fc z ∂lam.toMeasure
  rw [← hGG]
  refine tendsto_nhds_unique ((S.tendsto_fderiv_familyMean w hZ hFc).comp hm)
    (hcv.congr fun n => ?_)
  exact (S.fderiv_familyMean_joint w (W n) hρ (hconv n) hw hFc).symm

omit hlim

/-- Paper 2, P2:L3184–3188, for the data of the target. -/
theorem exists_coupling (hw : ∀ Y, inner ℝ (S.v0 Y) (w Y) = 0)
    (hu : IsResponse S.D S.V S.E w u) {CE : ℝ} (hCp : ∀ p, 0 < Cp p ∧ 0 < cp p)
    (hvalid : (gradVariation S.D S.V S.E w).Valid S.D S.V S.E CE a)
    (hZ : 0 < g.regularFactor S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z S.V)
    (hcoup : ∃ N₀, ∀ N ≥ N₀, ConditionalCoupling S.D S.V S.E N a CE Cp cp)
    {K : ℝ≥0} (hK : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord S.D.trunc τ z - cutCoord S.D.trunc τ z'‖ ≤ K * ‖z - z'‖) :
    ∃ ν : Measure (EuclidCoords g.X d × SpinVelocity g d),
      GradCompactCoupling S.D S.V S.E w u a (2 * K * Cp 2 + Cp 2 + Cp 4) (cp 2) ν := by
  obtain ⟨N₀, hN⟩ := hcoup
  obtain ⟨γ, N₁, -, hconvex⟩ := S.conv
  have hρ : Integrable (weight S.D.b (S.D.W S.V S.E)) :=
    integrable_weight_of_coupling (hN _ (le_max_left N₀ N₁))
  have hwd (n : ℕ) : Nonempty (S.WallData w u a Cp cp (max N₀ N₁ + n)) :=
    S.nonempty_wallData w hw hu hvalid hρ
      (hN _ ((le_max_left _ _).trans (Nat.le_add_right _ _)))
  have W0 := fun n => Classical.choice (hwd n)
  have : IsProbabilityMeasure (euclidLaw S.D.b (S.D.W S.V S.E)) := by
    rw [← S.joint_fst w (W0 0)]
    have := S.isProbabilityMeasure_joint w (W0 0)
    infer_instance
  obtain ⟨lam, k, hk, hlim⟩ := exists_weak_limit (fun n => S.jointP w (W0 n))
    (euclidLaw S.D.b (S.D.W S.V S.E)) (fun n => S.joint_fst w (W0 n))
    (S.momentConst w a Cp cp ^ 2) (ENNReal.pow_ne_top (S.momentConst_ne_top w a Cp cp))
    (fun n => S.lintegral_joint_le w (W0 n))
  have hm : Tendsto (fun n => max N₀ N₁ + k n) atTop atTop :=
    tendsto_atTop_mono (fun n => (hk.id_le n).trans (Nat.le_add_left _ _)) tendsto_id
  set W := fun n => W0 (k n) with hW
  have hlim' : Tendsto (fun n => S.jointP w (W n)) atTop (𝓝 lam) := hlim
  have hfst := S.limit_fst w W hlim'
  set B : ℝ := 2 * K * Cp 2 + Cp 2 + Cp 4 with hB
  have hCp2 := (hCp 2).1
  have hCp4 := (hCp 4).1
  have hKC : 0 ≤ 2 * (K : ℝ) * Cp 2 := by positivity
  have he : 0 ≤ Real.exp (-cp 2 * S.D.b) := (Real.exp_pos _).le
  refine ⟨lam.toMeasure, inferInstance, hfst, S.limit_spin w W hlim' hm hZ,
    S.limit_tangent w W hlim', fun x => ?_,
    fun F hF => S.limit_derivative w W hlim' hm hZ hρ
      (fun n => hconvex _ ((le_max_right _ _).trans (Nat.le_add_right _ _))) hw F hF⟩
  have hH : 0 ≤ S.D.H a w x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have h1 := memLp_two_of_le (by positivity) (S.limit_spin_le w W hlim' hK x)
  have h2 := memLp_two_of_le (mul_nonneg (mul_nonneg hCp2.le hH) he)
    (S.limit_vel_le w W hlim' x)
  have hL : MemLp (fun z : EuclidCoords g.X d × SpinVelocity g d =>
      liftVelocity S.D S.V S.E w u z.1 x) 2 lam.toMeasure :=
    ((W 0).lift2 x).1.comp_measurePreserving ⟨measurable_fst, hfst⟩
  have h3 : MemLp (fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.2 x) 2
      lam.toMeasure := by
    refine (h2.1.add hL).ae_eq (Eventually.of_forall fun z => ?_)
    simp
  refine ⟨h3, h1.1, h2.1, ((W 0).lift4 x).1, h1.2.trans ?_, h2.2.trans ?_, ?_⟩
  · have h4 : 2 * K * Cp 2 ≤ B := by
      rw [hB]
      linarith
    calc 2 * K * (Cp 2 * Real.exp (-cp 2 * S.D.b))
        = 2 * K * Cp 2 * Real.exp (-cp 2 * S.D.b) := by ring
      _ ≤ B * Real.exp (-cp 2 * S.D.b) := mul_le_mul_of_nonneg_right h4 he
  · have h4 : Cp 2 ≤ B := by
      rw [hB]
      linarith
    calc Cp 2 * S.D.H a w x * Real.exp (-cp 2 * S.D.b)
        = Cp 2 * Real.exp (-cp 2 * S.D.b) * S.D.H a w x := by ring
      _ ≤ B * Real.exp (-cp 2 * S.D.b) * S.D.H a w x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 he) hH
  · have h4 : Cp 4 ≤ B := by
      rw [hB]
      linarith
    unfold euclidLp
    rw [ENNReal.coe_ofNat]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) hH)
      (((W 0).lift4 x).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hH)))

end Setup

end SigmaModel.GradCompactLift

namespace SigmaModel

open Stiff Grad GradCompactLift

/-- `GradCompactLift.Stmt`, Paper 2, l.grad.lift/compact, P2:L3184–3188. -/
theorem GradCompactLift.proof : GradCompactLift.Stmt := by
  intro d hd trunc a CE _ _ Cp cp hCp
  obtain ⟨K, hK⟩ := exists_lipschitz_cut d trunc
  refine ⟨2 * K * Cp 2 + Cp 2 + Cp 4, cp 2, ?_, (hCp 2).2, ?_⟩
  · have h2 := (hCp 2).1
    have h4 := (hCp 4).1
    positivity
  intro g D c₁ B₁ a₁ csp M' p Cc ac Ch ch vh M Ader j htr hin V hV E hE hmargin hq hconv hZ
    hcoup w hw hvalid u _ hresp
  let S : GradCompactLift.Setup g d :=
    { D := D, V := V, E := E, hd := hd
      input := ⟨c₁, B₁, a₁, csp, M', p, Cc, ac, Ch, ch, vh, M, Ader, j, hin⟩
      hV := hV, frame := hE, margin := hmargin, chartq := hq, conv := hconv }
  have hK' : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord S.D.trunc τ z - cutCoord S.D.trunc τ z'‖ ≤ K * ‖z - z'‖ := by
    change ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord D.trunc τ z - cutCoord D.trunc τ z'‖ ≤ K * ‖z - z'‖
    rw [htr]
    exact hK
  exact S.exists_coupling w hw hresp hCp hvalid hZ hcoup hK'

end SigmaModel
