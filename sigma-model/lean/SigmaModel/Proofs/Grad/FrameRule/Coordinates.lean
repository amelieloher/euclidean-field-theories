module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Stiff.FrameTransport.Transport
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# GradNormalizedWallLimit: the coordinate family in the ambient coarse field (P2:L3079, L3188)

The prediction, the transported frames, the fine spins and the centres as functions of an ambient
coarse field `u`, which is read through its normalization; the open sets on which they are smooth.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

variable {g : Grid} {d : ℕ} (D : ConditionalData g d) (V : Config g.Y (d+1))
  (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1))

/-- The prediction of the normalized coarse field. -/
@[expose] def predA (u : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) :=
  ∑ Y, g.P D.φ D.incoming.K x Y • hat (u Y)

@[expose] def baseA (u : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) := hat (predA D u x)

/-- The frames at `V` carried to the base point of `u` by the shortest rotation. -/
@[expose] def frameA (u : g.Y → Amb (d+1)) (x : g.X) : Amb d →L[ℝ] Amb (d+1) :=
  (e x).toContinuousLinearMap -
    ((1 + inner ℝ (D.pred V x) (baseA D u x))⁻¹ •
      (innerSL ℝ (baseA D u x)).comp (e x).toContinuousLinearMap).smulRight
        (D.pred V x + baseA D u x)

@[expose] def centA (u : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) :=
  normalizedExtension (fun V' => (D.centres V' x : Amb (d+1))) u

/-- The coordinates of the centre in the transported frame. -/
@[expose] def coordA (u : g.Y → Amb (d+1)) (x : g.X) : Amb d :=
  (frameA D V e u x).adjoint (centA D u x)

@[expose] def qA (u : g.Y → Amb (d+1)) (ζ : g.X → Amb d) (x : g.X) : Amb (d+1) :=
  spinAt (baseA D u x) (frameA D V e u x) (ζ x)

@[expose] def meanA (q : g.X → Amb (d+1)) (Y : g.Y) : Amb (d+1) := ∑ x, g.Q D.φ Y x • q x

/-- The coarse constraint energy. -/
@[expose] def wzA (u : g.Y → Amb (d+1)) (q : g.X → Amb (d+1)) : ℝ :=
  ∑ Y, ‖hat (u Y) - hat (meanA D q Y)‖^2 / 2

@[expose] def nZ (u : g.Y → Amb (d+1)) (q : g.X → Amb (d+1)) : ℝ :=
  normalizedExtension (D.Z ∘ splitState) (Sum.elim q u)

@[expose] def quadA (u : g.Y → Amb (d+1)) (z : g.X → Amb d) : ℝ :=
  D.quad (fun x => frameA D V e u x) z

/-- All factors of the weight which depend on the cut coordinates only, with a test. -/
@[expose] def baseB (F : Config g.X (d+1) → ℝ) (u : g.Y → Amb (d+1)) (ζ : g.X → Amb d) : ℝ :=
  normalizedExtension F (qA D V e u ζ) *
    Real.exp (-D.b * (normalizedExtension D.incoming.U (qA D V e u ζ) +
        wzA D u (qA D V e u ζ)) + D.b * quadA D V e u ζ -
      (∑ x, Real.log (1 - ‖ζ x‖^2)) / 2) *
    nZ D u (qA D V e u ζ)

@[expose] def cutA (z : EuclidCoords g.X d) (x : g.X) : Amb d :=
  cutCoord D.trunc D.tests.τ (euclidSite z x)

/-- The range of the cut coordinates. -/
@[expose] def cutRange : Set (g.X → Amb d) :=
  univ.pi fun _ => cutCoord D.trunc D.tests.τ '' Metric.closedBall 0 (D.tests.τ/16)

/-- The coarse fields near which all of the objects above are smooth. -/
structure Good (u : g.Y → Amb (d+1)) : Prop where
  chart : u ∈ ambientChart (chart D.tests.τ)
  pred : ∀ x, predA D u x ≠ 0
  antipode : ∀ x, 1 + inner ℝ (D.pred V x) (baseA D u x) ≠ 0
  close : ∀ x, ‖centA D u x - baseA D u x‖ + 2*D.tests.σ < D.tests.τ/32

/-- The pairs of a coarse field and cut coordinates on which the weight is smooth. -/
structure GoodPair (u : g.Y → Amb (d+1)) (ζ : g.X → Amb d) : Prop where
  good : Good D V u
  small : ∀ x, ‖ζ x‖ < 1
  chart : qA D V e u ζ ∈ ambientChart (chart D.tests.τ)
  mean : ∀ Y, (∃ x, g.Q D.φ Y x ≠ 0) → meanA D (qA D V e u ζ) Y ≠ 0

/-! ## Smoothness -/

theorem contDiffAt_hat_ne {n : ℕ} {v : Amb n} (hv : v ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (hat : Amb n → Amb n) v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem norm_hat_ne {n : ℕ} {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem transport_frameA (u : g.Y → Amb (d+1)) (x : g.X) (a : Amb d) :
    frameA D V e u x a = transport (D.pred V x) (baseA D u x) (e x a) := by
  simp only [frameA, transport, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
    smul_eq_mul, div_eq_inv_mul]

variable {D V e}

theorem contDiffAt_predA {u : g.Y → Amb (d+1)} (hu : ∀ Y, u Y ≠ 0) (x : g.X) :
    ContDiffAt ℝ 1 (fun v => predA D v x) u := by
  refine ContDiffAt.sum fun Y _ => ContDiffAt.const_smul _ ?_
  have h1 : ContDiffAt ℝ 1 (fun v : g.Y → Amb (d+1) => v Y) u :=
    contDiffAt_pi.1 contDiffAt_id Y
  exact ContDiffAt.comp (g := hat) (f := fun v : g.Y → Amb (d+1) => v Y) u
    (contDiffAt_hat_ne (hu Y)) h1

theorem contDiffAt_baseA {u : g.Y → Amb (d+1)} (hu : ∀ Y, u Y ≠ 0) {x : g.X}
    (hp : predA D u x ≠ 0) : ContDiffAt ℝ 1 (fun v => baseA D v x) u :=
  (contDiffAt_hat_ne hp).comp u (contDiffAt_predA hu x)

theorem contDiffAt_frameA {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) :
    ContDiffAt ℝ 1 (fun v => frameA D V e v x) u := by
  have hne : ∀ Y, u Y ≠ 0 := fun Y => hu.chart.1 Y
  have hb := contDiffAt_baseA hne (hu.pred x)
  have h1 : ContDiffAt ℝ 1 (fun v => (1 + inner ℝ (D.pred V x) (baseA D v x))⁻¹) u :=
    (contDiffAt_const.add (contDiffAt_const.inner ℝ hb)).inv (hu.antipode x)
  have h2 : ContDiffAt ℝ 1 (fun v => (innerSL ℝ (baseA D v x)).comp
      (e x).toContinuousLinearMap) u :=
    ((innerSL ℝ).contDiff.contDiffAt.comp u hb).clm_comp contDiffAt_const
  exact contDiffAt_const.sub ((h1.smul h2).smulRight (contDiffAt_const.add hb))

theorem contDiffAt_centA {s : ℕ} (hS : g.LocalCentres D.tests.τ s D.centres) (hτ : 0 < D.tests.τ)
    {u : g.Y → Amb (d+1)} (hu : u ∈ ambientChart (chart D.tests.τ)) (x : g.X) :
    ContDiffAt ℝ 1 (fun v => centA D v x) u := by
  have h4 : u ∈ ambientChart (chart (4*D.tests.τ)) := by
    obtain ⟨hne, h⟩ := hu
    exact ⟨hne, fun b => (h b).trans_le (by linarith)⟩
  exact ((hS.2.2 x).contDiffAt ((CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart _)).mem_nhds h4)).of_le (by exact_mod_cast le_top)

/-! ## The frames and spins at a good field -/

variable (hfr : ∀ x, ‖D.pred V x‖ = 1) (htan : ∀ x a, inner ℝ (D.pred V x) (e x a) = 0)
include hfr htan

omit hfr htan in
theorem norm_baseA {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) : ‖baseA D u x‖ = 1 :=
  norm_hat_ne (hu.pred x)

theorem frameA_inner {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) (a b : Amb d) :
    inner ℝ (frameA D V e u x a) (frameA D V e u x b) = inner ℝ a b := by
  rw [transport_frameA, transport_frameA, ConditionalFrameTransport.inner_transport_transport
    (hfr x) (norm_baseA hu x) (hu.antipode x) (htan x a) (htan x b), (e x).inner_map_map]

omit hfr htan in
theorem frameA_tangent {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) (a : Amb d) :
    inner ℝ (baseA D u x) (frameA D V e u x a) = 0 := by
  rw [transport_frameA]
  exact ConditionalFrameTransport.inner_transport_base (norm_baseA hu x) (hu.antipode x) _

theorem norm_frameA {u : g.Y → Amb (d+1)} (hu : Good D V u) (x : g.X) (a : Amb d) :
    ‖frameA D V e u x a‖ = ‖a‖ := by
  rw [norm_eq_sqrt_real_inner, frameA_inner hfr htan hu, ← norm_eq_sqrt_real_inner]

theorem norm_qA {u : g.Y → Amb (d+1)} (hu : Good D V u) {ζ : g.X → Amb d} {x : g.X}
    (hz : ‖ζ x‖ ≤ 1) : ‖qA D V e u ζ x‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖ζ x‖^2 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg (ζ x)) hz
    linarith
  have h : ‖qA D V e u ζ x‖^2 = 1 := by
    rw [qA, spinAt, norm_add_sq_real, real_inner_smul_left, frameA_tangent hu, mul_zero,
      mul_zero, add_zero, norm_smul, norm_baseA hu, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt h1, norm_frameA hfr htan hu]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

omit hfr htan

/-! ## The cut coordinates -/

theorem norm_cut_le (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) (w : Amb d) :
    ‖cutCoord χ τ w‖ ≤ τ/16 := by
  rw [cutCoord, norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
  by_cases h : τ/16 ≤ ‖w‖
  · rw [χ.zero _ ((le_div_iff₀ hτ).mpr (by linarith)), zero_mul]
    positivity
  · exact (mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2).trans (le_of_not_ge h)

theorem continuous_cut (χ : PassProfile (1/32) (1/16)) (τ : ℝ) :
    Continuous (cutCoord (d := d) χ τ) :=
  (χ.smooth.continuous.comp (continuous_norm.div_const τ)).smul continuous_id

theorem cutA_mem (hτ : 0 < D.tests.τ) (z : EuclidCoords g.X d) : cutA D z ∈ cutRange D := by
  intro x _
  by_cases h : ‖euclidSite z x‖ ≤ D.tests.τ/16
  · exact ⟨_, mem_closedBall_zero_iff.2 h, rfl⟩
  · refine ⟨0, Metric.mem_closedBall_self (by positivity), ?_⟩
    have h1 : 1/16 ≤ ‖euclidSite z x‖ / D.tests.τ := by
      rw [le_div_iff₀ hτ]
      linarith
    simp only [cutA, cutCoord, smul_zero, D.trunc.zero _ h1, zero_smul]

theorem isCompact_cutRange : IsCompact (cutRange D : Set (g.X → Amb d)) :=
  isCompact_univ_pi fun _ => (isCompact_closedBall _ _).image (continuous_cut _ _)

theorem norm_cutRange (hτ : 0 < D.tests.τ) {ζ : g.X → Amb d} (h : ζ ∈ cutRange D) (x : g.X) :
    ‖ζ x‖ ≤ D.tests.τ/16 := by
  obtain ⟨w, _, hw⟩ := h x (mem_univ _)
  rw [← hw]
  exact norm_cut_le _ hτ w

end

end SigmaModel.GradNormalizedWallLimit
