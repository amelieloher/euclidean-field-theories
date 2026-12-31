module

public import SigmaModel.Statements.JoinCont.Escape
public import SigmaModel.Statements.JoinCont.PathAssembly
public import SigmaModel.Proofs.Geom.Mobius.Geometry
public import SigmaModel.Proofs.Geom.Mobius.Kernel
public import SigmaModel.Proofs.Hist.RegularFactor.CompactIntegral

/-!
# `JoinContMobiusEnergy` (C3, P2:L4094–4127)

The energy of the Möbius deformed interior is a parameter integral over the compact disk of
radius `r`. It is differentiated under the integral, the half-space Poisson equation of the
dilation (`HalfSpaceMobiusKernel`) gives harmonicity, and conformality of the action
(`HalfSpaceMobiusGeometry`) gives the energy identity.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace SigmaModel
namespace JoinContMobiusEnergy

/-- The kernel with a normalised spin, so that its domain is a product of open sets. -/
private noncomputable def kernel (q : (E2 × ℝ) × (ℝ × Amb 3)) : ℝ :=
  q.2.1 * halfSpaceMobiusDilation q.1.1 q.1.2 (‖q.2.2‖⁻¹ • q.2.2)

private def spins : Set (ℝ × Amb 3) := {d | d.2 ≠ 0}

private theorem isOpen_spins : IsOpen spins :=
  isOpen_ne_fun continuous_snd continuous_const

private theorem isOpen_halfSpace : IsOpen joinHalfSpace :=
  isOpen_lt continuous_const continuous_snd

private theorem kernel_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) kernel (joinHalfSpace ×ˢ spins) := by
  have hn : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (E2 × ℝ) × (ℝ × Amb 3) => ‖q.2.2‖⁻¹ • q.2.2)
      (joinHalfSpace ×ˢ spins) := by
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (E2 × ℝ) × (ℝ × Amb 3) => q.2.2)
        (joinHalfSpace ×ˢ spins) := by fun_prop
    exact ((hs.norm ℝ fun q hq => hq.2).inv fun q hq => norm_ne_zero_iff.mpr hq.2).smul hs
  have hm := HalfSpaceMobiusSmooth.proof.2.2.2.comp
    (contDiff_fst.contDiffOn.prodMk hn) (fun q hq => by
      have hw : ‖q.2.2‖⁻¹ • q.2.2 ∈ Metric.sphere (0 : Amb 3) 1 :=
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hq.2)
      exact HalfSpaceMobiusSmooth.proof.2.1 q.1.1 q.1.2 ⟨_, hw⟩ hq.1)
  exact (contDiff_fst.comp contDiff_snd).contDiffOn.mul hm

private theorem kernel_unit (y : E2 × ℝ) (c : ℝ) {w : Amb 3} (hw : ‖w‖ = 1) :
    kernel (y, (c, w)) = c * halfSpaceMobiusDilation y.1 y.2 w := by
  simp [kernel, hw]

/-- The dilation equation, multiplied by a constant. -/
private theorem slice_harmonic (c : ℝ) {w : Amb 3} (hw : ‖w‖ = 1) {p : E2 × ℝ}
    (hp : p ∈ joinHalfSpace) :
    joinHyperbolicLaplace (fun y => kernel (y, (c, w))) p = 0 := by
  have h := HalfSpaceMobiusKernel.proof ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hs : ContDiffAt ℝ 2 (fun z : E2 × ℝ => halfSpaceMobiusDilation z.1 z.2 w) p :=
    (h.1.contDiffAt (isOpen_halfSpace.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr le_top)
  have he : (fun y => kernel (y, (c, w))) =
      c • fun z : E2 × ℝ => halfSpaceMobiusDilation z.1 z.2 w := by
    funext y
    exact kernel_unit y c hw
  have h0 := h.2 p hp
  dsimp only at h0
  unfold joinHyperbolicLaplace
  rw [he, iteratedFDeriv_const_smul_apply hs,
    fderiv_const_smul (hs.differentiableAt (by simp))]
  simp only [smul_apply, smul_eq_mul, Fin.sum_univ_two] at h0 ⊢
  linear_combination c * h0

/-- The hyperbolic Laplacian commutes with a compact parameter integral of the kernel. -/
private theorem integral_harmonic {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ × Amb 3} (hg : Continuous g)
    (hn : ∀ z, ‖(g z).2‖ = 1) :
    JoinHalfSpaceHarmonic (fun y => ∫ z, kernel (y, g z) ∂μ) := by
  have hgV : ∀ z, g z ∈ spins := fun z => by
    change (g z).2 ≠ 0
    rw [← norm_ne_zero_iff, hn z]
    exact one_ne_zero
  have h := HistoryRegularIntegral.compact_integral_on μ isOpen_halfSpace isOpen_spins
    kernel_smooth hg hgV
  refine ⟨h.1.of_le (WithTop.coe_le_coe.mpr le_top), fun p hp => ?_⟩
  have hint (j : ℕ) (m : Fin j → E2 × ℝ) :
      Integrable (fun z => iteratedFDeriv ℝ j (fun y => kernel (y, g z)) p m) μ ∧
      iteratedFDeriv ℝ j (fun y => ∫ z, kernel (y, g z) ∂μ) p m =
        ∫ z, iteratedFDeriv ℝ j (fun y => kernel (y, g z)) p m ∂μ := by
    have hc : Continuous (fun z => iteratedFDeriv ℝ j (fun y => kernel (y, g z)) p) :=
      (HistoryRegularIntegral.continuousOn_section_jet (isOpen_halfSpace.prod isOpen_spins)
        kernel_smooth j).comp_continuous (continuous_const.prodMk hg) fun z => ⟨hp, hgV z⟩
    have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    refine ⟨(ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E2 × ℝ) ℝ m).integrable_comp hi,
      ?_⟩
    rw [h.2 j p hp, ContinuousMultilinearMap.integral_apply hi]
  have hf (f : E2 × ℝ → ℝ) (v : E2 × ℝ) : fderiv ℝ f p v = iteratedFDeriv ℝ 1 f p ![v] := by
    simp
  have hz (z : Ω) := slice_harmonic (g z).1 (hn z) hp
  simp only [joinHyperbolicLaplace, Fin.sum_univ_two, Prod.mk.eta, hf] at hz ⊢
  simp only [(hint _ _).2]
  have h2 (a : E2 × ℝ) := (hint 2 ![a, a]).1
  have h1 := (hint 1 ![((0 : E2), (1 : ℝ))]).1
  rw [← integral_add (h2 _) (h2 _), ← integral_add ((h2 _).fun_add (h2 _)) (h2 _),
    ← integral_div, ← integral_sub (((h2 _).fun_add (h2 _)).fun_add (h2 _)) (h1.div_const _)]
  exact integral_eq_zero_of_ae (ae_of_all _ hz)

private theorem energy_harmonic {R r : ℝ} (hrR : r < R) {v : JoinContField}
    (hv : JoinContRegular R v) : JoinHalfSpaceHarmonic (joinMobiusEnergy v r) := by
  have : CompactSpace (joinContDisk r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E2) r)
  have hm : MeasurableSet (joinContDisk r) := Metric.isClosed_closedBall.measurableSet
  let μ : Measure (joinContDisk r) := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μ := ⟨by
    rw [(MeasurableEmbedding.subtype_coe hm).comap_apply, image_univ, Subtype.range_coe]
    exact (isCompact_closedBall (0 : E2) r).measure_lt_top⟩
  have hsub : joinContDisk r ⊆ joinContRegion R :=
    Metric.closedBall_subset_ball (by linarith)
  let g : joinContDisk r → ℝ × Amb 3 := fun z => (insertionEnergyDensity v z, v z)
  have hg : Continuous g :=
    ((joinCont_density_cont hv).comp_continuous continuous_subtype_val fun z => hsub z.2).prodMk
      (hv.1.continuousOn.comp_continuous continuous_subtype_val fun z => hsub z.2)
  have he : joinMobiusEnergy v r = fun p => ∫ z, kernel (p, g z) ∂μ := by
    funext p
    rw [integral_subtype_comap hm
      (fun x => kernel (p, (insertionEnergyDensity v x, v x)))]
    exact setIntegral_congr_fun hm fun x hx =>
      (kernel_unit p _ (hv.2 x (hsub hx))).symm
  rw [he]
  exact integral_harmonic μ hg fun z => hv.2 z (hsub z.2)

private theorem dilation_base (w : Amb 3) : halfSpaceMobiusDilation 0 1 w = 1 := by
  have h : halfSpaceMobiusDenom 0 1 w = 2 := by
    simp only [halfSpaceMobiusDenom, inner_zero_right, norm_zero]
    ring
  rw [halfSpaceMobiusDilation, h]
  norm_num

private theorem mobius_north (y : E2) (η : ℝ) : halfSpaceMobius y η joinNorth = joinNorth := by
  have h : halfSpaceMobiusDenom y η joinNorth = 2 := by
    have hu : (WithLp.toLp 2 ![joinNorth 0, joinNorth 1] : E2) = 0 := by
      ext i
      fin_cases i <;> simp [joinNorth]
    have h2 : joinNorth 2 = 1 := by simp [joinNorth]
    simp only [halfSpaceMobiusDenom, hu, h2, inner_zero_left]
    ring
  ext i
  simp only [halfSpaceMobius, h]
  fin_cases i <;> simp [joinNorth]

/-- Near a point outside the open disk the collar makes the deformation invisible. -/
private theorem interior_outside {r d : ℝ} (hd : 0 < d) {v : JoinContField}
    (hcol : ∀ x, |‖x‖ - r| < d → v x = joinNorth) (p : E2 × ℝ) {x : E2} (hx : r ≤ ‖x‖) :
    joinMobiusInterior v r p =ᶠ[𝓝 x] v := by
  have ho : IsOpen {z : E2 | r - d < ‖z‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [ho.mem_nhds (show r - d < ‖x‖ by linarith)] with z hz
  unfold joinMobiusInterior
  split_ifs with h
  · have hz' : r - d < ‖z‖ := hz
    have hn : v z = joinNorth := hcol z (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [hn, mobius_north]
  · rfl

private theorem interior_inside {r : ℝ} (v : JoinContField) (p : E2 × ℝ) {x : E2} (hx : ‖x‖ < r) :
    joinMobiusInterior v r p =ᶠ[𝓝 x] fun z => halfSpaceMobius p.1 p.2 (v z) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
  exact ite_eq_left hz

private theorem mobius_contDiffAt {p : E2 × ℝ} (hp : 0 < p.2) {w : Amb 3} (hw : ‖w‖ = 1) :
    ContDiffAt ℝ 2 (halfSpaceMobius p.1 p.2) w := by
  have h := HalfSpaceMobiusGeometry.proof p.1 p.2 hp
  have ho : IsOpen {w : Amb 3 | halfSpaceMobiusDenom p.1 p.2 w ≠ 0} :=
    HalfSpaceMobiusSmooth.proof.1.preimage
      (by fun_prop : Continuous (fun w : Amb 3 => (p, w)))
  have hd := (h.2 ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩).1
  exact (h.1.contDiffAt (ho.mem_nhds hd.ne')).of_le (WithTop.coe_le_coe.mpr le_top)

private theorem interior_regular {R r d : ℝ} (hd : 0 < d) {v : JoinContField}
    (hv : JoinContRegular R v) (hcol : ∀ x, |‖x‖ - r| < d → v x = joinNorth)
    {p : E2 × ℝ} (hp : 0 < p.2) : JoinContRegular R (joinMobiusInterior v r p) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hvx : ContDiffAt ℝ 2 v x := hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    apply ContDiffAt.contDiffWithinAt
    rcases lt_or_ge ‖x‖ r with h | h
    · exact ((mobius_contDiffAt hp (hv.2 x hx)).comp x hvx).congr_of_eventuallyEq
        (interior_inside v p h)
    · exact hvx.congr_of_eventuallyEq (interior_outside hd hcol p h)
  · unfold joinMobiusInterior
    split_ifs
    · exact ((HalfSpaceMobiusGeometry.proof p.1 p.2 hp).2
        ⟨v x, mem_sphere_zero_iff_norm.mpr (hv.2 x hx)⟩).2.1
    · exact hv.2 x hx

/-- Conformality: inside the disk the energy density is multiplied by the dilation. -/
private theorem interior_density {R r : ℝ} {v : JoinContField} (hv : JoinContRegular R v)
    {p : E2 × ℝ} (hp : 0 < p.2) {x : E2} (hx : ‖x‖ < r) (hxR : x ∈ joinContRegion R) :
    insertionEnergyDensity (joinMobiusInterior v r p) x =
      insertionEnergyDensity v x * halfSpaceMobiusDilation p.1 p.2 (v x) := by
  have hvx : DifferentiableAt ℝ v x :=
    (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
  have htan (u : E2) : inner ℝ (v x) (fderiv ℝ v x u) = 0 := by
    have h1 : (fun z => ‖v z‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with z hz
      rw [hv.2 z hz, one_pow]
    have h2 := hvx.hasFDerivAt.norm_sq.unique
      ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq h1)
    have h3 := DFunLike.congr_fun h2 u
    simpa using h3
  have hcomp : fderiv ℝ (fun z => halfSpaceMobius p.1 p.2 (v z)) x =
      (fderiv ℝ (halfSpaceMobius p.1 p.2) (v x)).comp (fderiv ℝ v x) :=
    fderiv_comp x ((mobius_contDiffAt hp (hv.2 x hxR)).differentiableAt (by simp)) hvx
  have hgeo := ((HalfSpaceMobiusGeometry.proof p.1 p.2 hp).2
    ⟨v x, mem_sphere_zero_iff_norm.mpr (hv.2 x hxR)⟩).2.2.2
  unfold insertionEnergyDensity
  rw [(interior_inside v p hx).fderiv_eq, hcomp]
  simp only [ContinuousLinearMap.comp_apply, hgeo _ (htan _), Fin.sum_univ_two]
  ring

private theorem interior_energy {R r d : ℝ} (hr : 0 < r) (hrR : r < R) (hd : 0 < d)
    {v : JoinContField} (hv : JoinContRegular R v)
    (hcol : ∀ x, |‖x‖ - r| < d → v x = joinNorth) {p : E2 × ℝ} (hp : 0 < p.2) :
    joinContEnergy (joinMobiusInterior v r p) (joinContDisk R) =
      joinContEnergy v (joinContDisk R) - joinContEnergy v (joinContDisk r) +
        joinMobiusEnergy v r p := by
  have heq : EqOn (joinMobiusInterior v r p) v (Metric.ball 0 r)ᶜ := fun x hx =>
    ite_eq_right (by simpa using hx)
  have hsplit := joinCont_energy_split hv (interior_regular hd hv hcol hp) measurableSet_ball
    (joinCont_ball_frontier r) heq (T := joinContDisk R) Metric.isClosed_closedBall.measurableSet
    (Metric.closedBall_subset_closedBall (by linarith))
  have hinter : joinContDisk R ∩ Metric.ball 0 r = Metric.ball (0 : E2) r :=
    inter_eq_right.mpr
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))
  have hae : joinContDisk r =ᵐ[volume] Metric.ball (0 : E2) r := by
    rw [joinContDisk, ← closure_ball (0 : E2) hr.ne']
    exact closure_ae_eq_of_null_frontier (joinCont_ball_frontier r)
  have hin : joinContEnergy (joinMobiusInterior v r p) (Metric.ball 0 r) =
      joinMobiusEnergy v r p := by
    rw [joinMobiusEnergy, setIntegral_congr_set hae]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx' : ‖x‖ < r := by simpa using hx
    exact interior_density hv hp hx' (Metric.ball_subset_ball (by linarith) hx)
  have hout : joinContEnergy v (joinContDisk r) = joinContEnergy v (Metric.ball 0 r) :=
    setIntegral_congr_set hae
  rw [hinter, hin, ← hout] at hsplit
  linarith

end JoinContMobiusEnergy

open JoinContMobiusEnergy in
theorem JoinContMobiusEnergy.proof : JoinContMobiusEnergy.Stmt := by
  intro R r hr hrR v hv ⟨d, hd, hcol⟩
  refine ⟨energy_harmonic hrR hv, ?_, fun p hp => ⟨interior_regular hd hv hcol hp, ?_,
    interior_energy hr hrR hd hv hcol hp⟩⟩
  · simp only [joinMobiusEnergy, joinContEnergy, dilation_base, mul_one]
  · refine integral_nonneg fun x => mul_nonneg (joinCont_density_nonneg v x) ?_
    unfold halfSpaceMobiusDilation
    positivity

end SigmaModel
