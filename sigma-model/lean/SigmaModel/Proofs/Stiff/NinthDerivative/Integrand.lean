module

public import SigmaModel.Proofs.Stiff.NinthDerivative.Transfer
public import SigmaModel.Proofs.Hist.RegularFactor.RegularIntegral
public import SigmaModel.Proofs.Stiff.RegularOutput.LocalIntegral
import SigmaModel.Proofs.Hist.Trial.Ambient
import SigmaModel.Proofs.Hist.Insertion.Affine

/-!
# The regular factor as a smooth integral of the coarse field (P2:L2481, L2697)

The integrand of the regular factor, extended by zero beyond the fine chart, is smooth jointly
in the ambient coarse and fine variables. So the derivatives of the regular factor in the coarse
field are integrals of the derivatives of the integrand.
-/

public section

open MeasureTheory Filter Set
open SigmaModel.Compact SigmaModel.CompactMinimumTools SigmaModel.Stiff SigmaModel.Hist
open SigmaModel.HistoryRegularIntegral
open scoped Topology

namespace SigmaModel.RegularNinthDerivative

noncomputable section

variable {g : Grid} {d : ℕ}

/-- What the regular integrand needs for differentiation in the coarse field. -/
structure Regular (D : ConditionalData g d) : Prop where
  valid : D.tests.Valid
  smoothU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  smoothS : ContDiffOn ℝ (⊤ : ℕ∞)
    (normalizedExtension (fun V x => (D.centres V x : Amb (d+1))))
    (ambientChart (chart (2 * D.tests.τ)))
  residual : ∀ V ∈ chart (2 * D.tests.τ), ∀ q,
    (∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) →
      q ∈ chart (D.tests.τ / 2) ∧ ∀ Y, 1 / 2 < ‖g.mean D.φ q Y‖
  smoothZ : Hist.SmoothOn D.Z (chart D.tests.τ ×ˢ chart (2 * D.tests.τ))
  positive : ∀ p ∈ chart D.tests.τ ×ˢ chart (2 * D.tests.τ), 0 < D.Z p

namespace Regular

variable {D : ConditionalData g d} (h : Regular D)
include h

theorem tau_pos : 0 < D.tests.τ := h.valid.2.2.2.2.1

omit h in
private theorem smooth_one : Hist.SmoothOn (fun _ : State g.X g.Y (d+1) => (1 : ℝ))
    {r | r.1 ∈ chart D.tests.τ} := by
  refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
  exact normalizedExtension_apply _ _ hv.choose

/-- The residual and energy part of the integrand. -/
def data : RegularData g (d+1) :=
  ⟨D.φ, D.tests, D.b, D.incoming.U, D.centres, fun _ => 1, 2 * D.tests.τ, D.tests.τ / 2,
    h.valid, half_lt_self h.tau_pos, h.smoothU, h.smoothS, smooth_one, h.residual⟩

/-- The integrand in the ambient coarse and fine variables. -/
def kernel (p : (g.Y → Amb (d+1)) × (g.X → Amb (d+1))) : ℝ :=
  h.data.kernel p * normalizedExtension (D.Z ∘ splitState) (RegularData.packed p)

theorem kernel_smooth : ContDiffOn ℝ (⊤ : ℕ∞) h.kernel
    (ambientChart (chart (2 * D.tests.τ)) ×ˢ
      ambientChart (univ : Set (Config g.X (d+1)))) := by
  intro p hp
  have hV : p.1 ∈ ambientChart (chart (2 * D.tests.τ)) := hp.1
  have hq : p.2 ∈ ambientChart (univ : Set (Config g.X (d+1))) := hp.2
  apply ContDiffAt.contDiffWithinAt
  by_cases hf : p.2 ∈ ambientChart (chart D.tests.τ)
  · have hOpen := (isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1)
      (2 * D.tests.τ))).prod (isOpen_ambientChart (X := g.X) (n := d+1) isOpen_univ)
    have hBase : ContDiffAt ℝ (⊤ : ℕ∞) h.data.kernel p :=
      h.data.kernel_smooth.contDiffAt (hOpen.mem_nhds hp)
    have hPacked : RegularData.packed p ∈
        HistoryTrial.amb (chart D.tests.τ ×ˢ (chart (2 * D.tests.τ) : Set (Config g.Y (d+1)))) := by
      obtain ⟨hV0, hVc⟩ := hV
      obtain ⟨hf0, hfc⟩ := hf
      exact ⟨Sum.rec hf0 hV0, ⟨hfc, hVc⟩⟩
    have hDomain := HistoryTrial.isOpen_amb
      ((isOpen_chart (R := g.fine) (n := d+1) D.tests.τ).prod
        (isOpen_chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)))
    have hPart := (h.smoothZ.contDiffAt (hDomain.mem_nhds hPacked)).comp p
      RegularData.packed_smooth.contDiffAt
    exact hBase.mul hPart
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h.data.kernel_eventually_zero hV hq.choose hf] with p' hp'
    have he : h.data.withPartition h.data.Z h.data.smoothZ = h.data := rfl
    have hz := hp' h.data.Z h.data.smoothZ
    rw [he] at hz
    exact mul_eq_zero_of_left hz _

/-- On spins the kernel is the regular integrand, cut to the fine chart. -/
theorem kernel_spin (v : g.Y → Amb (d+1)) (hv : ∀ Y, v Y ≠ 0) (q : Config g.X (d+1)) :
    h.kernel (v, fun x => (q x : Amb (d+1))) =
      (chart D.tests.τ).indicator
        (fun p => g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z p
          (fun Y => unitSpin (v Y) (hv Y))) q := by
  unfold kernel
  rw [RegularData.kernel_spin _ v hv q]
  have hpack : RegularData.packed (v, fun x => (q x : Amb (d+1))) =
      fun i => Sum.elim (fun x => (q x : Amb (d+1))) v i := rfl
  have hnz : ∀ i, RegularData.packed (v, fun x => (q x : Amb (d+1))) i ≠ 0 := by
    rw [hpack]
    exact Sum.rec (fun x => spin_ne_zero (q x)) hv
  rw [normalizedExtension_apply _ _ hnz]
  have hq' : (fun x => unitSpin (q x : Amb (d+1)) (hnz (.inl x))) = q := by
    funext x
    exact Subtype.ext (hat_coe (q x))
  have he : splitState (fun i => unitSpin _ (hnz i)) = (q, fun Y => unitSpin (v Y) (hv Y)) :=
    Prod.ext hq' rfl
  simp only [Function.comp_apply, he]
  change (chart D.tests.τ).indicator _ q * _ = _
  by_cases hq : q ∈ chart D.tests.τ
  · simp only [indicator_of_mem hq, data, Grid.regularIntegrand]
    ring
  · simp only [indicator_of_notMem hq, zero_mul]

/-- The kernel at a coarse spin field. -/
theorem kernel_coe (V : Config g.Y (d+1)) (q : Config g.X (d+1)) :
    h.kernel (fun Y => (V Y : Amb (d+1)), fun x => (q x : Amb (d+1))) = cutIntegrand D V q := by
  have hv : ∀ Y, ((V Y : Amb (d+1))) ≠ 0 := fun Y => spin_ne_zero (V Y)
  rw [h.kernel_spin _ hv q]
  have he : (fun Y => unitSpin ((V Y : Amb (d+1))) (hv Y)) = V := by
    funext Y
    exact Subtype.ext (hat_coe (V Y))
  rw [he]
  rfl

theorem continuous_cutIntegrand {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ)) :
    Continuous (cutIntegrand D V) := by
  have hc : Continuous (fun q : Config g.X (d+1) =>
      ((fun Y => (V Y : Amb (d+1))), fun x => (q x : Amb (d+1)))) :=
    continuous_const.prodMk
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
  have h1 := continuousOn_univ.mp (h.kernel_smooth.continuousOn.comp hc.continuousOn
    (fun q _ => ⟨chart_ambient_coe _ hV, chart_ambient_coe _ (mem_univ q)⟩))
  refine h1.congr fun q => ?_
  rw [Function.comp_apply, h.kernel_coe]

/-- The regular factor in the ambient coarse variables. -/
def factor (w : g.Y → Amb (d+1)) : ℝ :=
  ∫ q, h.kernel (w, fun x => (q x : Amb (d+1))) ∂productUnif g.X (d+1)

theorem factor_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) h.factor (ambientChart (chart (2 * D.tests.τ))) ∧
      ∀ (k : ℕ) w, w ∈ ambientChart (chart (2 * D.tests.τ)) →
        iteratedFDeriv ℝ k h.factor w = ∫ q, iteratedFDeriv ℝ k
          (fun u => h.kernel (u, fun x => (q x : Amb (d+1)))) w ∂productUnif g.X (d+1) := by
  have : IsProbabilityMeasure (sphUnif (d+1)) := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  have : IsProbabilityMeasure (productUnif g.X (d+1)) := by
    unfold productUnif
    infer_instance
  exact compact_integral_on (productUnif g.X (d+1))
    (isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)))
    (isOpen_ambientChart (X := g.X) (n := d+1) isOpen_univ) h.kernel_smooth
    (g := fun q : Config g.X (d+1) => fun x => (q x : Amb (d+1)))
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
    (fun q => chart_ambient_coe _ (mem_univ q))

/-- Each derivative of the kernel in the coarse field is integrable in the spins. -/
theorem integrable_deriv (k : ℕ) {w : g.Y → Amb (d+1)}
    (hw : w ∈ ambientChart (chart (2 * D.tests.τ))) :
    Integrable (fun q : Config g.X (d+1) => iteratedFDeriv ℝ k
      (fun u => h.kernel (u, fun x => (q x : Amb (d+1)))) w) (productUnif g.X (d+1)) := by
  have : IsProbabilityMeasure (sphUnif (d+1)) := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  have : IsProbabilityMeasure (productUnif g.X (d+1)) := by
    unfold productUnif
    infer_instance
  have hO := (isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1)
    (2 * D.tests.τ))).prod (isOpen_ambientChart (X := g.X) (n := d+1) isOpen_univ)
  -- the partial derivative is the joint one restricted to the coarse directions
  set L : (g.Y → Amb (d+1)) →L[ℝ] (g.Y → Amb (d+1)) × (g.X → Amb (d+1)) :=
    ContinuousLinearMap.inl ℝ _ _ with hL
  have heq (q : Config g.X (d+1)) : iteratedFDeriv ℝ k
      (fun u => h.kernel (u, fun x => (q x : Amb (d+1)))) w =
      (iteratedFDeriv ℝ k h.kernel (w, fun x => (q x : Amb (d+1)))).compContinuousLinearMap
        fun _ => L := by
    set a : (g.Y → Amb (d+1)) × (g.X → Amb (d+1)) := (0, fun x => (q x : Amb (d+1))) with ha
    have h1 : (fun u => h.kernel (u, fun x => (q x : Amb (d+1)))) =
        fun u => h.kernel (a + L u) := by
      funext u
      simp [ha, hL]
    have h2 : a + L w = (w, fun x => (q x : Amb (d+1))) := by simp [ha, hL]
    refine ContinuousMultilinearMap.ext fun e => ?_
    rw [h1, HistoryAffine.iteratedFDeriv_comp_affine hO
      (h.kernel_smooth.of_le (by exact_mod_cast le_top)) a L w
      (by rw [h2]; exact ⟨hw, chart_ambient_coe _ (mem_univ q)⟩), h2]
    rfl
  have hc : Continuous fun q : Config g.X (d+1) =>
      iteratedFDeriv ℝ k h.kernel (w, fun x => (q x : Amb (d+1))) := by
    have h1 : ContinuousOn (iteratedFDeriv ℝ k h.kernel)
        (ambientChart (chart (2 * D.tests.τ)) ×ˢ
          ambientChart (univ : Set (Config g.X (d+1)))) := by
      refine (h.kernel_smooth.continuousOn_iteratedFDerivWithin (m := k)
        (by exact_mod_cast le_top) hO.uniqueDiffOn).congr fun p hp => ?_
      exact (iteratedFDerivWithin_of_isOpen k hO hp).symm
    exact continuousOn_univ.mp (h1.comp (continuous_const.prodMk
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))).continuousOn
      fun q _ => ⟨hw, chart_ambient_coe _ (mem_univ q)⟩)
  have hcomp : Continuous fun q : Config g.X (d+1) => iteratedFDeriv ℝ k
      (fun u => h.kernel (u, fun x => (q x : Amb (d+1)))) w := by
    simp_rw [heq]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ : Fin k => L).continuous.comp hc
  exact hcomp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The regular factor of a coarse spin field, with its positivity. -/
theorem factor_eq {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ)) :
    h.factor (fun Y => (V Y : Amb (d+1))) =
        ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1) ∧
      0 < ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1) := by
  refine ⟨integral_congr_ae (Eventually.of_forall fun q => h.kernel_coe V q), ?_⟩
  obtain ⟨-, hp⟩ := RegularOutput.local_regular_integral h.data rfl (Nat.succ_pos d)
    (Z := D.Z) h.smoothZ h.positive
  have h1 := (hp V hV).2
  unfold cutIntegrand
  rw [integral_indicator (isOpen_chart D.tests.τ).measurableSet]
  exact h1

/-- Near a coarse spin field the regular factor is the ambient integral. -/
theorem factor_eventually {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ)) :
    normalizedExtension (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z)
      =ᶠ[𝓝 fun Y => (V Y : Amb (d+1))] h.factor := by
  filter_upwards [(isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1)
    (2 * D.tests.τ))).mem_nhds (chart_ambient_coe _ hV)] with w hw
  obtain ⟨hw0, -⟩ := hw
  rw [normalizedExtension_apply _ _ hw0]
  unfold factor Grid.regularFactor
  rw [← integral_indicator (isOpen_chart D.tests.τ).measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun q => (h.kernel_spin w hw0 q).symm)

end Regular

end

end SigmaModel.RegularNinthDerivative
