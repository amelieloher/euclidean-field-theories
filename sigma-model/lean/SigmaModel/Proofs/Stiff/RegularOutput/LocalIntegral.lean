module

public import SigmaModel.Proofs.Hist.RegularFactor.RegularIntegral
import SigmaModel.Proofs.Hist.Trial.Ambient
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# A chart-local partition factor in the regular integral
The wall leaves room to extend the integrand smoothly by zero, P2:L2481 and P2:L2697.
-/

public section

open MeasureTheory Set
open SigmaModel.Compact SigmaModel.CompactMinimumTools SigmaModel.Hist
open SigmaModel.HistoryRegularIntegral
open scoped Topology

namespace SigmaModel.RegularOutput

noncomputable section

variable {g : Grid} {n : ℕ}

private def localKernel (A : RegularData g n) (Z : State g.X g.Y n → ℝ)
    (p : Coarse g n × Fine g n) : ℝ :=
  A.kernel p * normalizedExtension (Z ∘ splitState) (RegularData.packed p)

private theorem localKernel_smooth (A : RegularData g n) {Z : State g.X g.Y n → ℝ}
    (hZ : Hist.SmoothOn Z (chart A.t.τ ×ˢ chart A.ρ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localKernel A Z)
      (ambientChart (chart A.ρ) ×ˢ ambientChart (univ : Set (Config g.X n))) := by
  intro p hp
  have hV : p.1 ∈ ambientChart (chart A.ρ) := hp.1
  have hq : p.2 ∈ ambientChart (univ : Set (Config g.X n)) := hp.2
  apply ContDiffAt.contDiffWithinAt
  by_cases hf : p.2 ∈ ambientChart (chart A.t.τ)
  · have hOpen := (isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := n) A.ρ)).prod
      (isOpen_ambientChart (X := g.X) (n := n) isOpen_univ)
    have hBase := A.kernel_smooth.contDiffAt (hOpen.mem_nhds hp)
    have hPacked : RegularData.packed p ∈
        HistoryTrial.amb (chart A.t.τ ×ˢ (chart A.ρ : Set (Config g.Y n))) := by
      obtain ⟨hV0, hVc⟩ := hV
      obtain ⟨hf0, hfc⟩ := hf
      exact ⟨Sum.rec hf0 hV0, ⟨hfc, hVc⟩⟩
    have hDomain := HistoryTrial.isOpen_amb
      ((isOpen_chart (R := g.fine) (n := n) A.t.τ).prod
        (isOpen_chart (R := g.coarse) (n := n) A.ρ))
    have hPart := (hZ.contDiffAt (hDomain.mem_nhds hPacked)).comp p
      RegularData.packed_smooth.contDiffAt
    exact hBase.mul hPart
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [A.kernel_eventually_zero hV hq.choose hf] with p' hp'
    have he : A.withPartition A.Z A.smoothZ = A := by cases A; rfl
    have hz := hp' A.Z A.smoothZ
    rw [he] at hz
    exact mul_eq_zero_of_left hz _

private theorem localKernel_spin (A : RegularData g n) (hOne : A.Z = fun _ => 1)
    (Z : State g.X g.Y n → ℝ) (v : Coarse g n) (hv : ∀ Y, v Y ≠ 0) (q : Config g.X n) :
    localKernel A Z (v, fun x => (q x : Amb n)) =
      (chart A.t.τ).indicator
        (fun p => g.regularIntegrand A.φ A.t A.b A.U A.S Z p
          (fun Y => unitSpin (v Y) (hv Y))) q := by
  unfold localKernel
  rw [RegularData.kernel_spin _ v hv q]
  have hpack : RegularData.packed (v, fun x => (q x : Amb n)) =
      fun i => Sum.elim (fun x => (q x : Amb n)) v i := rfl
  have hnz : ∀ i, RegularData.packed (v, fun x => (q x : Amb n)) i ≠ 0 := by
    rw [hpack]
    exact Sum.rec (fun x => spin_ne_zero (q x)) hv
  rw [normalizedExtension_apply _ _ hnz]
  have hq' : (fun x => unitSpin (q x : Amb n) (hnz (.inl x))) = q := by
    funext x
    exact Subtype.ext (hat_coe (q x))
  have he : splitState (fun i => unitSpin _ (hnz i)) = (q, fun Y => unitSpin (v Y) (hv Y)) :=
    Prod.ext hq' rfl
  simp only [Function.comp_apply, he]
  by_cases hq : q ∈ chart A.t.τ
  · simp only [indicator_of_mem hq, hOne, Grid.regularIntegrand]
    ring
  · simp only [indicator_of_notMem hq, zero_mul]

private theorem positive_indicator (A : RegularData g n) (hn : 0 < n)
    {Z : State g.X g.Y n → ℝ} {V : Config g.Y n} (hV : V ∈ chart A.ρ)
    (hZpos : ∀ q ∈ chart A.t.τ, 0 < Z (q, V))
    (hc : Continuous ((chart A.t.τ).indicator
      (fun q => g.regularIntegrand A.φ A.t A.b A.U A.S Z q V))) :
    IntegrableOn (fun q => g.regularIntegrand A.φ A.t A.b A.U A.S Z q V)
        (chart A.t.τ) (productUnif g.X n) ∧
      0 < g.regularFactor A.φ A.t A.b A.U A.S Z V := by
  let w := (chart A.t.τ).indicator (fun q => g.regularIntegrand A.φ A.t A.b A.U A.S Z q V)
  have := isProbabilityMeasure_sphUnif hn
  have hμ : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  have hw : Integrable w (productUnif g.X n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hchart := (isOpen_chart (R := g.fine) (n := n) A.t.τ).measurableSet
  refine ⟨(integrable_indicator_iff hchart).mp hw, ?_⟩
  unfold Grid.regularFactor
  rw [← integral_indicator hchart]
  change 0 < ∫ q, w q ∂productUnif g.X n
  have hnonneg (q : Config g.X n) : 0 ≤ w q := by
    by_cases hq : q ∈ chart A.t.τ
    · simp only [w, indicator_of_mem hq, Grid.regularIntegrand]
      refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hZpos q hq).le)
        (Finset.prod_nonneg fun _ _ => ?_)
      unfold Tests.ξ
      split <;> positivity
    · simp [w, hq]
  have hσ : 0 < A.t.σ := A.valid.2.2.2.2.2.2.2.2.2.2.1
  have hcenter : A.S V ∈ chart A.t.τ := fun e =>
    ((A.residual V hV (A.S V) (fun x => by simp [residualChord, hσ.le])).1 e).trans A.margin
  have hwpos : 0 < w (A.S V) := by
    simp only [w, indicator_of_mem hcenter, Grid.regularIntegrand]
    refine mul_pos (mul_pos (Real.exp_pos _) (hZpos _ hcenter))
      (Finset.prod_pos fun _ _ => ?_)
    simp [residualChord, Tests.ξ, Real.exp_pos, show 0 < 2 * A.t.σ^2 by positivity]
  have hs : A.S V ∈ (productUnif g.X n).support := by
    rw [(Bg.SphereUniformSupport.proof n hn).2 (ι := g.X)]
    exact mem_univ _
  have hl := (Measure.mem_support_iff_forall (A.S V)).mp hs {q | 0 < w q}
    ((isOpen_lt continuous_const hc).mem_nhds hwpos)
  exact (integral_pos_iff_support_of_nonneg hnonneg hw).mpr
    (hl.trans_le (measure_mono fun _ hq => ne_of_gt hq))

/-- The compact regular integral with a partition function smooth only on the two charts. -/
theorem local_regular_integral (A : RegularData g n) (hOne : A.Z = fun _ => 1) (hn : 0 < n)
    {Z : State g.X g.Y n → ℝ} (hZ : Hist.SmoothOn Z (chart A.t.τ ×ˢ chart A.ρ))
    (hZpos : ∀ p ∈ chart A.t.τ ×ˢ chart A.ρ, 0 < Z p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (g.regularFactor A.φ A.t A.b A.U A.S Z))
      (ambientChart (chart A.ρ)) ∧
    ∀ V ∈ chart A.ρ,
      IntegrableOn (fun q => g.regularIntegrand A.φ A.t A.b A.U A.S Z q V)
        (chart A.t.τ) (productUnif g.X n) ∧
      0 < g.regularFactor A.φ A.t A.b A.U A.S Z V := by
  have := isProbabilityMeasure_sphUnif hn
  have hμ : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  have hCoarse := isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := n) A.ρ)
  have hFine := isOpen_ambientChart (X := g.X) (n := n) isOpen_univ
  let ι (q : Config g.X n) (x : g.X) : Amb n := q x
  have hι : Continuous ι := continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hmem (q : Config g.X n) : ι q ∈ ambientChart (univ : Set (Config g.X n)) :=
    chart_ambient_coe _ (mem_univ q)
  have hk := localKernel_smooth A hZ
  have hI := compact_integral_on (productUnif g.X n) hCoarse hFine hk hι hmem
  refine ⟨hI.1.congr ?_, fun V hV => ?_⟩
  · intro v hv
    rw [normalizedExtension_apply _ _ hv.choose]
    simp_rw [show ∀ q, localKernel A Z (v, ι q) = _ from
      localKernel_spin A hOne Z v hv.choose]
    exact (integral_indicator (isOpen_chart A.t.τ).measurableSet).symm
  · let v (Y : g.Y) : Amb n := V Y
    have hv : v ∈ ambientChart (chart A.ρ) := chart_ambient_coe _ hV
    have hSpin : (fun Y => unitSpin (v Y) (hv.choose Y)) = V := by
      funext Y
      exact Subtype.ext (hat_coe (V Y))
    apply positive_indicator A hn hV (fun q hq => hZpos (q, V) ⟨hq, hV⟩)
    have hc : Continuous (fun q => localKernel A Z (v, ι q)) :=
      continuousOn_univ.mp (hk.continuousOn.comp (continuous_const.prodMk hι).continuousOn
        (fun q _ => ⟨hv, hmem q⟩))
    convert hc using 1
    funext q
    rw [show ι q = fun x => (q x : Amb n) from rfl, localKernel_spin A hOne Z v hv.choose, hSpin]

end
end SigmaModel.RegularOutput
