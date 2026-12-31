module

public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-! The two-ended box supremum after translating its two spatial arguments
by a common centre, Step 2 of the proof of Proposition 10.5. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.LocalisationProof

private theorem iSup_dense {ι : Type} [TopologicalSpace ι] {z : ℕ → ι} (hz : DenseRange z)
    {f : ι → ℝ≥0∞} (hf : Continuous f) : (⨆ i : ℕ, f (z i)) = ⨆ i : ι, f i := by
  refine le_antisymm (iSup_le fun i => le_iSup f (z i)) (iSup_le fun x => ?_)
  have hc : IsClosed {j | f j ≤ ⨆ i, f (z i)} := isClosed_le hf continuous_const
  have hsub : range z ⊆ {j | f j ≤ ⨆ i, f (z i)} := by
    rintro _ ⟨i, rfl⟩
    exact le_iSup (fun i => f (z i)) i
  exact hc.closure_subset_iff.2 hsub (hz x)

private theorem iSup_fin_seq {f : ℕ → ℝ≥0∞} :
    (⨆ n : ℕ, ⨆ k : Fin n, f k.val) = ⨆ k : ℕ, f k := by
  refine le_antisymm (iSup_le fun n => iSup_le fun k => le_iSup f k.val) (iSup_le fun k => ?_)
  exact le_iSup_of_le (k + 1) (le_iSup (fun i : Fin (k + 1) => f i.val) ⟨k, Nat.lt_succ_self _⟩)

private theorem lintegral_fin_seq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω, ⨆ i : ℕ, f i ω ∂P) = ⨆ n : ℕ, ∫⁻ ω, ⨆ i : Fin n, f i.val ω ∂P := by
  let F (n : ℕ) (ω : Ω) := ⨆ i : Fin n, f i.val ω
  have hF (n : ℕ) : Measurable (F n) := Measurable.iSup fun i => hf i.val
  have hmon : Monotone F := fun _ _ hab ω =>
    iSup_le fun i => le_iSup (fun k : Fin _ => f k.val ω) (Fin.castLE hab i)
  rw [← lintegral_iSup hF hmon]
  exact lintegral_congr fun _ => iSup_fin_seq.symm

/-- Translating the observation centre of the box weight preserves its
moment. The proof uses the finite-dimensional shift identity on a dense
sequence and monotone convergence. -/
public theorem translated_box_norm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {s t r α b q : ℝ} (ht : 2 ≤ t) (hα : 0 < α) (hq : 0 < q) (z : Plane) :
    let F (z : Plane) (ω : Ω) := ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
      (|twoEndedHeight η d v ξ s (s + t) (r • x + z) (r • y + z) ω - b| /
        (1 + ‖x‖ + ‖y‖) ^ α)
    AEMeasurable (F z) P ∧
      eLpNorm (F z) (ENNReal.ofReal q) P = eLpNorm (F 0) (ENNReal.ofReal q) P := by
  intro F
  let X := Plane × Plane
  let x := denseSeq X
  have hx : DenseRange x := denseRange_denseSeq X
  let W (z : Plane) (p : X) (ω : Ω) :=
    ENNReal.ofReal (|twoEndedHeight η d v ξ s (s + t) (r • p.1 + z) (r • p.2 + z) ω - b| /
      (1 + ‖p.1‖ + ‖p.2‖) ^ α)
  obtain ⟨_, hm, _, hc⟩ := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s (s + t)
    (by linarith)
  have hW (z : Plane) (p : X) : Measurable (W z p) :=
    (continuous_abs.measurable.comp ((hm (r • p.1 + z) (r • p.2 + z)).sub_const b)).div_const _ |>.ennreal_ofReal
  have hcont (z : Plane) (ω : Ω) : Continuous (fun p : X => W z p ω) := by
    have hg : Continuous (fun p : X => (r • p.1 + z, r • p.2 + z)) := by fun_prop
    have hn : Continuous (fun p : X => (1 + ‖p.1‖ + ‖p.2‖) ^ α) :=
      (Real.continuous_rpow_const hα.le).comp (by fun_prop)
    exact ENNReal.continuous_ofReal.comp
      ((((hc ω).comp hg).sub continuous_const).abs.div hn
        (fun p => (Real.rpow_pos_of_pos (by positivity) α).ne'))
  have hF (z : Plane) : F z = (fun ω => ⨆ i : ℕ, W z (x i) ω) := by
    funext ω
    rw [iSup_dense hx (hcont z ω)]
    exact (iSup_prod (f := fun p : X => W z p ω)).symm
  have hmF (z : Plane) : Measurable (F z) := by
    rw [hF]
    exact Measurable.iSup fun i => hW z (x i)
  refine ⟨(hmF z).aemeasurable, ?_⟩
  have hfin (n : ℕ) :
      (∫⁻ ω, ⨆ i : Fin n, W z (x i.val) ω ^ q ∂P) =
        ∫⁻ ω, ⨆ i : Fin n, W 0 (x i.val) ω ^ q ∂P := by
    let V (z : Plane) (ω : Ω) (i : Fin n) :=
      twoEndedHeight η d v ξ s (s + t) (r • (x i.val).1 + z) (r • (x i.val).2 + z) ω
    let T (u : Fin n → ℝ) :=
      ⨆ i : Fin n, (ENNReal.ofReal (|u i - b| / (1 + ‖(x i.val).1‖ + ‖(x i.val).2‖) ^ α)) ^ q
    have hV (z : Plane) : Measurable (V z) := Measurable.of_eval fun i => hm _ _
    have hT : Measurable T := Measurable.iSup fun i =>
      ((continuous_abs.measurable.comp ((measurable_pi_apply (X := fun _ => ℝ) i).sub_const b)).div_const _).ennreal_ofReal.pow_const q
    have hmap : P.map (V z) = P.map (V 0) := by
      have hh := (Foundations.twoEndedInvariance η d v l hd hv hdl Ω P ξ hξ z 0 0 n
        (fun _ => s) (fun _ => s + t) (fun i => r • (x i.val).1) (fun i => r • (x i.val).2)
        (fun _ => by linarith)).1
      simpa only [V, add_zero, smul_zero] using hh
    change (∫⁻ ω, T (V z ω) ∂P) = ∫⁻ ω, T (V 0 ω) ∂P
    rw [← lintegral_map hT (hV z), ← lintegral_map hT (hV 0), hmap]
  have hi (z : Plane) :
      (∫⁻ ω, F z ω ^ q ∂P) = ⨆ n : ℕ, ∫⁻ ω, ⨆ i : Fin n, W z (x i.val) ω ^ q ∂P := by
    have he (f : ℕ → ℝ≥0∞) : (⨆ i, f i) ^ q = ⨆ i, f i ^ q :=
      (ENNReal.orderIsoRpow q hq).map_iSup f
    simp_rw [hF, he]
    exact lintegral_fin_seq (fun i => (hW z (x i)).pow_const q)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    (hmF z).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    (hmF 0).aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hq.le, hi, hfin]

end KPZ.LocalisationProof
