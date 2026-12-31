module

public import SigmaModel.Proofs.Cal.ScalarLong.Symmetry
public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Rotation.Proof
public import SigmaModel.Proofs.Hist.Symmetry.Proof

/-!
# Covariance of the reverse step of an observation
For `CalScalarLong`, P2:L4875–4876 and L5043. The reverse kernel of an observation step commutes
with simultaneous rotations and, on a regular grid, with block translations, at every coarse
field of the chart of four times the radius.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist
open scoped ENNReal

/-- A symmetry of the regular density and of the history kernel is a symmetry of the reverse
step. -/
theorem reverseStep_map {g : Grid} {n : ℕ} {Γ : Type*} [MeasurableSpace Γ] (φ : ℝ → ℝ)
    (t : Tests) (b : ℝ) (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (h : HistoryWeights (Config g.X n × Config g.Y n) Γ (Config g.X n))
    [SFinite h.reference] (hw : Measurable (Function.uncurry h.weight))
    (hu : Measurable (fun z : (Config g.X n × Config g.Y n) × Γ => h.undo z.1 z.2))
    (e : Config g.X n ≃ᵐ Config g.X n)
    (he : MeasurePreserving e (productUnif g.X n) (productUnif g.X n))
    (hch : ∀ q, e q ∈ chart t.τ ↔ q ∈ chart t.τ) (V V' : Config g.Y n)
    (hI : ∀ q ∈ chart t.τ,
      g.regularIntegrand φ t b U S h.Z (e q) V' = g.regularIntegrand φ t b U S h.Z q V)
    (hrev : ∀ q ∈ chart t.τ, h.reverse (e q, V') = (h.reverse (q, V)).map e) :
    (g.reverseJoint φ t b U S h V').map (fun z => h.undo z.1 z.2) =
      ((g.reverseJoint φ t b U S h V).map (fun z => h.undo z.1 z.2)).map e := by
  have _ : NeZero g.fine := g.fine_pos
  have hchm : MeasurableSet (chart t.τ : Set (Config g.X n)) := by
    unfold chart
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun b => measurableSet_lt ?_ measurable_const
    unfold chord
    fun_prop
  have hpre : e ⁻¹' chart t.τ = chart t.τ := Set.ext hch
  have hν : MeasurePreserving e ((productUnif g.X n).restrict (chart t.τ))
      ((productUnif g.X n).restrict (chart t.τ)) := by
    have h1 := he.restrict_preimage hchm
    rwa [hpre] at h1
  have hjm : ∀ W : Config g.Y n, Measurable (fun q => h.joint (q, W)) := fun W =>
    (HistoryObservationKernel.measurable_joint h hw).comp measurable_prodMk_right
  have hjr : ∀ (W : Config g.Y n) (q : Config g.X n) (f : Config g.X n → ℝ≥0∞),
      Measurable f → ∫⁻ z, f (h.undo z.1 z.2) ∂h.joint (q, W) = ∫⁻ y, f y ∂h.reverse (q, W) := by
    intro W q f hf
    have hu1 : Measurable (h.undo (q, W)) := hu.comp measurable_prodMk_left
    have hf' : Measurable (fun z : (Config g.X n × Config g.Y n) × Γ => f (h.undo z.1 z.2)) :=
      hf.comp hu
    unfold HistoryWeights.joint HistoryWeights.reverse
    rw [lintegral_map hf' measurable_prodMk_left, lintegral_map hf hu1]
  have hexp : ∀ (W : Config g.Y n) (f : Config g.X n → ℝ≥0∞), Measurable f →
      ∫⁻ y, f y ∂(g.reverseJoint φ t b U S h W).map (fun z => h.undo z.1 z.2) =
        ∫⁻ q, ∫⁻ y, f y ∂h.reverse (q, W) ∂g.conditionalFine φ t b U S h.Z W := by
    intro W f hf
    have hf' : Measurable (fun z : (Config g.X n × Config g.Y n) × Γ => f (h.undo z.1 z.2)) :=
      hf.comp hu
    rw [lintegral_map hf hu, Grid.reverseJoint,
      Measure.lintegral_bind (hjm W).aemeasurable hf'.aemeasurable]
    exact lintegral_congr fun q => hjr W q f hf
  have hfac : g.regularFactor φ t b U S h.Z V' = g.regularFactor φ t b U S h.Z V := by
    unfold Grid.regularFactor
    rw [← hν.integral_comp e.measurableEmbedding]
    exact integral_congr_ae ((ae_restrict_mem hchm).mono fun q hq => hI q hq)
  have hcf : g.conditionalFine φ t b U S h.Z V' =
      (g.conditionalFine φ t b U S h.Z V).map e := by
    unfold Grid.conditionalFine
    refine Eq.symm ?_
    have h1 : ((productUnif g.X n).restrict (chart t.τ)).withDensity
          (fun q => ENNReal.ofReal (g.regularIntegrand φ t b U S h.Z q V /
            g.regularFactor φ t b U S h.Z V)) =
        ((productUnif g.X n).restrict (chart t.τ)).withDensity
          (fun q => ENNReal.ofReal (g.regularIntegrand φ t b U S h.Z (e q) V' /
            g.regularFactor φ t b U S h.Z V')) := by
      refine withDensity_congr_ae ((ae_restrict_mem hchm).mono fun q hq => ?_)
      change ENNReal.ofReal _ = ENNReal.ofReal _
      rw [hI q hq, hfac]
    rw [h1]
    exact HistoryRotation.map_withDensity_equiv e hν _ _ fun _ => rfl
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfe : Measurable (fun y => f (e y)) := hf.comp e.measurable
  have hm : ∀ (W : Config g.Y n), Measurable (fun q => ∫⁻ y, f y ∂h.reverse (q, W)) := by
    intro W
    have h1 : (fun q => ∫⁻ y, f y ∂h.reverse (q, W)) =
        fun q => ∫⁻ z, f (h.undo z.1 z.2) ∂h.joint (q, W) :=
      funext fun q => (hjr W q f hf).symm
    rw [h1]
    exact (Measure.measurable_lintegral (hf.comp hu)).comp (hjm W)
  rw [lintegral_map hf e.measurable, hexp V' f hf, hexp V _ hfe, hcf,
    lintegral_map (hm V') e.measurable]
  refine lintegral_congr_ae ?_
  have hac : ∀ᵐ q ∂g.conditionalFine φ t b U S h.Z V, q ∈ chart t.τ := by
    unfold Grid.conditionalFine
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hchm)
  refine hac.mono fun q hq => ?_
  dsimp only
  rw [hrev q hq, lintegral_map hf e.measurable]

section Step

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  {p : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ} {t : Tests}
  {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {θ : ℝ} {A : Allocation g}
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The reverse step commutes with simultaneous rotations. -/
theorem reverse_rot (hn : 3 ≤ n) (hleg : g.Legal) (hprop : RuleProperties p C P c₀ cPath)
    (hsm : RuleSmooth p C P) (hstep : ObservationStep g p φ t U S θ A)
    (hguard : CutoffGuards (R := g.coarse) (n := n) t)
    (hsym : ∀ j, (p.rules j).RotationEquivariant)
    (hU : ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart t.τ, U (rotConfig a q) = U q)
    (hS : ∀ V ∈ chart (4 * t.τ), ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
      S (rotConfig a V) = rotConfig a (S V))
    (β : ℝ) (a : Amb n ≃ₗᵢ[ℝ] Amb n) {V : Config g.Y n} (hV : V ∈ chart (4 * t.τ)) :
    (g.reverseJoint φ t β U S (p.weights ∅) (rotConfig a V)).map
        (fun z => (p.weights ∅).undo z.1 z.2) =
      ((g.reverseJoint φ t β U S (p.weights ∅) V).map
        (fun z => (p.weights ∅).undo z.1 z.2)).map (rotConfig a) := by
  have _ : NeZero g.fine := g.fine_pos
  have _ : NeZero g.coarse := g.coarse_pos
  have hnormal := HistoryNormalisation.proof n hn C P c₀ cPath
    hprop.positive.1 hprop.positive.2.2.1 hprop.positive.2.2.2 g.coarse hleg.1
    _ _ _ p hprop hsm ∅ MeasurableSet.empty
  have := hnormal.1
  have hrot : ∀ q ∈ chart t.τ,
      p.Z ∅ (rotConfig a q, rotConfig a V) = p.Z ∅ (q, V) ∧
        (p.weights ∅).reverse (rotConfig a q, rotConfig a V) =
          ((p.weights ∅).reverse (q, V)).map (rotConfig a) := by
    intro q hq
    have hin : (∀ z, z ∈ p.chart ↔ (rotConfig a z.1, rotConfig a z.2) ∈ p.chart) ∧
        (∀ z, z ∈ p.output ↔ (rotConfig a z.1, rotConfig a z.2) ∈ p.output) ∧
        (∀ z ∈ p.chart, p.energy (rotConfig a z.1, rotConfig a z.2) = p.energy z) ∧
        ∀ w, ∀ z ∈ p.chart, p.cutoff w (rotConfig a z.1, rotConfig a z.2) = p.cutoff w z := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ChainConditional.rotation_input hguard.1 hU hS hstep hguard a
    obtain ⟨q1, q2, q3, q4⟩ := hin
    have hq' : (q, V) ∈ p.chart := by
      rw [hstep.2.2.2.1]
      exact hq
    have h := (HistoryRotation.proof n hn C P c₀ cPath
      hprop.positive.1 hprop.positive.2.2.1 hprop.positive.2.2.2 g.coarse
      hleg.1 _ _ _ p hprop hsm hsym a q1 q2 q3 q4).2 (q, V) hq'
    exact ⟨h.1, h.2.symm⟩
  have he := HistoryRotation.coe_configEquiv g.X a
  have hI : ∀ q ∈ chart t.τ,
      g.regularIntegrand φ t β U S (p.weights ∅).Z (rotConfig a q) (rotConfig a V) =
        g.regularIntegrand φ t β U S (p.weights ∅).Z q V := fun q hq => by
    have hZ : (p.weights ∅).Z (rotConfig a q, rotConfig a V) = (p.weights ∅).Z (q, V) :=
      (hrot q hq).1
    unfold Grid.regularIntegrand
    rw [hZ, hS V hV a, hU a q hq]
    simp only [Grid.Wzero, Tests.Dres, CompactPass.noise_rotate, CompactPass.residual_rotate]
  have h := reverseStep_map φ t β U S (p.weights ∅) hnormal.2.2.1 hnormal.2.2.2.1
    (HistoryRotation.configEquiv g.X a) (HistoryRotation.preserving_config _ a)
    (fun q => by rw [he]; exact ChainConditional.chart_rotate_iff a) V (rotConfig a V)
    (fun q hq => by rw [he]; exact hI q hq)
    (fun q hq => by rw [he]; exact (hrot q hq).2)
  rwa [he] at h

/-- The fine translation which lifts the coarse translation `a`. -/
@[expose] def fineShift (g : Grid) (a : g.Y) : g.X :=
  (((g.L * a.1.val : ℕ) : ZMod g.fine), ((g.L * a.2.val : ℕ) : ZMod g.fine))

omit [LinearOrder g.TestLabel] in
theorem mean_shift (hleg : g.Legal) (hr : g.remainder = 0) (φ : ℝ → ℝ) (a : g.Y)
    (q : Config g.X n) (Y : g.Y) :
    g.mean φ (shiftEquiv n (fineShift g a) q) Y = g.mean φ q (Y - a) := by
  have _ : NeZero g.fine := g.fine_pos
  unfold Grid.mean
  refine (Equiv.sum_comp (Equiv.addRight (fineShift g a)) _).symm.trans
    (Finset.sum_congr rfl fun x _ => ?_)
  have hQ := congrFun (congrFun (CompactLocalCentres.regular_Q_translate g φ hleg hr a)
    (Y - a)) x
  rw [Matrix.submatrix_apply] at hQ
  have h1 : g.Q φ Y (x + fineShift g a) = g.Q φ (Y - a) x := by
    refine Eq.trans ?_ hQ
    exact congrArg (fun z => g.Q φ z (x + fineShift g a)) (sub_add_cancel Y a).symm
  rw [shiftEquiv_apply]
  exact congrArg₂ (fun (c : ℝ) (v : Sph n) => c • (v : Amb n)) h1
    (congrArg q (add_sub_cancel_right x (fineShift g a)))

/-- The reverse step commutes with block translations. -/
theorem reverse_shift (hn : 3 ≤ n) (hleg : g.Legal) (hr : g.remainder = 0)
    (hprop : RuleProperties p C P c₀ cPath)
    (hsm : RuleSmooth p C P) (hstep : ObservationStep g p φ t U S θ A)
    (hS : g.ReferenceCentres t.τ S) (β : ℝ) (a : g.Y)
    (hsym : ∃ Sy : StepSymmetry p, Sy.Valid p ∧ (∀ y, Sy.observation y = y + a) ∧
      ∀ x, Sy.fine x = x + fineShift g a)
    (hU : ∀ q ∈ chart t.τ, U (shiftEquiv n (fineShift g a) q) = U q)
    {V : Config g.Y n} (haV : shiftEquiv n a V ∈ chart (4 * t.τ)) :
    (g.reverseJoint φ t β U S (p.weights ∅) (shiftEquiv n a V)).map
        (fun z => (p.weights ∅).undo z.1 z.2) =
      ((g.reverseJoint φ t β U S (p.weights ∅) V).map
        (fun z => (p.weights ∅).undo z.1 z.2)).map (shiftEquiv n (fineShift g a)) := by
  have _ : NeZero g.fine := g.fine_pos
  have _ : NeZero g.coarse := g.coarse_pos
  have hnormal := HistoryNormalisation.proof n hn C P c₀ cPath
    hprop.positive.1 hprop.positive.2.2.1 hprop.positive.2.2.2 g.coarse hleg.1
    _ _ _ p hprop hsm ∅ MeasurableSet.empty
  have := hnormal.1
  have hcent : S (shiftEquiv n a V) = shiftEquiv n (fineShift g a) (S V) := by
    funext x
    have h := hS.1 a (shiftEquiv n a V) haV (x - fineShift g a)
    have hV' : (fun Y => shiftEquiv n a V (Y + a)) = V := by
      funext Y
      rw [shiftEquiv_apply, add_sub_cancel_right]
    have hx : x - fineShift g a +
        (((g.L : ZMod g.fine) * (a.1.val : ℕ)), ((g.L : ZMod g.fine) * (a.2.val : ℕ))) = x := by
      have h2 : (((g.L : ZMod g.fine) * (a.1.val : ℕ)), ((g.L : ZMod g.fine) * (a.2.val : ℕ))) =
          fineShift g a := by
        unfold fineShift
        simp only [Nat.cast_mul]
      rw [h2]
      exact sub_add_cancel x _
    rw [hV', hx] at h
    rw [shiftEquiv_apply]
    exact h.symm
  obtain ⟨Sy, hSv, hobs, hfine⟩ := hsym
  have hfs : ∀ x, Sy.fine.symm x = x - fineShift g a := fun x => by
    rw [Equiv.symm_apply_eq, hfine]
    exact (sub_add_cancel x (fineShift g a)).symm
  have hos : ∀ y, Sy.observation.symm y = y - a := fun y => by
    rw [Equiv.symm_apply_eq, hobs, sub_add_cancel]
  have hact : ∀ q : Config g.X n,
      Sy.act p (q, V) = (shiftEquiv n (fineShift g a) q, shiftEquiv n a V) := fun q => by
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · exact (congrArg q (hfs x)).trans (shiftEquiv_apply _ q x).symm
    · exact (congrArg V (hos y)).trans (shiftEquiv_apply a V y).symm
  have hsymm : ∀ q ∈ chart t.τ,
      p.Z ∅ (shiftEquiv n (fineShift g a) q, shiftEquiv n a V) = p.Z ∅ (q, V) ∧
        (p.weights ∅).reverse (shiftEquiv n (fineShift g a) q, shiftEquiv n a V) =
          ((p.weights ∅).reverse (q, V)).map (shiftEquiv n (fineShift g a)) := by
    intro q hq
    have hq' : (q, V) ∈ p.chart := by
      rw [hstep.2.2.2.1]
      exact hq
    have h := (HistorySymmetry.proof n hn C P c₀ cPath
      hprop.positive.1 hprop.positive.2.2.1 hprop.positive.2.2.2 g.coarse
      hleg.1 _ _ _ p hprop hsm Sy hSv).2 (q, V) hq'
    rw [hact] at h
    refine ⟨h.1, h.2.symm.trans ?_⟩
    congr 1
    funext w x
    rw [shiftEquiv_apply]
    exact congrArg w (hfs x)
  refine reverseStep_map φ t β U S (p.weights ∅) hnormal.2.2.1 hnormal.2.2.2.1
    (shiftEquiv n (fineShift g a)) (preserving_shift _)
    (fun q => chart_shift_iff _ q) V (shiftEquiv n a V) (fun q hq => ?_)
    (fun q hq => (hsymm q hq).2)
  have hZ : (p.weights ∅).Z (shiftEquiv n (fineShift g a) q, shiftEquiv n a V) =
      (p.weights ∅).Z (q, V) := (hsymm q hq).1
  have hW : g.Wzero φ (shiftEquiv n (fineShift g a) q) (shiftEquiv n a V) =
      g.Wzero φ q V := by
    unfold Grid.Wzero Grid.noiseChord
    refine Eq.trans (Finset.sum_congr rfl fun Y _ => ?_)
      (Equiv.sum_comp (Equiv.subRight a)
        (fun Y : g.Y => ‖(V Y : Amb n) - hat (g.mean φ q Y)‖ ^ 2 / 2))
    rw [mean_shift hleg hr, shiftEquiv_apply]
    rfl
  have hres : ∀ x, residualChord (shiftEquiv n (fineShift g a) q)
        (shiftEquiv n (fineShift g a) (S V)) x =
      residualChord q (S V) (x - fineShift g a) := fun x => by
    unfold residualChord
    rw [shiftEquiv_apply, shiftEquiv_apply]
  have hD : t.Dres (shiftEquiv n (fineShift g a) q) (shiftEquiv n (fineShift g a) (S V)) =
      t.Dres q (S V) := by
    unfold Tests.Dres
    simp only [hres]
    congr 1
    exact Equiv.sum_comp (Equiv.subRight (fineShift g a))
      (fun x => t.B (t.kpen * t.δ) (residualChord q (S V) x))
  have hξ : ∏ x, t.ξ (residualChord (shiftEquiv n (fineShift g a) q)
        (shiftEquiv n (fineShift g a) (S V)) x) = ∏ x, t.ξ (residualChord q (S V) x) := by
    simp only [hres]
    exact Equiv.prod_comp (Equiv.subRight (fineShift g a))
      (fun x => t.ξ (residualChord q (S V) x))
  unfold Grid.regularIntegrand
  rw [hZ, hW, hU q hq, hcent, hD, hξ]

end Step

end SigmaModel.CalScalarLong
