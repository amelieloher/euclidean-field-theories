module

public import SigmaModel.Proofs.Lift.OneSmooth.Cutoff
public import SigmaModel.Proofs.Lift.Uncut.Proof
public import SigmaModel.Proofs.Lift.SourceExpansion.Prediction
public import SigmaModel.Proofs.Lift.FlatCost.MeanBranch

/-! LiftOneSmooth (L4016–L4020): linear coordinate copying and local coefficient traces. -/

public section

namespace SigmaModel.LiftOneSmoothProof

open LiftOneProof LiftFlatScore LiftUncutSmoothProof Filter Tools
open scoped Matrix Topology

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

def outputSite (x : X.Grp i) (j : AuxCoarse D) : Sites X i :=
  open Classical in
  if pull D X i x j ∈ patch D X i x then Sum.inr (pull D X i x j)
  else Sum.inr ((X.per (i + 1)).proj (LiftOneProof.anchor D X i x))

def copiedSite (x : X.Grp i) : JointSite D → Sites X i :=
  open Classical in
  fun
  | .inr j => outputSite D X i x j
  | .inl y =>
    if (X.per i).blockOf D.grid (X.per (i + 1)) (pullFine D X i x y) ∈ patch D X i x
    then Sum.inl (pullFine D X i x y)
    else outputSite D X i x (D.chart.parent y)

def copied (x : X.Grp i) (q : Config (Sites X i) n) : Config (JointSite D) n :=
  q ∘ copiedSite D X i x

theorem copied_output (x : X.Grp i) (q : Config (Sites X i) n) :
    copied D X i x q ∘ Sum.inr = completeV D X i x (q ∘ Sum.inr) := by
  classical
  funext j
  simp only [copied, copiedSite, outputSite, completeV, Function.comp_apply]
  split <;> rfl

theorem copied_input (x : X.Grp i) (q : Config (Sites X i) n) :
    copied D X i x q ∘ Sum.inl = completeQ D X i x (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  classical
  funext y
  simp only [copied, copiedSite, completeQ, Function.comp_apply]
  split
  · rfl
  · unfold outputSite completeV
    split <;> rfl

def copyLinear (x : X.Grp i) : (Sites X i → Amb n) →L[ℝ] (JointSite D → Amb n) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sites X i => Amb n) (copiedSite D X i x j)

theorem copyLinear_norm (x : X.Grp i) : ‖copyLinear D X i x‖ ≤ 1 := by
  apply ContinuousLinearMap.norm_pi_le_of_le _ zero_le_one
  intro j
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [ContinuousLinearMap.proj_apply, one_mul] using
      norm_le_pi_norm u (copiedSite D X i x j)

theorem copyLinear_trace (x : X.Grp i) (q : Config (Sites X i) n) :
    copyLinear D X i x (Bg.ambientConfig q) = Bg.ambientConfig (copied D X i x q) := by
  funext j
  rfl

theorem copied_continuous (x : X.Grp i) : Continuous (copied D X i x) :=
  continuous_pi fun j => continuous_apply (copiedSite D X i x j)

theorem copied_coherent {Q : ℝ} (H : Geometry D X i Q) (x : X.Grp i)
    (q : Config (Sites X i) n) (h : ClosedChords (D := D) x (q ∘ Sum.inl) (q ∘ Sum.inr)) :
    LiftCoherentPair D (q (Sum.inr ((X.per i).blockOf D.grid (X.per (i + 1)) x)))
      (copied D X i x q ∘ Sum.inl) (copied D X i x q ∘ Sum.inr) := by
  rw [copied_input, copied_output]
  exact H.coherent x _ _ h

open Classical in
theorem kernel_formula (q : Config (Sites X i) n)
    (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n) :
    D.kernel X i (q ∘ Sum.inl) (q ∘ Sum.inr) x α =
      prediction D X i x α + X.liftCutoff D.grid D.strength D.nextStrength i x.1
        (q ∘ Sum.inl) (q ∘ Sum.inr) *
      ∑ j, if pull D X i x.1 j = α.1 then
        D.uncutCorrection (copied D X i x.1 q ∘ Sum.inl) (copied D X i x.1 q ∘ Sum.inr)
          (auxAnchor D X i x.1, x.2) (j, α.2) else 0 := by
  classical
  rw [copied_input, copied_output]
  have h := kernel_entry D X i (q ∘ Sum.inl) (q ∘ Sum.inr) x α
  rw [Matrix.sub_apply] at h
  linarith only [h]

omit [NeZero L] in
/-- A point outside the closed chord window has a neighbourhood where the cutoff vanishes. -/
theorem off_window_cutoff (X : TorusChain) (i : ℕ) (D : LiftStepData n L)
    (hb : Real.exp 1 ≤ D.strength)
    (q : Config (Sites X i) n) (x : LiftLabel (X.Grp i) n)
    (h : ¬ ClosedChords (D := D) x.1 (q ∘ Sum.inl) (q ∘ Sum.inr)) :
    ∀ᶠ v in 𝓝 q, X.liftCutoff D.grid D.strength D.nextStrength i x.1
      (v ∘ Sum.inl) (v ∘ Sum.inr) = 0 := by
  classical
  unfold ClosedChords at h
  obtain ⟨e, he⟩ := not_forall.mp h
  have he' := not_le.mp he
  let f := fun v : Config (Sites X i) n =>
    X.liftPatchChords D.grid D.strength D.nextStrength i (patch D X i x.1)
      (v ∘ Sum.inl) (v ∘ Sum.inr) e
  have hpair : Continuous (fun v : Config (Sites X i) n =>
      (v ∘ Sum.inl, v ∘ Sum.inr)) := by
    exact (continuous_pi fun j => continuous_apply (Sum.inl j)).prodMk
      (continuous_pi fun j => continuous_apply (Sum.inr j))
  have hf₀ := LiftChordProof.patchChord_continuous X (n := n) D.grid D.strength D.nextStrength i
    (patch D X i x.1) e
  have hf₁ := hf₀.comp hpair
  have hf : Continuous f := hf₁
  have hv : ∀ᶠ v in 𝓝 q, 2 * Real.log D.strength < f v :=
    hf.continuousAt.eventually (lt_mem_nhds (show 2 * Real.log D.strength < f q from he'))
  have hs := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hb)).mpr hb
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hz, _⟩ := hcut (Real.log D.strength ^ 2)
    ((2 * Real.log D.strength) ^ 2) (by nlinarith)
  filter_upwards [hv] with v hv
  unfold TorusChain.liftCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  exact hz _ (pow_le_pow_left₀ (by linarith) hv.le 2)

theorem off_window (X : TorusChain) (i : ℕ) (D : LiftStepData n L)
    (hb : Real.exp 1 ≤ D.strength)
    (q : Config (Sites X i) n) (x : LiftLabel (X.Grp i) n)
    (α : LiftLabel (X.Grp (i + 1)) n)
    (h : ¬ ClosedChords (D := D) x.1 (q ∘ Sum.inl) (q ∘ Sum.inr)) :
    ∀ᶠ v in 𝓝 q, D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x α = prediction D X i x α := by
  filter_upwards [off_window_cutoff X i D hb q x h] with v hv
  have hv' := kernel_formula D X i v x α
  rw [hv, zero_mul, add_zero] at hv'
  exact hv'

/-- Uniform prediction entry bounds on any compatible period, including the auxiliary one. -/
theorem prediction_entries (A : ℕ → ℝ) (F : FormClass) (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} [NeZero L] (D : LiftStepData n L) (φ : ℝ → ℝ),
      D.grid = ordinaryGrid φ L → D.grid.IsRegular A → IsForm F D.form →
      D.grid.IsCovariance D.form D.covariance →
      ∀ X i, (X.per i).IsCoarse D.grid (X.per (i+1)) →
        ∀ x α, ‖prediction D X i x α‖ ≤ B := by
  obtain ⟨a, B, ha, hB, hpred⟩ := LiftSource.fixed_side_prediction A F L
  refine ⟨(1 + Real.exp (a * L)) * B, by positivity, ?_⟩
  intro n _ D φ hgrid hg hform hcov X i hc x α
  have hside : D.grid.side = L := by rw [hgrid]; rfl
  have hp := hpred hg hside hform hcov
  rw [hgrid] at hg hcov hc hp
  have hh := (LiftSource.folded_compensated_prediction hg hform hcov ha.le hp
    X i hc (Real.log D.strength)).1.1 x.1
  rw [← hgrid] at hh
  unfold prediction liftPlaneKernel
  simp only [Matrix.of_apply]
  split
  · have hnon : 0 ≤ a * X.liftParentDist D.grid i x.1 α.1 :=
      mul_nonneg ha.le (parentDist_nonneg X D.grid i x.1 α.1)
    have hr := hh.1.le_tsum α.1 (fun _ _ => by positivity)
    exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hnon)).trans
      (hr.trans hh.2)
  · simp
    positivity

end

end SigmaModel.LiftOneSmoothProof


