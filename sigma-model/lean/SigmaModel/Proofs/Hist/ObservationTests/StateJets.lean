module

public import SigmaModel.Defs.Hist.Weights
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Smoothness and jets of functions of states through their ambient form

General lemmas for `SmoothOn` and `jointJet` (the cutoffs of P2:L1760, L1876-1878). If a
function of the states agrees on the unit spins with a function `F` of the ambient spins,
then smoothness and jets are those of `F`. On a fixed volume every order of jets is bounded.
-/

public section

open SigmaModel.Compact SigmaModel.Hist Filter Set
open scoped Topology

namespace SigmaModel.HistObsTests

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
theorem eventuallyEq_of_read (f : State X Y n → ℝ) (F : ((X ⊕ Y) → Amb n) → ℝ)
    (h : ∀ w (hw : ∀ i, w i ≠ 0), f (splitState fun i => unitSpin (w i) (hw i)) = F w)
    {w : (X ⊕ Y) → Amb n} (hw : ∀ i, w i ≠ 0) :
    normalizedExtension (f ∘ splitState) =ᶠ[𝓝 w] F := by
  have hn : ∀ᶠ v in 𝓝 w, ∀ i, v i ≠ 0 := by
    rw [eventually_all]
    exact fun i => (continuous_apply i).continuousAt.eventually_ne (hw i)
  filter_upwards [hn] with v hv
  rw [normalizedExtension, dite_eq_left hv]
  exact h v hv

omit [DecidableEq X] [DecidableEq Y] in
theorem smoothOn_of_read (f : State X Y n → ℝ) (F : ((X ⊕ Y) → Amb n) → ℝ)
    (h : ∀ w (hw : ∀ i, w i ≠ 0), f (splitState fun i => unitSpin (w i) (hw i)) = F w)
    (D : Set (State X Y n))
    (hF : ∀ w ∈ ambientChart (splitState ⁻¹' D), ContDiffAt ℝ (↑(⊤ : ENat)) F w) :
    SmoothOn f D := by
  intro w hw
  exact ((hF w hw).congr_of_eventuallyEq
    (eventuallyEq_of_read f F h hw.1)).contDiffWithinAt

omit [DecidableEq X] [DecidableEq Y] in
theorem continuousOn_of_smoothOn {f : State X Y n → ℝ} {D : Set (State X Y n)}
    (h : SmoothOn f D) : ContinuousOn f D := by
  have hc : Continuous (fun r : State X Y n => fun i => (joinState r i : Amb n)) := by
    refine continuous_pi fun i => ?_
    cases i with
    | inl x =>
      exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    | inr y =>
      exact continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
  have hm : MapsTo (fun r : State X Y n => fun i => (joinState r i : Amb n)) D
      (ambientChart (splitState ⁻¹' D)) := fun r hr =>
    CompactLocalCentres.ambientChart_coe _ (joinState r) (by exact hr)
  refine (h.continuousOn.comp hc.continuousOn hm).congr fun r _ => ?_
  rw [Function.comp_apply, CompactLocalCentres.normalizedExtension_coe]
  rfl

theorem abs_jointJet_le (f : State X Y n → ℝ) (F : ((X ⊕ Y) → Amb n) → ℝ)
    (h : ∀ w (hw : ∀ i, w i ≠ 0), f (splitState fun i => unitSpin (w i) (hw i)) = F w)
    {m : ℕ} (r : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) {B : ℝ}
    (hB : ‖iteratedFDeriv ℝ m F (fun i => (joinState r i : Amb n))‖ ≤ B) :
    |jointJet f r I v| ≤ B := by
  have hw : ∀ i, (joinState r i : Amb n) ≠ 0 := fun i =>
    CompactLocalCentres.spin_ne_zero _
  have he := ((eventuallyEq_of_read f F h hw).iteratedFDeriv ℝ m).eq_of_nhds
  unfold jointJet jet
  rw [he, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul hB (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hB)).trans_eq
    (mul_one B)
  rw [Pi.norm_single]
  exact hv i

/-- On a fixed volume every order of jets is bounded, by compactness of the spins. -/
theorem jointJet_bounded (f : State X Y n → ℝ) (F : ((X ⊕ Y) → Amb n) → ℝ)
    (h : ∀ w (hw : ∀ i, w i ≠ 0), f (splitState fun i => unitSpin (w i) (hw i)) = F w)
    (hF : ∀ w : (X ⊕ Y) → Amb n, (∀ i, w i ≠ 0) → ContDiffAt ℝ (↑(⊤ : ENat)) F w)
    (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (I : Fin m → X ⊕ Y) v (r : State X Y n), (∀ i, ‖v i‖ ≤ 1) →
      |jointJet f r I v| ≤ K := by
  let S : Set ((X ⊕ Y) → Amb n) := Set.pi univ fun _ => Metric.sphere (0 : Amb n) 1
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  obtain ⟨B, hB, hj⟩ := LiftFlatScore.JetAt.compact (r := m) (f := F) hS fun w hw => by
    refine (hF w fun i => ?_).of_le (by exact_mod_cast le_top)
    have : ‖w i‖ = 1 := by simpa using hw i (mem_univ i)
    exact norm_ne_zero_iff.mp (by rw [this]; norm_num)
  refine ⟨B, one_pos.trans_le hB, fun I v r hv => ?_⟩
  refine abs_jointJet_le f F h r I v hv ((hj _ fun i _ => ?_).norm_le m le_rfl)
  simp

end SigmaModel.HistObsTests
