module

public import SigmaModel.Proofs.Lift.ResampleCoupled.InitialPrefix

/-! Equip the initial pair with the reference law for all its prefixes (L3826, L3844). -/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.ResampleCoupled

variable {n J : ℕ} {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
  {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}

local notation "X" => rectChain t w
local notation "Q" => Config (TorusChain.Grp X 0) n
local notation "Hist" => TorusChain.LocHistory X J n

theorem initial_setup (hn : 3 ≤ n) (hc : (X).IsCompatible g J)
    (hr : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (D : Finset ((X).Grp 0)) (ν : Measure (Hist × Hist))
    (hν : LiftResamplePair X g b β ν (fun f => liftExteriorAvg β D ((X).liftHat g b f))) :
    ∃ (H : HistorySetup n J X g b β A) (P : PairData H J le_rfl), P.law = ν := by
  obtain ⟨hμ, hmar⟩ := LocHistoryMarginals.proof n hn g A b β J X hc hr
  let : IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J) := hμ
  let : IsProbabilityMeasure ((X).locMarginal (n := n) g b β 0) := (hmar 0).2.2.1
  let : IsProbabilityMeasure (ν.map Prod.fst) := hν.1 ▸ hμ
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  obtain ⟨η,hη,he⟩ := Bg.CondUpdateKernel.proof n (t 0) (w 0) (by omega) β D
  let : IsMarkovKernel η := hη
  let ρ : Measure (Q × Q) := (X).locMarginal g b β 0 ⊗ₘ η
  have hF (j : ℕ) (hj : j ≤ J) := Tools.liftFutureLaw_kernel (n := n) (J := j)
    X g b A (by omega : 2 ≤ n) β (fun i hi => hr i (hi.trans_le hj))
  let H : HistorySetup n J X g b β A :=
    ⟨hn,hc,hr,ρ,inferInstance,fun j hj => (hF j hj).choose,
      fun j hj => (hF j hj).choose_spec.1,fun j hj => (hF j hj).choose_spec.2.1⟩
  let : IsMarkovKernel (H.future J le_rfl) := H.futureMarkov J le_rfl
  have hjoint : ν.map (joint X J) = H.ref J le_rfl :=
    joint_eq_reference g b β D ν hν η he (H.future J le_rfl) (H.futureEq J le_rfl)
  exact ⟨H,⟨ν,hν.1,hν.2.1,hjoint⟩,rfl⟩

end SigmaModel.ResampleCoupled
