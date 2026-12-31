module

public import SigmaModel.Proofs.Mob.Radial.Endpoints
public import SigmaModel.Proofs.Spin.MeanLinear.Terminal
public import SigmaModel.Statements.Mob.Radial

/-! Tensor form of the radial reduction, L5186–L5220 and L5237–L5243. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinMeanLinear CostAngleChord
open scoped ENNReal NNReal

theorem reduction_history_lp {n L i j k : ℕ} {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    (_hi : i ≤ j) (hj : j ≤ k) (p : ℝ≥0) (a : Lattice) (s δ : ℝ)
    (Ψ : Amb n → Amb n) (hΨ : Measurable Ψ)
    (W : (spinWindow 0 (spinRadius 1 (b j)) → Amb n) → Amb n)
    (hW : SpinCOne W)
    (hred : eLpNorm (fun q : X.LocHistory k n =>
      spinCellMean (L^(k-i)) a none (fun x =>
        Ψ (spinMeanVector 0 (L^i) s X x none (q ⟨0,by omega⟩))) -
      spinCellMean (L^(k-j)) a none (fun x =>
        W (fun y => q ⟨j,by omega⟩ ((X.per j).proj (x+y.1))))) (p:ℝ≥0∞)
      (X.locHistoryLaw g b β k) ≤ ENNReal.ofReal δ) :
    SpinLpLe (X.locHistoryLaw g b β k) p
      ((fun q : X.LocHistory k n => degreeOneIso n
        (spinCellMean (L^(k-i)) a none (fun x =>
          Ψ (spinMeanVector 0 (L^i) s X x none (q ⟨0,by omega⟩))))) -
        historyCell X ⟨j,by omega⟩ (L^(k-j)) a (spinRadius 1 (b j))
          (degreeOneIso n ∘ W)) δ := by
  let U := fun q : X.LocHistory k n => spinCellMean (L^(k-i)) a none (fun x =>
    Ψ (spinMeanVector 0 (L^i) s X x none (q ⟨0,by omega⟩)))
  let V := fun q : X.LocHistory k n => spinCellMean (L^(k-j)) a none (fun x =>
    W (fun y => q ⟨j,by omega⟩ ((X.per j).proj (x+y.1))))
  have hU : StronglyMeasurable U := by
    apply cellMean_measurable
    intro x hx
    apply hΨ.stronglyMeasurable.comp_measurable
    change Measurable (s⁻¹ • (fun q : X.LocHistory k n =>
      spinCellMean (L^i) x none (fun y => (q ⟨0,by omega⟩ ((X.per 0).proj y) : Amb n))))
    apply Measurable.const_smul
    apply StronglyMeasurable.measurable
    exact cellMean_measurable _ _ _ (fun y hy =>
      (continuous_subtype_val.comp ((continuous_apply _).comp
        (continuous_apply _))).stronglyMeasurable)
  have hV : StronglyMeasurable V := by
    apply cellMean_measurable
    intro x hx
    let read := fun q : X.LocHistory k n =>
      fun y : spinWindow 0 (spinRadius 1 (b j)) => q ⟨j,by omega⟩ ((X.per j).proj (x+y.1))
    have hm : Measurable read := Measurable.of_eval fun y =>
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    exact (continuous_config hW).stronglyMeasurable.comp_measurable hm
  have hh := moment_isometry (degreeOneIso n) (show SpinLpLe _ p (U-V) δ from
    ⟨hU.sub hV,hred⟩)
  convert hh using 1
  funext q
  change degreeOneIso n (U q) -
    historyCell X ⟨j,by omega⟩ (L^(k-j)) a (spinRadius 1 (b j)) (degreeOneIso n ∘ W) q =
      degreeOneIso n (U q-V q)
  rw [map_sub]
  congr 1
  unfold historyCell V spinCellMean
  simp only [map_smul,map_sum,Function.comp_apply,add_comm]

end SigmaModel.MobRadialBounds
