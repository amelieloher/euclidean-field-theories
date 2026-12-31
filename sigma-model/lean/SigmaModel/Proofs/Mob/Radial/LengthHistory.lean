module

public import SigmaModel.Proofs.Mob.MeanCloseness.Geometry
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Mob.Radial.TorusRead
public import SigmaModel.Proofs.Tools.History.Norms

/-! The scalar length moment at the calibration scale, L5263. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory MobMeanProof CostAngleChord
open scoped ENNReal NNReal

theorem length_history_torus {n L j : ℕ} {K : StepRules} {β : ℝ} {b B : ℕ → ℝ}
    {p : ℝ≥0} {C : ℝ} {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (hn : 3 ≤ n) (ht : L^j ≤ t 0) (hw : L^j ≤ w 0)
    (hB₀ : B 0 = β) {Ag : ℕ → ℝ}
    (hcompat : (rectChain t w).IsCompatible K.grid j)
    (hreg : ∀ i < j, (K.grid i).IsRegular Ag ∧ 0 < b i)
    (hlength : ∀ Y, SpinLpLe ((rectChain t w).locHistoryLaw (n := n) K.grid b β j) p
      (fun q => ‖spinMeanHarmonic 1 0 (L^j) (spinAmplitude n 1 (B 0) (B j))
        (rectChain t w) Y none (q 0)‖-1) C) :
    ∀ a : Site (t 0) (w 0), SpinLpLe (torusLaw β (t 0) (w 0) n) p
      (fun q => ‖mobMean (mobAmplitude n β (B j)) (square a (L^j)) q‖-1) C := by
  let X := rectChain t w
  let Z := mobAmplitude n β (B j)
  let f (a : Site (t 0) (w 0)) (q : Config (Site (t 0) (w 0)) n) :=
    ‖mobMean Z (square a (L^j)) q‖-1
  have hf a : StronglyMeasurable (f a) :=
    ((measurable_mobMean _ _).norm.sub measurable_const).stronglyMeasurable
  have hh := (hlength 0).2
  have he (q : X.LocHistory j n) :
      ‖spinMeanHarmonic 1 0 (L^j) (spinAmplitude n 1 (B 0) (B j)) X 0 none (q 0)‖ =
        ‖mobMean Z (square (0 : Site (t 0) (w 0)) (L^j)) (q 0)‖ := by
    have hh' : spinMeanHarmonic 1 0 (L^j) (spinAmplitude n 1 (B 0) (B j))
        X 0 none (q 0) = degreeOneIso n
          (mobMean Z (square ((X.per 0).proj (fun i => (L^j:ℕ)*(0:Lattice) i)) (L^j)) (q 0)) := by
      rw [hB₀]
      exact harmonic_mean_eq ht hw 0 Z (q 0)
    rw [hh',LinearIsometryEquiv.norm_map]
    have heq : (fun i => (L^j:ℕ)*(0:Lattice) i) = 0 := by funext i; simp
    rw [heq,map_zero]
  change eLpNorm (fun q : X.LocHistory j n =>
    ‖spinMeanHarmonic 1 0 (L^j) (spinAmplitude n 1 (B 0) (B j)) X 0 none (q 0)‖-1)
    _ _ ≤ _ at hh
  rw [show (fun q : X.LocHistory j n =>
    ‖spinMeanHarmonic 1 0 (L^j) (spinAmplitude n 1 (B 0) (B j)) X 0 none (q 0)‖-1) =
      (fun q => f 0 (q 0)) by funext q; rw [he]] at hh
  have hmap := Tools.history_level_eLpNorm (β := β) hn hcompat hreg
    (0 : Fin (j+1)) (p:ℝ≥0∞) (f 0) (hf 0).aestronglyMeasurable
  change eLpNorm (fun q : X.LocHistory j n => f 0 (q 0)) _ _ =
    eLpNorm (f 0) _ ((rectChain t w).locMarginal K.grid b β 0) at hmap
  rw [locMarginal_zero_rect (by omega : 0 < n)] at hmap
  have hzero : eLpNorm (f 0) (p:ℝ≥0∞) (torusLaw β (t 0) (w 0) n) ≤ ENNReal.ofReal C := by
    rw [← hmap]
    exact hh
  intro a
  refine ⟨hf a,?_⟩
  let T := fun q : Config (Site (t 0) (w 0)) n => q ∘ Equiv.addLeft a
  have hT := torusLaw_translate (by omega : 0 < n) β a
  have hF : f a = f 0 ∘ T := by
    funext q
    change f a q = f 0 (T q)
    unfold f mobMean T
    rw [ScreenPairScore.square_card (Or.inr ht) (Or.inr hw),
      ScreenPairScore.square_card (Or.inr ht) (Or.inr hw),
      MobNested.square_sum _ (Or.inr ht) (Or.inr hw),
      MobNested.square_sum _ (Or.inr ht) (Or.inr hw)]
    simp only [Function.comp_apply,Equiv.coe_addLeft,mobSite,zero_add]
  change eLpNorm (f a) _ _ ≤ _
  rw [hF,eLpNorm_comp_measurePreserving (hf 0).aestronglyMeasurable hT]
  exact hzero

end SigmaModel.MobRadialBounds
