module

public import SigmaModel.Proofs.Point.HeatCells.Moments
public import SigmaModel.Proofs.Mass.MeanChord.Observed
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Mob.MeanCloseness.Geometry
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation

/-! Compare the microscopic cell tensors with the level-j harmonic, L7684–L7695. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private theorem spinMean_zero_eq {n L j t : ℕ} [NeZero L] [NeZero t]
    (l : ℕ) (Z : ℝ) (q : Config (Site (towerSide L t j 0) (towerSide L t j 0)) n) :
    let s := towerSide L t j
    spinMeanHarmonic l 0 (L ^ j) Z (rectChain s s) 0 none q =
      cellAverage l Z (mobCellSpins (s := L ^ j) 0 q) := by
  classical
  dsimp only
  let R := towerSide L t j 0
  have hd : L ^ j ≤ R := by
    simp only [R, towerSide, Nat.sub_zero]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos t)
  let S := spinDescendants (L ^ j) 0 none
  let T := Periods.square R R
  have him : S.image T.proj = square 0 (L ^ j) := by
    have he := MobMeanProof.descendants_image (t := R) (w := R) (d := L ^ j) 0
    change S.image T.proj = square (0, 0) (L ^ j)
    simpa [S, T, Periods.square] using he
  have hS : S.card = (L ^ j) ^ 2 := by simp [S, SpinMeanProof.descendants_card]
  have hQ := CostTuples.square_card (0 : Site R R) hd
  have hinj : Set.InjOn T.proj S := Finset.card_image_iff.mp (by rw [him, hQ, hS])
  rw [cellAverage_eq 0 hd]
  unfold spinMeanHarmonic spinCellMean
  dsimp only
  change Z⁻¹ • ((S.card : ℝ)⁻¹ • ∑ x ∈ S, harmonic l (q (T.proj x) : Amb n)) = _
  rw [← Finset.sum_image (f := fun x => harmonic l (q x : Amb n)) hinj,
    him, hQ, hS, smul_smul, ← mul_inv, mul_comm Z]

/-- Transfer any scalar or vector cell moment from the level-zero marginal
to an arbitrary translated cell of the same comparison period. -/
theorem translate_cell_moment {n R ell : ℕ} [NeZero R] {E : Type*}
    [NormedAddCommGroup E] (hn : 0 < n) (β : ℝ) (F : Config (MobOffset ell) n → E)
    (hF : StronglyMeasurable F) (p : ℝ≥0∞) (o : Site R R) :
    eLpNorm (fun q => F (mobCellSpins o q)) p (torusLaw β R R n) =
      eLpNorm (fun q => F (mobCellSpins 0 q)) p (torusLaw β R R n) := by
  have hT := MobRadialBounds.torusLaw_translate hn β o
  have he : (fun q => F (mobCellSpins o q)) =
      (fun q => F (mobCellSpins 0 q)) ∘ (fun q : Config (Site R R) n =>
        q ∘ Equiv.addLeft o) := by
    funext q
    congr 1
    funext d
    simp [mobCellSpins, mobSite]
  have hm : AEStronglyMeasurable (fun q => F (mobCellSpins 0 q))
      ((torusLaw β R R n).map (fun q => q ∘ Equiv.addLeft o)) :=
    (hF.comp_measurable (MassLocalDirection.continuous_cell 0).measurable).aestronglyMeasurable
  rw [he, ← eLpNorm_map_measure hm hT.measurable.aemeasurable, hT.map_eq]

theorem dyadic_mean {n L j t : ℕ} [NeZero L] [NeZero t]
    (hn : 3 ≤ n) (l : ℕ) {K : StepRules} {β : ℝ} {b B : ℕ → ℝ}
    {Ag : ℕ → ℝ} {p : ℝ≥0} (hp : 1 ≤ p) {C C₁ : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hb : 0 < b j)
    (hB0 : B 0 = β) (hZ : 0 < spinAmplitude n 1 β (B j))
    (H : Amb n → Tensor n l)
    (hH : Continuous H) (he : ∀ e : Sph n, H e = harmonic l e)
    {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖H z - H w‖ ≤ A * ‖z - w‖) :
    let s := towerSide L t j
    let X := rectChain s s
    X.IsCompatible K.grid j → (∀ k < j, (K.grid k).IsRegular Ag ∧ 0 < b k) →
    SpinMeanAxes (n := n) K L l 0 j β b B p C X →
    SpinMeanAxes (n := n) K L 1 0 j β b B p C₁ X →
    SpinLpLe (X.locHistoryLaw (n := n) K.grid b β j) p
      (fun q => ‖spinMeanHarmonic l 0 (L ^ j) (spinAmplitude n l (B 0) (B j))
        X 0 none (q 0)‖ - 1) (C * spinNoise (b j) ^ 2) →
    let R := s 0
    let U := cellAverage (ell := L ^ j) l (spinAmplitude n l β (B j))
    let μ := torusLaw β R R n
    eLpNorm (fun q => ‖U (mobCellSpins 0 q)‖ - 1) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (C * spinNoise (b j) ^ 2) ∧
    eLpNorm (fun q => U (mobCellSpins 0 q) - H (meanDir q (square 0 (L ^ j))))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal ((C + 2 * A * C₁) * spinNoise (b j)) := by
  dsimp only
  intro hc hr ham ham₁ hlen
  let s := towerSide L t j
  let X := rectChain s s
  let μ := X.locHistoryLaw (n := n) K.grid b β j
  let U := cellAverage (ell := L ^ j) (n := n) l (spinAmplitude n l β (B j))
  let V (q : Config (Site (s 0) (s 0)) n) := H (meanDir q (square 0 (L ^ j)))
  have hd : L ^ j ≤ s 0 := by
    simp only [s, towerSide, Nat.sub_zero]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos t)
  have hu (q : Config (Site (s 0) (s 0)) n) :
      spinMeanHarmonic l 0 (L ^ j) (spinAmplitude n l (B 0) (B j)) X 0 none q =
        U (mobCellSpins 0 q) := by
    rw [hB0]
    exact spinMean_zero_eq l _ q
  have hmar := Tools.history_level_measurePreserving (β := β) hn hc hr (0 : Fin (j+1))
  change MeasurePreserving (fun q : X.LocHistory j n => q 0) μ
    (X.locMarginal K.grid b β 0) at hmar
  rw [MobMeanProof.locMarginal_zero_rect (by omega : 0 < n)] at hmar
  have hU := (continuous_cellAverage (by omega : 2 ≤ n) l
    (spinAmplitude n l β (B j))).comp
      (MassLocalDirection.continuous_cell (ℓ := L ^ j) (n := n) (0 : Site (s 0) (s 0)))
  have hV : Measurable V := hH.measurable.comp (MassLocalDirection.measurable_mean _)
  have hnorm : Measurable (fun q : Config (Site (s 0) (s 0)) n =>
      ‖U (mobCellSpins 0 q)‖ - 1) := hU.norm.measurable.sub measurable_const
  constructor
  · have h := hlen.2
    change eLpNorm (fun q : X.LocHistory j n =>
      ‖spinMeanHarmonic l 0 (L ^ j) (spinAmplitude n l (B 0) (B j))
        X 0 none (q 0)‖ - 1) _ μ ≤ _ at h
    have heq : (fun q : X.LocHistory j n =>
        ‖spinMeanHarmonic l 0 (L ^ j) (spinAmplitude n l (B 0) (B j))
          X 0 none (q 0)‖ - 1) = fun q => ‖U (mobCellSpins 0 (q 0))‖ - 1 :=
      funext fun q => congrArg (fun v => ‖v‖ - 1) (hu (q 0))
    rw [heq] at h
    change eLpNorm (fun q => ‖U (mobCellSpins 0 q)‖ - 1) _ (torusLaw β (s 0) (s 0) n) ≤ _
    exact (eLpNorm_comp_measurePreserving hnorm.aestronglyMeasurable hmar).symm.trans_le h
  · let E (q : X.LocHistory j n) := q (Fin.last j) ((X.per j).proj 0)
    have hm := (ham 0 none).1
    let M (k : ℕ) := SpinLpLe (X.locHistoryLaw (n := n) K.grid b β k) p
      ((fun q => spinMeanHarmonic l 0 (L ^ j) (spinAmplitude n l (B 0) (B k))
        X 0 none (q 0)) - (fun q => harmonic l (q (Fin.last k) ((X.per k).proj 0))))
        (C * spinNoise (b k))
    change M (0 + j) at hm
    rw [Nat.zero_add] at hm
    dsimp only [M] at hm
    have hu' : (fun q : X.LocHistory j n =>
        spinMeanHarmonic l 0 (L ^ j) (spinAmplitude n l (B 0) (B j))
          X 0 none (q 0)) = fun q => U (mobCellSpins 0 (q 0)) := funext fun q => hu (q 0)
    rw [hu'] at hm
    have hv := MassMeanChord.observed_chord (NeZero.pos L) hd
      (by rwa [hB0]) ham₁ (0 : Lattice)
    dsimp only at hv
    have hcorner : (X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * (0 : Lattice) i) = 0 := by
      rw [show (fun i : Fin 2 => ((L ^ j : ℕ) : ℤ) * (0 : Lattice) i) = 0 by
        funext i; simp, map_zero]
    rw [hcorner] at hv
    have hE : Measurable E := (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hbridge : SpinLpLe μ p (fun q => harmonic l (E q) - V (q 0))
        (A * (2 * (C₁ * spinNoise (b j)))) := by
      have hvs := hv.smul A
      rw [abs_of_nonneg hA] at hvs
      apply hvs.of_pointwise
      · exact (((measurable_harmonic l).comp (continuous_subtype_val.measurable.comp hE)).sub
          (hV.comp (measurable_pi_apply _))).stronglyMeasurable
      · intro q
        change ‖harmonic l (E q : Amb n) - H (meanDir (q 0) (square 0 (L ^ j)))‖ ≤
          ‖A • (meanDir (q 0) (square 0 (L ^ j)) - (E q : Amb n))‖
        rw [← he (E q), norm_smul, Real.norm_eq_abs, abs_of_nonneg hA]
        exact (hlip (E q) (meanDir (q 0) (square 0 (L ^ j))) (by simp)
          (by unfold meanDir; rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one)).trans_eq
            (by rw [norm_sub_rev])
    have hsum := hm.add hp hbridge (by unfold spinNoise; positivity)
      (by unfold spinNoise; positivity)
    have hs : (fun q : X.LocHistory j n => U (mobCellSpins 0 (q 0)) - V (q 0)) =
        (fun q => U (mobCellSpins 0 (q 0))) - (fun q => harmonic l (E q)) +
          (fun q => harmonic l (E q) - V (q 0)) := by
      funext q
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    change eLpNorm (fun q => U (mobCellSpins 0 q) - V q) _ (torusLaw β (s 0) (s 0) n) ≤ _
    apply (eLpNorm_comp_measurePreserving
      ((hU.measurable.sub hV).aestronglyMeasurable) hmar).symm.trans_le
    change eLpNorm (fun q : X.LocHistory j n => U (mobCellSpins 0 (q 0)) - V (q 0)) _ μ ≤ _
    rw [hs]
    exact hsum.2.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))

end

end SigmaModel.PointHeatCells
