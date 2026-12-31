module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Sec08.Cuts.Weight
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Disintegration with the retained noise

Average the removed weights and split the bridge at the cut positions, as in
the proof of Lemma 8.7.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CutsProof

open Foundations.Additivity Foundations.Measurability Foundations.Regional

variable {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
  (η : Mollifier) {d v : ℝ} {k : ℕ} (r : Fin (k + 2) → ℝ)

@[expose] public noncomputable def pieceDensity (x y : Plane) (ω : Ω)
    (z : Fin k → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (bridgeCutDensity r x y z) * ∏ j : Fin (k + 1),
    ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
      (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω))

omit [IsProbabilityMeasure P] in
public theorem cutSigma_le (hξ : IsWhiteNoise l ξ P) : cutSigma ξ r ≤ mΩ := noiseSigma_le hξ

private theorem pieceMass_eq (j : Fin (k + 1)) (a b : Plane) (ω : Ω) :
    twoEndedMass η d v ξ (r j.castSucc) (r j.succ) a b ω =
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (pieceTimes r j) X ω) ∂bridge (r j.castSucc) (r j.succ) a b := by
  unfold twoEndedMass mass
  rw [Kernel.const_apply, lintegral_dirac]
  rw [show Icc (r j.castSucc + 1) (r j.succ - 1) ∩ Icc (r j.castSucc) (r j.succ) =
    pieceTimes r j from inter_eq_left.2 (pieceTimes_subset_piece r j)]

omit [IsProbabilityMeasure P] in
private theorem measurable_weight_bounded (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ activeTimes r) :
    Measurable fun p : Ω × Path => ENNReal.ofReal (weight η d v ξ J p.2 p.1) := by
  have hf : volume J < ⊤ := (measure_mono hsub).trans_lt measure_Icc_lt_top
  have hc : Continuous (pathProfile η d v l J) :=
    (Foundations.pathProfile η d v l hd hv hl J hJ hf).2.1
  have hm : Measurable fun p : Ω × Path => ξ (pathProfile η d v l J p.2) p.1 :=
    hξ.measurable_uncurry.comp ((hc.measurable.comp measurable_snd).prodMk measurable_fst)
  unfold weight
  exact ENNReal.measurable_ofReal.comp (hm.sub_const _).exp

/-- Conditional cut density: the explicit version is measurable jointly in retained noise and positions. -/
public theorem regional_pieceDensity (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (x y : Plane) :
    ∃ G : Ω × (Fin k → Plane) → ℝ≥0∞,
      Measurable[(cutSigma ξ r).prod inferInstance] G ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Fin k → Plane)),
        G (ω, z) = pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hmono := (strictMono_times r hr).monotone
  have hA (j : Fin (k + 1)) : volume (pieceTimes r j) < ⊤ := measure_Icc_lt_top
  choose W hW hWe using fun j : Fin (k + 1) =>
    regional_weight η hξ hd hv hl (J := pieceTimes r j) measurableSet_Icc (hA j)
  let a (j : Fin (k + 1)) (z : Fin k → Plane) := cutPositions x y z j.castSucc
  let b (j : Fin (k + 1)) (z : Fin k → Plane) := cutPositions x y z j.succ
  let M (j : Fin (k + 1)) (p : Ω × (Fin k → Plane)) :=
    ∫⁻ X, W j (X, p.1) ∂bridge (r j.castSucc) (r j.succ) (a j p.2) (b j p.2)
  have hWreg (j : Fin (k + 1)) :
      Measurable[(cutSigma ξ r).prod inferInstance] fun p : Ω × Path => W j (p.2, p.1) := by
    have hm : noiseSigma ξ (pieceTimes r j ×ˢ univ) ≤ cutSigma ξ r :=
      noiseSigma_mono fun p hp => ⟨mem_iUnion.2 ⟨j, hp.1⟩, hp.2⟩
    let : MeasurableSpace Ω := cutSigma ξ r
    exact ((hW j).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)) le_rfl).comp
      measurable_swap
  have hWamb (j : Fin (k + 1)) : Measurable fun p : Ω × Path => W j (p.2, p.1) :=
    (hWreg j).mono (sup_le_sup (MeasurableSpace.comap_mono (cutSigma_le r hξ)) le_rfl) le_rfl
  have hM : ∀ j, Measurable[(cutSigma ξ r).prod inferInstance] (M j) := by
    intro j
    let : MeasurableSpace Ω := cutSigma ξ r
    let κ : Kernel (Ω × (Fin k → Plane)) Path :=
      (bridgeKernel (r j.castSucc) (r j.succ)).comap (fun p => (a j p.2, b j p.2))
        (((measurable_cutPositions x y _).prodMk (measurable_cutPositions x y _)).comp measurable_snd)
    have hm : Measurable fun p : (Ω × (Fin k → Plane)) × Path => W j (p.2, p.1.1) :=
      (hWreg j).comp (measurable_fst.fst.prodMk measurable_snd)
    simpa only [M, κ, Kernel.comap_apply, bridgeKernel_apply] using
      hm.lintegral_kernel_prod_right' (κ := κ)
  have hMa (j : Fin (k + 1)) : Measurable (M j) :=
    (hM j).mono (sup_le_sup (MeasurableSpace.comap_mono (cutSigma_le r hξ)) le_rfl) le_rfl
  have hC (j : Fin (k + 1)) := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ _ _ (hr j)
  have hev (j : Fin (k + 1)) (z : Fin k → Plane) :
      ∀ᵐ ω ∂P, M j (ω, z) = ENNReal.ofReal (Real.exp
        (twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) (a j z) (b j z) ω)) := by
    have hm := measurableSet_eq_fun (hWamb j)
      (measurable_weight_bounded η r hξ hd hv hl measurableSet_Icc (pieceTimes_subset r hmono j))
    have hac : ∀ᵐ ω ∂P, ∀ᵐ X ∂bridge (r j.castSucc) (r j.succ) (a j z) (b j z),
        W j (X, ω) = ENNReal.ofReal (weight η d v ξ (pieceTimes r j) X ω) := by
      exact (Measure.ae_ae_comm hm).2 (Eventually.of_forall (hWe j))
    filter_upwards [hac, (hC j).1] with ω hω hω'
    exact (lintegral_congr_ae hω).trans ((pieceMass_eq η r j _ _ ω).symm.trans (hω' _ _))
  have hHeight (j : Fin (k + 1)) :
      Measurable fun p : Ω × (Fin k → Plane) =>
        twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) (a j p.2) (b j p.2) p.1 := by
    have hm : Measurable (Function.uncurry (fun (z : Plane × Plane) (ω : Ω) =>
        twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) z.1 z.2 ω)) :=
      measurable_uncurry_of_continuous_of_measurable ((hC j).2.2.2) (fun z => (hC j).2.1 z.1 z.2)
    have hab : Measurable fun z => (a j z, b j z) :=
      (measurable_cutPositions x y j.castSucc).prodMk (measurable_cutPositions x y j.succ)
    exact hm.comp ((hab.comp measurable_snd).prodMk measurable_fst)
  have hE (j : Fin (k + 1)) :
      ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Fin k → Plane)), M j (ω, z) =
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
          (a j z) (b j z) ω)) := by
    have hm : MeasurableSet {p : Ω × (Fin k → Plane) | M j p =
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
          (a j p.2) (b j p.2) p.1))} :=
      measurableSet_eq_fun (hMa j)
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hHeight j)))
    exact (Measure.ae_ae_comm hm).2 (Eventually.of_forall (hev j))
  refine ⟨fun p => ENNReal.ofReal (bridgeCutDensity r x y p.2) * ∏ j, M j p, ?_, ?_⟩
  · let : MeasurableSpace Ω := cutSigma ξ r
    exact (ENNReal.measurable_ofReal.comp ((measurable_bridgeCutDensity r x y).comp
      measurable_snd)).mul (Finset.measurable_prod _ fun j _ => hM j)
  · filter_upwards [ae_all_iff.2 hE] with ω hω
    filter_upwards [ae_all_iff.2 hω] with z hz
    unfold pieceDensity
    rw [show (∏ j, M j (ω, z)) = _ from Finset.prod_congr rfl fun j _ => hz j]

/-- The quenched bridge integral on the retained times with any measurable test of its cuts. -/
public theorem retained_cut_integral (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (x y : Plane) :
    ∀ᵐ ω ∂P, ∀ φ : (Fin k → Plane) → ℝ≥0∞, Measurable φ →
      (∫⁻ X, ENNReal.ofReal (weight η d v ξ (retainedTimes r) X ω) *
        φ (fun i => X (r i.castSucc.succ)) ∂bridge (r 0) (r (Fin.last (k + 1))) x y) =
      ∫⁻ z, pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z * φ z := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hr' := strictMono_times r hr
  let μ := bridge (r 0) (r (Fin.last (k + 1))) x y
  let W (j : Fin (k + 1)) (p : Ω × Path) :=
    ENNReal.ofReal (weight η d v ξ (pieceTimes r j) p.2 p.1)
  have hW (j : Fin (k + 1)) : Measurable (W j) :=
    measurable_weight_bounded η r hξ hd hv hl measurableSet_Icc (pieceTimes_subset r hr'.monotone j)
  have hR := measurable_weight_bounded η r hξ hd hv hl (measurable_retainedTimes r)
    (retainedTimes_subset r hr'.monotone)
  have hWP : Measurable fun p => ∏ j, W j p := Finset.measurable_prod _ fun j _ => hW j
  have hset : MeasurableSet {p : Ω × Path |
      ENNReal.ofReal (weight η d v ξ (retainedTimes r) p.2 p.1) = ∏ j, W j p} :=
    measurableSet_eq_fun hR hWP
  have ha : ∀ᵐ ω ∂P, ∀ᵐ X ∂μ, ENNReal.ofReal (weight η d v ξ (retainedTimes r) X ω) =
      ∏ j, W j (ω, X) :=
    (Measure.ae_ae_comm hset).2 (Eventually.of_forall
      (weight_iUnion_ae η hξ hd hv hl (pieceTimes r) (fun _ => measurableSet_Icc)
        (fun _ => measure_Icc_lt_top) (pairwise_pieceTimes r hr'.monotone)))
  have hb (j : Fin (k + 1)) := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ _ _ (hr j)).1
  filter_upwards [ha, ae_all_iff.2 hb] with ω hω hω' φ hφ
  calc
    _ = ∫⁻ X, (∏ j : Fin (k + 1), W j (ω, Path.clamp (r j.castSucc) (r j.succ) X)) *
          φ (fun i => X (r i.castSucc.succ)) ∂μ := by
      refine lintegral_congr_ae (hω.mono fun X hX => ?_)
      dsimp only
      rw [hX]
      congr 1
      exact Finset.prod_congr rfl fun j _ =>
        congrArg ENNReal.ofReal (weight_clamp η (ξ := ξ) (pieceTimes_subset_piece r j) X ω).symm
    _ = _ := by
      rw [bridge_cut_integral_density r hr' x y (fun j X => W j (ω, X))
        (fun j => (hW j).comp measurable_prodMk_left) φ hφ]
      refine lintegral_congr fun z => ?_
      unfold pieceDensity
      congr 2
      exact Finset.prod_congr rfl fun j _ =>
        (pieceMass_eq η r j _ _ ω).symm.trans (hω' j _ _)

/-- The weighted law of the cuts gives the same integral on retained-noise tests before and
after removing the complementary times. -/
public theorem cut_test_remove (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (x y : Plane) {φ : Ω × (Fin k → Plane) → ℝ≥0∞}
    (hφ : Measurable[(cutSigma ξ r).prod inferInstance] φ) :
    (∫⁻ ω, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (activeTimes r) X ω) *
      φ (ω, fun i => X (r i.castSucc.succ)) ∂bridge (r 0) (r (Fin.last (k + 1))) x y ∂P) =
      ∫⁻ ω, (∫⁻ z : Fin k → Plane, pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z * φ (ω, z)) ∂P := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hr' := strictMono_times r hr
  let μ := bridge (r 0) (r (Fin.last (k + 1))) x y
  have hφamb : Measurable φ :=
    hφ.mono (sup_le_sup (MeasurableSpace.comap_mono (cutSigma_le r hξ)) le_rfl) le_rfl
  have hφpath : Measurable fun p : Ω × Path => φ (p.1, fun i => p.2 (r i.castSucc.succ)) :=
    hφamb.comp (measurable_fst.prodMk ((measurable_cutValues r).comp measurable_snd))
  have hA := (measurable_weight_bounded η r hξ hd hv hl measurableSet_Icc
    (Subset.rfl : activeTimes r ⊆ activeTimes r)).mul hφpath
  have hR := (measurable_weight_bounded η r hξ hd hv hl (measurable_retainedTimes r)
    (retainedTimes_subset r hr'.monotone)).mul hφpath
  calc
    _ = ∫⁻ X, ∫⁻ ω, ENNReal.ofReal (weight η d v ξ (activeTimes r) X ω) *
          φ (ω, fun i => X (r i.castSucc.succ)) ∂P ∂μ :=
      lintegral_lintegral_swap hA.aemeasurable
    _ = ∫⁻ X, ∫⁻ ω, ENNReal.ofReal (weight η d v ξ (retainedTimes r) X ω) *
          φ (ω, fun i => X (r i.castSucc.succ)) ∂P ∂μ := by
      refine lintegral_congr fun X => ?_
      rw [activeTimes_eq_union r hr'.monotone]
      refine lintegral_weight_remove η hξ hd hv hdl (measurable_retainedTimes r) (measurable_removedTimes r)
        ((measure_mono (retainedTimes_subset r hr'.monotone)).trans_lt measure_Icc_lt_top)
        ((measure_mono sdiff_subset).trans_lt measure_Icc_lt_top) disjoint_sdiff_right X ?_
      let : MeasurableSpace Ω := cutSigma ξ r
      exact hφ.comp measurable_prodMk_right
    _ = ∫⁻ ω, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (retainedTimes r) X ω) *
          φ (ω, fun i => X (r i.castSucc.succ)) ∂μ ∂P :=
      (lintegral_lintegral_swap hR.aemeasurable).symm
    _ = _ := lintegral_congr_ae ((retained_cut_integral η r hξ hd hv hdl hr x y).mono
      fun ω hω => hω _ (hφamb.comp measurable_prodMk_left))

end KPZ.CutsProof
