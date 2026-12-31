module

public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Sec08.Cuts.Disintegration
import KPZ.Proofs.Sec08.Cuts.Join
import KPZ.Proofs.Sec08.Cuts.Sampled
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Lemma 8.7, cuts and joins

The identities and the join bound in Lemma 8.7, with the identification of the mass after
successive removals in the proof of Lemma 8.7.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open CutsProof

private theorem pieceDensity_eq_exp {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) (d v : ℝ) {k : ℕ} (r : Fin (k + 2) → ℝ)
    (x y : Plane) (ω : Ω) (z : Fin k → Plane) :
    pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z =
      ENNReal.ofReal (bridgeCutDensity r x y z) * ENNReal.ofReal (Real.exp
        (∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
          (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω)) := by
  rw [pieceDensity, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

private theorem div_mul_exp_neg (a b : ℝ≥0∞) (u : ℝ) :
    a / b * ENNReal.ofReal (Real.exp (-u)) = a / (b * ENNReal.ofReal (Real.exp u)) := by
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'),
    mul_assoc]

private theorem sampled_cut_test {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}
    (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (x y : Plane) {G : Ω × (Fin k → Plane) → ℝ≥0∞}
    (hG : Measurable[(cutSigma ξ r).prod inferInstance] G)
    (hGe : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Fin k → Plane)),
      G (ω, z) = pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z)
    (q : Ω → (Fin k → Plane) → ℝ≥0∞)
    (hq : Measurable[(cutSigma ξ r).prod inferInstance] (Function.uncurry q))
    (hq₁ : ∀ᵐ ω ∂P, (∫⁻ z, q ω z) = 1)
    (B : Set Ω) (hB : MeasurableSet[cutSigma ξ r] B) :
    (∫⁻ p in B ×ˢ univ,
        q p.1 (fun i => p.2 (r i.castSucc.succ)) /
          ENNReal.ofReal (bridgeCutDensity r x y (fun i => p.2 (r i.castSucc.succ))) *
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) x y p.1 -
          (∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
            (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1)))
      ∂sampledLaw η d v P ξ (activeTimes r) (r 0) (r (Fin.last (k + 1)))
        (Kernel.const Ω (Measure.dirac (x, y)))) = P B := by
  let s := r 0
  let t := r (Fin.last (k + 1))
  let μ := bridge s t x y
  let F := twoEndedHeight η d v ξ s t x y
  let Z (X : Path) (i : Fin k) := X (r i.castSucc.succ)
  let L (p : Ω × Path) := ∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
    (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1
  let w (p : Ω × Path) := ENNReal.ofReal (weight η d v ξ (activeTimes r) p.2 p.1)
  let U (p : Ω × Path) := q p.1 (Z p.2) / ENNReal.ofReal (bridgeCutDensity r x y (Z p.2))
  let S : Set (Ω × Path) := B ×ˢ univ
  let T (p : Ω × Path) := S.indicator (fun p => U p * ENNReal.ofReal (Real.exp (-L p))) p
  let φ (p : Ω × (Fin k → Plane)) := (B ×ˢ univ).indicator (fun p => q p.1 p.2 / G p) p
  let Q := sampledLaw η d v P ξ (activeTimes r) s t (Kernel.const Ω (Measure.dirac (x, y)))
  have hr' := strictMono_times r hr
  have hst : s + 2 ≤ t := (hr 0).trans (hr'.monotone (Fin.le_last _))
  have hcut := cutSigma_le r hξ
  have hS : MeasurableSet S := (hcut B hB).prod MeasurableSet.univ
  have hφ : Measurable[(cutSigma ξ r).prod inferInstance] φ := by
    let : MeasurableSpace Ω := cutSigma ξ r
    exact (hq.div hG).indicator (hB.prod MeasurableSet.univ)
  have hL : Measurable L := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hC := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ _ _ (hr j)
    have hm : Measurable (Function.uncurry fun (z : Plane × Plane) (ω : Ω) =>
        twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) z.1 z.2 ω) :=
      measurable_uncurry_of_continuous_of_measurable hC.2.2.2 (fun z => hC.2.1 z.1 z.2)
    have he (u : ℝ) : Measurable fun p : Ω × Path => p.2 u :=
      (ContinuousMap.measurable_eval u).comp measurable_snd
    exact hm.comp (((he _).prodMk (he _)).prodMk measurable_fst)
  have hU : Measurable U := by
    have hz : Measurable Z := measurable_cutValues r
    have hq' : Measurable (Function.uncurry q) :=
      hq.mono (sup_le_sup (MeasurableSpace.comap_mono hcut) le_rfl) le_rfl
    exact (hq'.comp (measurable_fst.prodMk (hz.comp measurable_snd))).div
      (ENNReal.measurable_ofReal.comp ((measurable_bridgeCutDensity r x y).comp
        (hz.comp measurable_snd)))
  have hT : Measurable T := (hU.mul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hL.neg))).indicator hS
  have hTA : ∀ᵐ ω ∂P, ∀ᵐ X ∂μ, T (ω, X) = φ (ω, Z X) := by
    filter_upwards [hGe] with ω hω
    have hZ : ∀ᵐ X ∂μ, G (ω, Z X) = pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω (Z X) :=
      ae_of_ae_map (measurable_cutValues r).aemeasurable
        ((cutValues_absolutelyContinuous r hr' x y).ae_le hω)
    filter_upwards [hZ, ae_cutPositions r hr' x y] with X hX he
    have hL' : L (ω, X) = ∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
        (cutPositions x y (Z X) j.castSucc) (cutPositions x y (Z X) j.succ) ω := by
      exact Finset.sum_congr rfl fun j _ => by rw [he _, he _]
    by_cases h : ω ∈ B
    · simp only [T, φ, S, mem_prod, h, mem_univ, and_self, indicator_of_mem, hX, U]
      rw [pieceDensity_eq_exp, ← hL', div_mul_exp_neg]
    · simp only [T, φ, S, mem_prod, h, false_and, not_false_eq_true, indicator_of_notMem]
  change (∫⁻ p in S, U p * ENNReal.ofReal (Real.exp (F p.1 - L p)) ∂Q) = _
  rw [← lintegral_indicator hS]
  calc
    _ = ∫⁻ p, ENNReal.ofReal (Real.exp (F p.1)) * T p ∂Q := by
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ S
      · simp only [T, indicator_of_mem hp, sub_eq_add_neg, Real.exp_add]
        have hn : 0 ≤ Real.exp (F p.1) := (Real.exp_pos _).le
        rw [ENNReal.ofReal_mul hn]
        ac_rfl
      · simp only [T, indicator_of_notMem hp, mul_zero]
    _ = ∫⁻ ω, ∫⁻ X, w (ω, X) * T (ω, X) ∂μ ∂P :=
      lintegral_sampled_cancel η r hξ hd hv hdl hst x y hT
    _ = ∫⁻ ω, ∫⁻ X, w (ω, X) * φ (ω, Z X) ∂μ ∂P :=
      lintegral_congr_ae (hTA.mono fun ω hω =>
        lintegral_congr_ae (hω.mono fun X hX => congrArg (w (ω, X) * ·) hX))
    _ = ∫⁻ ω, (∫⁻ z : Fin k → Plane, pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z *
          φ (ω, z)) ∂P :=
      cut_test_remove η r hξ hd hv hdl hr x y hφ
    _ = ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hq₁, hGe] with ω hn hω
      by_cases h : ω ∈ B
      · rw [indicator_of_mem h, ← hn]
        refine lintegral_congr_ae (hω.mono fun z hz => ?_)
        have hqpos := bridgeCutDensity_pos r hr' x y z
        have h0 : pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z ≠ 0 := by
          rw [pieceDensity_eq_exp]
          exact mul_ne_zero (ENNReal.ofReal_pos.2 hqpos).ne'
            (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
        have ht : pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z ≠ ⊤ := by
          rw [pieceDensity_eq_exp]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        simp only [φ, mem_prod, h, mem_univ, and_self, indicator_of_mem, hz]
        exact ENNReal.mul_div_cancel h0 ht
      · simp only [φ, mem_prod, h, false_and, not_false_eq_true, indicator_of_notMem, mul_zero,
          lintegral_zero]
    _ = P B := lintegral_indicator_one (hcut B hB)

/-- Lemma 8.7, the cut identities and the simultaneous join bound. -/
public theorem cutsJoins_partIdentity : CutsJoins.partIdentity.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ k _ r hr x y
  dsimp only
  let s := r 0
  let t := r (Fin.last (k + 1))
  let μ := bridge s t x y
  let F := twoEndedHeight η d v ξ s t x y
  let ν := Kernel.const Ω (Measure.dirac (x, y))
  let M := twoEndedMass η d v ξ s t x y
  have hwhite := hξ.toIsWhiteNoise
  have hr' := strictMono_times r hr
  have hst : s + 2 ≤ t := (hr 0).trans (hr'.monotone (Fin.le_last _))
  have hcut := cutSigma_le r hwhite
  have hC := Foundations.twoEndedConvex η d v l hd hv.le hdl Ω P ξ hwhite s t hst
  obtain ⟨G, hG, hGe⟩ := regional_pieceDensity η r hwhite hd hv.le hdl hr x y
  let g (ω : Ω) := ∫⁻ z : Fin k → Plane, G (ω, z)
  have hg : Measurable[cutSigma ξ r] g := by
    let : MeasurableSpace Ω := cutSigma ξ r
    exact hG.lintegral_prod_right'
  have hg' : Measurable g := hg.mono hcut le_rfl
  have he : cutMass η d v ξ r x y =ᵐ[P] g :=
    hGe.mono fun ω hω => (lintegral_congr_ae hω).symm
  have hconditional (B : Set Ω) (hB : MeasurableSet[cutSigma ξ r] B) :
      (∫⁻ ω in B, ENNReal.ofReal (Real.exp (F ω)) ∂P) = ∫⁻ ω in B, g ω ∂P := by
    let φ (p : Ω × (Fin k → Plane)) := B.indicator (fun _ => (1 : ℝ≥0∞)) p.1
    have hφ : Measurable[(cutSigma ξ r).prod inferInstance] φ := by
      let : MeasurableSpace Ω := cutSigma ξ r
      exact (measurable_one.indicator hB).comp measurable_fst
    rw [← lintegral_indicator (hcut B hB), ← lintegral_indicator (hcut B hB)]
    calc
      _ = ∫⁻ ω, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (activeTimes r) X ω) *
          φ (ω, fun i => X (r i.castSucc.succ)) ∂μ ∂P := by
        refine lintegral_congr_ae (hC.1.mono fun ω hω => ?_)
        have hM : M ω = ∫⁻ X, ENNReal.ofReal (weight η d v ξ (activeTimes r) X ω) ∂μ :=
          mass_const_bridge η r (activeTimes_subset r) x y ω
        by_cases h : ω ∈ B
        · simp only [φ, h, indicator_of_mem, mul_one]
          rw [← hM]
          exact (hω x y).symm
        · simp only [φ, indicator_of_notMem h, mul_zero, lintegral_zero]
      _ = ∫⁻ ω, (∫⁻ z : Fin k → Plane, pieceDensity (ξ := ξ) η (d := d) (v := v) r x y ω z *
          φ (ω, z)) ∂P := cut_test_remove η r hwhite hd hv.le hdl hr x y hφ
      _ = _ := by
        refine lintegral_congr_ae (he.mono fun ω hω => ?_)
        by_cases h : ω ∈ B
        · simp only [φ, indicator_of_mem h, mul_one]
          exact hω
        · simp only [φ, indicator_of_notMem h, mul_zero, lintegral_zero]
  refine ⟨⟨g, hg, he, hconditional⟩, ?_, ?_, ?_⟩
  · intro q hq hq₁ B hB
    exact sampled_cut_test η hwhite hd hv.le hdl r hr x y hG hGe q hq hq₁ B hB
  · let J := activeTimes r \ ⋃ i : Fin k, Icc (r i.castSucc.succ - 1) (r i.castSucc.succ + 1)
    have hJ : MeasurableSet J := measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => measurableSet_Icc)
    have hfJ : volume J < ⊤ :=
      (measure_mono (sdiff_subset : J ⊆ activeTimes r)).trans_lt measure_Icc_lt_top
    have hfR : volume (retainedTimes r) < ⊤ :=
      (measure_mono (retainedTimes_subset r hr'.monotone)).trans_lt measure_Icc_lt_top
    filter_upwards [retained_cut_integral η r hwhite hd hv.le hdl hr x y] with ω hω
    change mass η d v ξ J s t ν ω = _
    rw [mass_const_bridge η r (J := J) (sdiff_subset.trans (activeTimes_subset r))]
    have hW (X : Path) : weight η d v ξ J X ω = weight η d v ξ (retainedTimes r) X ω :=
      Foundations.Additivity.weight_eq_of_ae η hd hv.le ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
        hJ (measurable_retainedTimes r) hfJ hfR (retainedTimes_ae_eq_removal r hr'.monotone).symm X ω
    calc
      _ = ∫⁻ X, ENNReal.ofReal (weight η d v ξ (retainedTimes r) X ω) ∂μ :=
        lintegral_congr fun X => congrArg ENNReal.ofReal (hW X)
      _ = _ := by
        simpa only [Pi.one_apply, mul_one, μ, s, t, pieceDensity, cutMass] using hω 1 measurable_one
  · have hmean := (Foundations.massMeanOne η d v l hd hv.le hdl Ω P ξ hwhite
      (activeTimes r) measurableSet_Icc s t (by linarith only [hst]) (Measure.dirac (x, y))
      inferInstance).2
    have hgfin : (∫⁻ ω, g ω ∂P) ≠ ⊤ := by
      have hh := hconditional univ MeasurableSet.univ
      rw [Measure.restrict_univ] at hh
      rw [← hh, ← lintegral_congr_ae (hC.1.mono fun ω hω => hω x y)]
      exact hmean.trans_ne ENNReal.one_ne_top
    filter_upwards [he, ae_lt_top hg' hgfin] with ω hw hw' xs
    have hf : cutMass η d v ξ r x y ω ≠ ⊤ := hw.trans_ne hw'.ne
    have hjoin := log_cutMass_lower η hwhite hd hv.le hdl r hr x y ω hf xs
    linarith only [hjoin]

end KPZ
