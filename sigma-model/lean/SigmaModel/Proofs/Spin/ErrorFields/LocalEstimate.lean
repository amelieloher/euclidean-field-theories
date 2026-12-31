module

public import SigmaModel.Proofs.Spin.ErrorFields.LocalTransfer
public import SigmaModel.Proofs.Spin.ErrorFields.PotentialBudget

/-! Combining the local derivative and field moments, L3557–L3591. -/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds SpinContraction SpinGrouped Bg
open scoped ENNReal NNReal RealInnerProductSpace

open Classical in
theorem local_estimate {L r n l k : ℕ} [NeZero L] {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinPredictionData n l g b k) (β : ℝ) (X : TorusChain) (m : ℕ) (x : Lattice)
    (p : ℝ≥0) (hp : 1 ≤ p) (M A E Cpoint : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hCpoint : 0 ≤ Cpoint) (hn : 3 ≤ n) (hl : 1 ≤ l) (Ag : ℕ → ℝ)
    (hX : X.IsCompatible g (k+m+1))
    (hr : ∀ i < k+m+1, (g i).IsRegular Ag ∧ 0 < b i) :
    let i := k+m
    let T := X.per i
    let T' := X.per (i+1)
    let o := ancestor g k x m
    let μ := X.spinJoint (n := n) g b β i
    let S := spinPredWindow g b k m x
    ∀ (chart : LocalChart (L := L) (r := r) (n := n) (l := l)
      (G := X.Grp i) (G' := X.Grp (i+1)) S),
    chart.grid = g i → chart.T = T → chart.T' = T' → chart.o = o →
    chart.aux.b = b i → chart.source.test = D.test m x →
    ∀ (C : ProjectionConstants) (R Q A₁ : ℝ), 0 ≤ R → 0 ≤ Q → 0 ≤ A₁ →
      chart.source.rowBound = Q → chart.source.valueBound = A →
      (∀ y, chart.source.weight y ≤ spinDecay (euclNorm (y.1-o))) →
      Set.InjOn T.proj S → Function.Injective chart.inputSite →
      Function.Injective chart.outerSite →
      (∀ y, chart.source.weight y ≤ spinDecay
        (((spinAux L r).per 0).dist (chart.inputSite y) (inputLabel chart.grid chart.o chart.o))) →
      (∀ y, spinDecay (((spinAux L r).per 0).dist y (inputLabel chart.grid chart.o chart.o)) ≤
        C.radial*spinDecay (T.dist (chart.outerSite y) (T.proj o))) →
      0 < chart.aux.σ → spinNoise chart.aux.b*(2*chart.aux.σ^20) ≤ 1/2 →
      (∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ chart.source.rowMass →
        |inner ℝ (fderiv ℝ (SpinLinearBounds.selectedHarmonic l) v u) (harmonic l e)| ≤
          C.harmonic*‖v-e‖*‖u‖) →
      (∀ (e : Sph n) (z : (spinAux L r).Grp 0 × Fin n → ℝ) (y : (spinAux L r).Grp 0),
        ‖(spinChartReadAmbient e (spinNoise chart.aux.b) chart.aux.σ z y : Amb n)-e‖ ≤
          C.chord*spinNoise chart.aux.b*∑ j : Fin n, |z (y,j)|) →
      (∀ (e : Sph n) (z v : (spinAux L r).Grp 0 × Fin n → ℝ) (y : (spinAux L r).Grp 0),
        let q := spinChartReadAmbient e (spinNoise chart.aux.b) chart.aux.σ z
        let d := fderiv ℝ (fun z =>
          (spinChartReadAmbient e (spinNoise chart.aux.b) chart.aux.σ z y : Amb n)) z v
        inner ℝ (q y : Amb n) d = 0 ∧
          ‖d‖ ≤ C.velocity*|spinNoise chart.aux.b| * ‖LiftFlatScore.siteVector y v‖) →
      chart.covariance.PosDef →
      (∀ i, ∑ j, Real.exp (C.rate*((spinAux L r).per 0).dist i.1 j.1) *
        |chart.covariance i j| ≤ C.covariance) →
      (∀ d ≥ 0, (1+d)^10 ≤ C.polynomial*Real.exp (C.rate*d)) →
      ∀ S₀ K : ℝ, 0 ≤ K → K ≤ 1/2 →
      (∀ v, spinGood chart.b' 3 (spinRestrict chart.T' chart.outWindow v) →
        let W := chart.aux.potential chart.grid (chart.output v)
        ContDiff ℝ 2 W ∧ (∀ z i, |coordDeriv i W z| ≤ S₀) ∧
        ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ S₀) →
      (∀ i, ∑ j, |spinInverseEnvelope chart.covariance (fun _ => S₀) (fun _ _ => S₀) i j| ≤ K) →
      (∀ y, K ≤ spinNoise chart.aux.b*spinDecay (T.dist (chart.outerSite y) (T.proj o))) →
      SpinLpLe μ p (chart.majorant C) C.moment →
      (∑ y : S, |chart.source.row y| *(1+euclNorm (y.1-o))^2 ≤ R) →
      (∀ y : S, SpinLpLe μ p (fun q => (q.1 (T.proj y.1) : Amb n)-chart.pole q.2)
        (A₁*spinNoise (b i)*(1+euclNorm (y.1-o))^2)) →
      ∀ (Qpred : Config (X.Grp (i+1)) n → Tensor n l)
        (err : (Fin l → Fin n) → Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
      StronglyMeasurable chart.field →
      (∀ j, SpinLpLe μ p (err j) (E*(b i)^(-M))) →
      (∀ V j, SpinWeakDivergence (X.locBelow g b β i V) (fun q y => chart.field (q,V) y j)
        (fun q => chart.source.test (ambientConfig (spinRestrict T S q)) j-Qpred V j-err j (q,V))) →
      (∀ q V y j, (y ∉ (spinWindow o (6*spinRadius 1 (b i))).image T.proj →
        chart.field (q,V) y j=0) ∧
        ‖chart.field (q,V) y j‖ ≤ Cpoint*spinNoise (b i)^2*spinDecay (T.dist y (T.proj o))) →
      SpinLpLe (X.locMarginal g b β (i+1)) p
        (fun V => ∫ q, D.defect X m x q V ∂X.locBelow g b β i V) (A*(b i)^(-M)) →
      let Cproj := C.velocity*Real.sqrt n*
        (C.velocity*C.polynomial*C.covariance*C.radial*C.moment +
          Fintype.card (Fin l → Fin n)*(2*C.covariance*C.velocity*A))
      let Cgrad := 1+C.harmonic*Q*A₁*R
      SpinLocalErrors D β X m x p M
        (max (max Cpoint (max Cproj Cgrad)) (Fintype.card (Fin l → Fin n)*(2*E+A))) := by
  classical
  intro i T T' o μ S chart hg hT hT' ho hb ht C R Q A₁ hR hQ hA₁ hQeq hAeq
    hw hinj hin hout hwa hgeo hσ hsmall hproj hch hv hP hrow hpoly S₀ K hK hKs
    hpot hN hKdec hmaj hmass hchord Qpred err hfield herr hweak hpoint hmean Cproj Cgrad
  let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (i+1)) :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hX hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : ProbabilityTheory.IsMarkovKernel (LocHistoryProof.bayesKernel (n := n) X g b β i) :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag (by omega) hr i (by omega)
  let : IsProbabilityMeasure μ := by
    dsimp [μ]
    rw [← (joint_swap (β := β) hn hX hr).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hbi : 0 < b i := (hr i (by omega)).2
  have hnoise : 0 ≤ spinNoise (b i) := (noise_pos hbi).le
  have hgeo' : ∀ y, spinDecay (((spinAux L r).per 0).dist y
      (inputLabel chart.grid chart.o chart.o)) ≤
      C.radial*spinDecay (chart.T.dist (chart.outerSite y) (chart.T.proj chart.o)) := by
    simpa only [hT,ho] using hgeo
  have hKdec' : ∀ y, K ≤ spinNoise chart.aux.b*
      spinDecay (chart.T.dist (chart.outerSite y) (chart.T.proj chart.o)) := by
    simpa only [hT,ho] using hKdec
  have hpfield := projected_field_moment chart C hn hl μ p hp
    (by rw [hb]; exact hnoise) hσ hsmall hin hout hwa hgeo' hproj hch hv
    hP hrow hpoly S₀ K hK hKs hpot hN hKdec' hmaj hfield
  have hcont : Continuous chart.pole := by
    simp only [show chart.pole = fun v => v (T'.proj ((g i).index o)) from
      funext fun v => by rw [pole_eq,hT',hg,ho]]
    fun_prop
  have hgrad := gradient_moment chart.source T o chart.pole hcont hn hl
    (by rw [hb]; exact hnoise) μ p hp hinj hw C.harmonic A₁ R C.harmonic_nonneg hA₁ hR
    hproj hmass (by simpa only [hb] using hchord)
  have hf (V : Config (X.Grp (i+1)) n) : Integrable (D.eval T m x) (X.locBelow g b β i V) := by
    rw [← LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr i
      (by omega) V]
    have hc := continuous_config chart.source.smooth
    have hF : Continuous (D.eval T m x) := by
      unfold SpinPredictionData.eval
      rw [← ht]
      exact hc.comp (continuous_pi fun _ => continuous_apply _)
    apply Integrable.mono' (integrable_const A) hF.measurable.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      rw [← hAeq]
      unfold SpinPredictionData.eval
      rw [← ht]
      exact chart.source.value (spinRestrict T S q)
  let Cfield := max Cpoint (max Cproj Cgrad)
  refine assemble_local_errors D β X m x p hp M A E Cfield hA hE
    (hCpoint.trans (le_max_left _ _)) hn Ag hX hr chart.field Qpred err
    hfield hf herr (by simpa only [ht,SpinPredictionData.eval] using hweak) hmean ?_
  intro y
  let w := spinDecay (T.dist y (T.proj o))
  have hw₀ : 0 ≤ w := decay_nonneg (Tools.dist_nonneg T _ _)
  refine ⟨fun q V j => ⟨(hpoint q V y j).1,(hpoint q V y j).2.trans ?_⟩,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _)) hw₀
  · have hh := hpfield y
    simp only [hAeq,hb,hT,ho] at hh
    simp only [pole_eq,hT',hg,ho] at hh
    exact ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left Cproj Cgrad).trans (le_max_right Cpoint _))
        (pow_nonneg hnoise _)) hw₀))⟩
  · have hh := hgrad y
    simp only [hQeq,hb] at hh
    simp only [ht,pole_eq,hT',hg,ho] at hh
    exact ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right Cproj Cgrad).trans (le_max_right Cpoint _)) hnoise) hw₀))⟩

end SigmaModel.SpinErrorFieldsBounds
