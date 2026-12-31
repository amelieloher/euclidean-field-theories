module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Statements.Foundations.Noise
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec08.RemovalChange.Freezing

/-!
# Step 5 of the proof of Lemma 6.2 of the SHF paper: the law of `G_{1/2,T}(x̄,x̄)`

Source: `paper-shf/sections/06-fluctuations.tex:147`: "The field `G_{1/2,T}` is continuous in its
ends and independent of the noise during `[0,1/2]`, and its law at a point `(x,x)` does not depend
on `x`. So `G_{1/2,T}(x̄,x̄)` has the law of `G_{T-1/2}`."

`high_law`: for `X` measurable for the noise during `[0,1/2]`,
`P[θ < G_{1/2,T}(X,X)] = P[θ < G_{0,T-1/2}(0,0)]`. The two-ended mass on `[1/2,T]` is a function
`g` of the ends and of the noise during `[3/2,T-1]` for every (random) law of ends
(`Foundations.locality`); the independent replacement `Removal.lintegral_diagonal`, and the
invariance of the law of the field (`Foundations.twoEndedInvariance`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

/-- The noises before and after `u` are independent (a copy of the private
`LimitProps.indep_past_future`). -/
theorem indep_before_after {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (u : ℝ) :
    Indep (noiseSigma ξ (Iic u ×ˢ univ)) (noiseSigma ξ (Ici u ×ˢ univ)) P := by
  have hnull : spaceTimeMeasure ⊤ (Iic u ×ˢ (univ : Set Plane) ∩ Ici u ×ˢ univ) = 0 := by
    refine measure_mono_null (t := ({u} : Set ℝ) ×ˢ (univ : Set Plane)) ?_ ?_
    · rintro p ⟨⟨h₁, -⟩, h₂, -⟩
      exact ⟨le_antisymm h₁ h₂, trivial⟩
    · refine nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 Measure.restrict_le_self _).trans_eq ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  let S : Bool → Set (ℝ × Plane) := fun b => if b then Iic u ×ˢ univ else Ici u ×ˢ univ
  have hS : Pairwise fun i j => spaceTimeMeasure ⊤ (S i ∩ S j) = 0 := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · simpa only [S, Bool.false_eq_true, ite_false, ite_true, inter_comm] using hnull
    · simpa only [S, Bool.false_eq_true, ite_false, ite_true] using hnull
    · exact absurd rfl hij
  have h := (Foundations.noiseIndependence ⊤ Ω P ξ hξ S hS).indep (i := true) (j := false)
    (by decide)
  simpa only [S, ite_true, Bool.false_eq_true, ite_false] using h

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- **The law of `G_{1/2,T}` at a point that is a function of the noise during `[0,1/2]`.** -/
theorem high_law (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ}
    (hT : 3 ≤ T) {X : Ω → Plane} (hX : Measurable[noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)] X)
    (θ : ℝ) :
    P {ω | θ < twoEndedHeight η d v ξ (1 / 2) T (X ω) (X ω) ω} =
      P {ω | θ < twoEndedHeight η d v ξ 0 (T - 1 / 2) 0 0 ω} := by
  have hwn := hξ.toIsWhiteNoise
  obtain ⟨g, hgm, hg⟩ := Foundations.locality η d v ⊤ hd hv le_top Ω P ξ hξ
    (Icc (1 / 2 + 1) (T - 1)) measurableSet_Icc (1 / 2) T (by linarith) (fun _ => univ)
    (fun _ => isClosed_univ)
  set R := {p : ℝ × Plane | p.1 ∈ Icc (1 / 2 + 1) (T - 1) ∩ Icc (1 / 2) T ∧
    ∃ b ∈ (fun _ : ℝ => (univ : Set Plane)) p.1, torusNorm ⊤ (p.2 - b) ≤ d / 8} with hR
  have hRsub : R ⊆ Ici 1 ×ˢ univ := fun p hp => ⟨by
    have := hp.1.1.1
    simp only [mem_Ici]
    linarith, trivial⟩
  have hH : noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ) ≤ ‹MeasurableSpace Ω› :=
    Foundations.Regional.noiseSigma_le hwn
  have hC : noiseSigma ξ R ≤ ‹MeasurableSpace Ω› := Foundations.Regional.noiseSigma_le hwn
  have hind : Indep (noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)) (noiseSigma ξ R) P := by
    have h := indep_before_after hwn 1
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h
      (Foundations.Regional.noiseSigma_mono (prod_mono (fun u hu => ?_) subset_rfl)))
      (Foundations.Regional.noiseSigma_mono hRsub)
    simp only [mem_Iic]
    linarith [hu.2]
  have hXm : Measurable X := hX.mono hH le_rfl
  have hconv := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hwn (1 / 2) T
    (by linarith)
  -- the two-ended mass at random and at fixed ends
  have hdiag : ∀ᵐ ω ∂P, twoEndedMass η d v ξ (1 / 2) T (X ω) (X ω) ω = g ((X ω, X ω), ω) := by
    have := hg (Kernel.deterministic (fun ω => (X ω, X ω)) (hXm.prodMk hXm)) inferInstance
    filter_upwards [this] with ω hω
    simp only [tubeMass, mem_univ, implies_true, ofPred_true, indicator_univ,
      Kernel.deterministic_apply, lintegral_dirac] at hω
    simp only [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    exact hω
  have hfix : ∀ x : Plane, ∀ᵐ ω ∂P, twoEndedMass η d v ξ (1 / 2) T x x ω = g ((x, x), ω) := by
    intro x
    have := hg (Kernel.const Ω (Measure.dirac (x, x))) inferInstance
    filter_upwards [this] with ω hω
    simp only [tubeMass, mem_univ, implies_true, ofPred_true, indicator_univ,
      Kernel.const_apply, lintegral_dirac] at hω
    simp only [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    exact hω
  have hiff : ∀ (θ h : ℝ), θ < h ↔ ENNReal.ofReal (Real.exp θ) < ENNReal.ofReal (Real.exp h) :=
    fun θ h => by
      rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos h), Real.exp_lt_exp]
  -- the event through `g`
  have hgsec : ∀ x : Plane, Measurable fun ω => g ((x, x), ω) := fun x =>
    (hgm.comp (f := fun ω : Ω => ((x, x), ω)) (measurable_const.prodMk measurable_id)).mono hC
      le_rfl
  have hfixset : ∀ x : Plane, P {ω | θ < twoEndedHeight η d v ξ (1 / 2) T x x ω} =
      P {ω | ENNReal.ofReal (Real.exp θ) < g ((x, x), ω)} := by
    intro x
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hfix x, hconv.1] with ω h1 h2
    show θ < twoEndedHeight η d v ξ (1 / 2) T x x ω ↔ ENNReal.ofReal (Real.exp θ) < g ((x, x), ω)
    rw [← h1, h2 x x, ← hiff]
  -- the invariance in law
  have hinvset : ∀ x : Plane, P {ω | θ < twoEndedHeight η d v ξ (1 / 2) T x x ω} =
      P {ω | θ < twoEndedHeight η d v ξ 0 (T - 1 / 2) 0 0 ω} := by
    intro x
    have hinv := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hwn x 0 (1 / 2) 1
      (fun _ => 0) (fun _ => T - 1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => by linarith)).1
    simp only [zero_add, smul_zero, add_zero, sub_add_cancel] at hinv
    have hm1 : Measurable fun ω (_ : Fin 1) => twoEndedHeight η d v ξ (1 / 2) T x x ω :=
      measurable_pi_iff.2 fun _ => hconv.2.1 x x
    have hm2 : Measurable fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 (T - 1 / 2) 0 0 ω :=
      measurable_pi_iff.2 fun _ => (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hwn 0
        (T - 1 / 2) (by linarith)).2.1 0 0
    have hset : MeasurableSet {u : Fin 1 → ℝ | θ < u 0} :=
      measurableSet_lt measurable_const (measurable_pi_apply 0)
    have := congrArg (fun μ : Measure (Fin 1 → ℝ) => μ {u | θ < u 0}) hinv
    simp only [Measure.map_apply hm1 hset, Measure.map_apply hm2 hset] at this
    exact this
  -- the independent replacement
  set S : Set (Ω × Ω) := {p | ENNReal.ofReal (Real.exp θ) < g ((X p.1, X p.1), p.2)} with hSdef
  have hmap : @Measurable (Ω × Ω) ((Plane × Plane) × Ω) ((noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)).prod (noiseSigma ξ R))
      ((inferInstance : MeasurableSpace (Plane × Plane)).prod (noiseSigma ξ R))
      (fun p => ((X p.1, X p.1), p.2)) := by
    let _ : MeasurableSpace (Ω × Ω) := (noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)).prod (noiseSigma ξ R)
    let _ : MeasurableSpace ((Plane × Plane) × Ω) :=
      (inferInstance : MeasurableSpace (Plane × Plane)).prod (noiseSigma ξ R)
    exact ((hX.comp measurable_fst).prodMk (hX.comp measurable_fst)).prodMk measurable_snd
  have hS : MeasurableSet[(noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)).prod (noiseSigma ξ R)] S := by
    let _ : MeasurableSpace (Ω × Ω) := (noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)).prod (noiseSigma ξ R)
    exact measurableSet_lt measurable_const (hgm.comp hmap)
  have hF : Measurable[(noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)).prod (noiseSigma ξ R)] (S.indicator (1 : Ω × Ω → ℝ≥0∞)) := by
    let _ : MeasurableSpace (Ω × Ω) := (noiseSigma ξ (Icc 0 (1 / 2) ×ˢ univ)).prod (noiseSigma ξ R)
    exact measurable_one.indicator hS
  have hdiag' := Removal.lintegral_diagonal hH hC hind hF
  have hmapA : @Measurable Ω ((Plane × Plane) × Ω) ‹_›
      ((inferInstance : MeasurableSpace (Plane × Plane)).prod (noiseSigma ξ R))
      (fun ω => ((X ω, X ω), ω)) := (hXm.prodMk hXm).prodMk (measurable_id'' hC)
  have hA : MeasurableSet {ω | ENNReal.ofReal (Real.exp θ) < g ((X ω, X ω), ω)} :=
    measurableSet_lt measurable_const (hgm.comp hmapA)
  calc P {ω | θ < twoEndedHeight η d v ξ (1 / 2) T (X ω) (X ω) ω}
      = P {ω | ENNReal.ofReal (Real.exp θ) < g ((X ω, X ω), ω)} := by
        refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
        filter_upwards [hdiag, hconv.1] with ω h1 h2
        show θ < twoEndedHeight η d v ξ (1 / 2) T (X ω) (X ω) ω ↔
          ENNReal.ofReal (Real.exp θ) < g ((X ω, X ω), ω)
        rw [← h1, h2, ← hiff]
    _ = ∫⁻ ω, S.indicator 1 (ω, ω) ∂P := by
        rw [← lintegral_indicator_one hA]
        rfl
    _ = ∫⁻ ω, ∫⁻ ω', S.indicator 1 (ω, ω') ∂P ∂P := hdiag'
    _ = ∫⁻ _ω, P {ω | θ < twoEndedHeight η d v ξ 0 (T - 1 / 2) 0 0 ω} ∂P := by
        refine lintegral_congr fun ω => ?_
        have hAx : MeasurableSet {ω' | ENNReal.ofReal (Real.exp θ) < g ((X ω, X ω), ω')} :=
          measurableSet_lt measurable_const (hgsec (X ω))
        rw [← hinvset (X ω), hfixset (X ω), ← lintegral_indicator_one hAx]
        rfl
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end KPZ.SHF.DiskMassProof
