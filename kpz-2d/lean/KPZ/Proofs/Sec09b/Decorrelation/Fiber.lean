module

public import KPZ.Proofs.Sec09b.Decorrelation.Translate
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import KPZ.Proofs.Common.Independence

/-!
# Covariance at fixed exterior noise

The conditional variables use the slab noise in the original disks and in
their translates (the proof of Lemma 9.23). The exceptional shifts belong to
the disks about the differences of centres in the proof of Lemma 9.23.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Decorrelation

open Foundations.NoiseGen

public noncomputable section

/-- The spatial region read by a local observable. -/
private def disks {K : ℕ} (R : ℝ) (c : Fin K → Plane) : Set Plane :=
  ⋃ k, Metric.closedBall (c k) R

/-- The disks of shifts that can cause an overlap. -/
@[expose] def overlapShifts {K : ℕ} (R : ℝ) (c : Fin K → Plane) : Set Plane :=
  ⋃ kl : Fin K × Fin K, Metric.closedBall (c kl.2 - c kl.1) (2 * R)

theorem measurableSet_overlapShifts {K : ℕ} (R : ℝ) (c : Fin K → Plane) :
    MeasurableSet (overlapShifts R c) :=
  MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet

theorem measurableSet_overlapShifts_prod {Ω : Type} [MeasurableSpace Ω] {K : ℕ}
    (R : ℝ) {c : Ω → Fin K → Plane} (hc : Measurable c) :
    MeasurableSet {p : Plane × Ω | p.1 ∈ overlapShifts R (c p.2)} := by
  have he : {p : Plane × Ω | p.1 ∈ overlapShifts R (c p.2)} =
      ⋃ kl : Fin K × Fin K, {p : Plane × Ω | dist p.1 (c p.2 kl.2 - c p.2 kl.1) ≤ 2 * R} := by
    ext p
    simp [overlapShifts, Metric.mem_closedBall]
  rw [he]
  refine MeasurableSet.iUnion fun kl => ?_
  exact measurableSet_le (measurable_fst.dist
    (((measurable_pi_apply kl.2).comp (hc.comp measurable_snd)).sub
      ((measurable_pi_apply kl.1).comp (hc.comp measurable_snd)))) measurable_const

theorem disk_volume_real (y : Plane) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure Plane).real (Metric.closedBall y R) = Real.pi * R ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

theorem overlapShifts_volume {K : ℕ} {R : ℝ} (hR : 0 ≤ R) (c : Fin K → Plane) :
    (volume : Measure Plane).real (overlapShifts R c) ≤ (K : ℝ) ^ 2 * (Real.pi * (2 * R) ^ 2) := by
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  simp only [disk_volume_real _ (by positivity : 0 ≤ 2 * R), Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, pow_two]

private theorem disjoint_disks_shift {K : ℕ} {R : ℝ} {c : Fin K → Plane} {x : Plane}
    (hx : x ∉ overlapShifts R c) : Disjoint (disks R c) ((· + x) ⁻¹' disks R c) := by
  refine disjoint_left.2 fun y hy hyx => hx ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  obtain ⟨l, hl⟩ := mem_iUnion.1 hyx
  refine mem_iUnion.2 ⟨(k, l), Metric.mem_closedBall.2 ?_⟩
  have he : x - (c l - c k) = (y + x - c l) - (y - c k) := by abel
  rw [dist_eq_norm, he]
  exact (norm_sub_le _ _).trans (by
    simp only [← dist_eq_norm]
    have h₁ := Metric.mem_closedBall.1 hk
    have h₂ := Metric.mem_closedBall.1 hl
    linarith)

private theorem measurable_frozen {Ω : Type} [MeasurableSpace Ω]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} {a b R : ℝ} {K : ℕ} {c : Config → Fin K → Plane}
    {g : Config → ℝ} (hg : Measurable g) (hc : DependsOnlyOffSlab a b c)
    (hloc : DependsLocallyOnSlab a b R c g) (e : Config)
    {T : Set (ℝ × Plane)} (hT : MeasurableSet T) (hTS : T ⊆ timeSlab a b)
    (L : NoiseSpace ⊤ → NoiseSpace ⊤)
    (hoff : ∀ h, SupportedIn h (timeSlab a b)ᶜ → L h = h)
    (hin : ∀ h, SupportedIn h (Icc a b ×ˢ disks R (c e)) → SupportedIn (L h) T) :
    Measurable[noiseSigma ξ T] (fun ω =>
      g (fun h => assemble (e, (split a b (noiseConfig ξ ω)).2) (L h))) := by
  let hS := measurable_timeSlab a b
  let orig (ω : Ω) : Config := fun h => assemble (e, (split a b (noiseConfig ξ ω)).2) (L h)
  let repl (ω : Ω) : Config := fun h => e (L h) + (ξ (restrictNoise T hT (L h)) ω - ξ 0 ω)
  have he (ω : Ω) : g (orig ω) = g (repl ω) := by
    have heo (h : NoiseSpace ⊤) (hh : SupportedIn h (timeSlab a b)ᶜ) : orig ω h = e h := by
      change e (L h) + (ξ (restrictNoise _ hS (L h)) ω - ξ 0 ω) = e h
      rw [hoff h hh, restrict_eq_zero hS hh disjoint_compl_right, sub_self, add_zero]
    have hce := hc (orig ω) e heo
    apply hloc (orig ω) (repl ω)
    intro h hh
    rcases hh with hh | hh
    · rw [heo h hh]
      change _ = e (L h) + (ξ (restrictNoise T hT (L h)) ω - ξ 0 ω)
      have hd : Disjoint T (timeSlab a b)ᶜ := disjoint_compl_right.mono_left hTS
      rw [hoff h hh, restrict_eq_zero hT hh hd, sub_self, add_zero]
    · have hhh : SupportedIn (L h) T := hin h (by simpa only [hce, disks] using hh)
      have hs : SupportedIn (L h) (timeSlab a b) :=
        hhh.mono fun _ hw hnot => hw (fun ht => hnot (hTS ht))
      change e (L h) + (ξ (restrictNoise _ hS (L h)) ω - ξ 0 ω) = repl ω h
      simp only [restrict_eq_self hS hs, repl, restrict_eq_self hT hhh]
  change Measurable[noiseSigma ξ T] (g ∘ orig)
  have hh : g ∘ orig = g ∘ repl := funext he
  rw [hh]
  let : MeasurableSpace Ω := noiseSigma ξ T
  apply hg.comp (Measurable.of_eval fun h => ?_)
  have hz : Measurable (ξ 0) := measurable_iff_comap_le.2 (le_iSup₂
    (f := fun h _ => MeasurableSpace.comap (ξ h) inferInstance) 0 (by
    filter_upwards [Lp.coeFn_zero ℝ 2 (spaceTimeMeasure ⊤)] with p hp _
    exact hp))
  have hi := (measurable_pi_apply (L h)).comp (measurable_clip_region (ξ := ξ) hT)
  exact measurable_const.add (hi.sub hz)

theorem frozen_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {a b R : ℝ} {K : ℕ} {c : Config → Fin K → Plane} {g : Config → ℝ}
    (hg : Measurable g) (hc : DependsOnlyOffSlab a b c) (hloc : DependsLocallyOnSlab a b R c g)
    (e : Config) (x : Plane) (hx : x ∉ overlapShifts R (c e))
    (he : translate a b x e = e) (ν : Measure Config) :
    let I := Prod.snd ∘ split a b ∘ noiseConfig ξ
    (fun ω => center ν g (e, I ω)) ⟂ᵢ[P] (fun ω => center ν g (e, translate a b x (I ω))) := by
  intro I
  let U := disks R (c e)
  let S := Icc a b ×ˢ U
  let T := Icc a b ×ˢ ((· + x) ⁻¹' U)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ =>
    Metric.isClosed_closedBall.measurableSet
  have hS : MeasurableSet S := measurableSet_Icc.prod hU
  have hT : MeasurableSet T := measurableSet_Icc.prod ((measurable_id.add_const x) hU)
  have hdis : Disjoint S T :=
    disjoint_left.2 fun _ hp hq => disjoint_left.1 (disjoint_disks_shift hx) hp.2 hq.2
  have h₁ : Measurable[noiseSigma ξ S] (fun ω => g (assemble (e, I ω))) :=
    measurable_frozen hg hc hloc e hS (prod_mono Subset.rfl (subset_univ _))
      id (fun _ _ => rfl) (fun _ h => h)
  have h₂ : Measurable[noiseSigma ξ T] (fun ω =>
      g (translate a b x (assemble (e, I ω)))) :=
    measurable_frozen hg hc hloc e hT (prod_mono Subset.rfl (subset_univ _))
      (shiftTest a b x) (fun _ => shiftTest_off x) (fun _ => shiftTest_support x)
  have hEq (ω : Ω) :
      translate a b x (assemble (e, I ω)) = assemble (e, translate a b x (I ω)) := by
    funext h
    exact congrArg (· + I ω (shiftTest a b x h)) (congrFun he h)
  simp_rw [hEq] at h₂
  exact indep_of_indep_of_le (KPZ.indep_noiseSigma_of_disjoint hξ hdis)
    (h₁.sub_const (∫ i, g (assemble (e, i)) ∂ν)).comap_le
    (h₂.sub_const (∫ i, g (assemble (e, i)) ∂ν)).comap_le

end

end KPZ.Decorrelation
