module

public import KPZ.Proofs.Sec09b.Partition.Observables
import KPZ.Proofs.Sec09b.Partition.DoubleDensity
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Sec08.Cuts.Bridge

/-!
# The partition cut identity

The choice of cut density in Step 2 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

public theorem lintegral_cutWeight {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v s : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 < v) (hs : 4 ≤ s)
    (k : ℕ) (hk : 1 ≤ k) :
    let t : ℝ := (↑(k + 1) : ℝ) * s
    (∫⁻ p, ENNReal.ofReal (Real.exp ((∑ j : Fin (k + 1), segmentIncr s j.val p ^ 2) / (4 * s) -
      k * Real.log 2 + twoEndedHeight η d v ξ 0 t 0 0 p.1 -
      (∑ j : Fin (k + 1), segmentHeight η d v ξ s j.val p)))
      ∂heightSampledLaw η d v P ξ t) = 1 := by
  dsimp only
  let r := partitionTimes s k
  let t : ℝ := (↑(k + 1) : ℝ) * s
  have hr0 : r 0 = 0 := partitionTimes_zero s k
  have hrt : r (Fin.last (k + 1)) = t := rfl
  have hspos : 0 < s := by linarith
  have hmono : StrictMono r := partitionTimes_strictMono hspos k
  have ht : 2 ≤ t := by
    have H : 1 ≤ (↑(k + 1) : ℝ) := by exact_mod_cast Nat.succ_pos k
    dsimp [t]
    nlinarith only [H, hs, mul_nonneg (sub_nonneg.mpr H) hspos.le]
  have hstep (j : Fin (k + 1)) : r j.castSucc + 2 ≤ r j.succ := by
    linarith only [partitionTimes_step s j, hs]
  let q : Ω → (Fin k → Plane) → ℝ≥0∞ :=
    fun _ z => ENNReal.ofReal (bridgeCutDensity (fun j => 2 * r j) 0 0 z)
  have hqm : Measurable[(cutSigma ξ r).prod inferInstance] (Function.uncurry q) :=
    ((CutsProof.measurable_bridgeCutDensity (fun j => 2 * r j) 0 0).ennreal_ofReal.comp
      measurable_snd)
  have hq : ∀ᵐ ω ∂P, (∫⁻ z, q ω z) = 1 :=
    Eventually.of_forall fun _ => doubled_cutDensity_normalized k hspos
  have H := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ k hk r hstep 0 0).2.1
    q hqm hq Set.univ MeasurableSet.univ
  simp only [Set.univ_prod_univ, Measure.restrict_univ, hr0, hrt, zero_add, measure_univ] at H
  rw [← heightSampledLaw] at H
  have hcut := SampledIntervalProof.sampled_cut_positions (η := η)
    hd hv.le hξ.toIsWhiteNoise r hr0 hrt hmono ht
  rw [← H]
  apply lintegral_congr_ae
  filter_upwards [hcut] with p hp
  let z : Fin k → Plane := fun i => p.2 (r i.castSucc.succ)
  have hz (i : Fin (k + 2)) : cutPositions 0 0 z i = p.2 (r i) := hp i
  have hi (j : Fin (k + 1)) : ‖p.2 (r j.succ) - p.2 (r j.castSucc)‖ = segmentIncr s j.val p := by
    simp only [r, partitionTimes, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, segmentIncr]
  have hF (j : Fin (k + 1)) :
      twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1 =
        segmentHeight η d v ξ s j.val p := by
    simp only [r, partitionTimes, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, segmentHeight]
  have hdensity := doubled_cutDensity hspos z
  simp only [hz, hi] at hdensity
  simp only [hF]
  rw [show q p.1 (fun i => p.2 (r i.castSucc.succ)) = _ from rfl, hdensity,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have ht' : (↑(k + 1) : ℝ) * s = t := rfl
  rw [ht']
  congr 2
  ring

end KPZ.Partition
