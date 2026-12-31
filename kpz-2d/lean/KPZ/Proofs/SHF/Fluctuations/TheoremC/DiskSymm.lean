module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskTest
public import KPZ.Proofs.SHF.LimitProps.Pathwise
import KPZ.Proofs.SHF.KernelLimit.All
import KPZ.Proofs.SHF.LimitProps.Law
import KPZ.Proofs.SHF.Units.Law
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Maps.MapNoise

/-!
# Theorem C(e): the two ends have the same law

Source: `paper-shf/sections/06-fluctuations.tex:178`: "For the two ends, the law of the kernels
`𝒵_{0,T}(x,y)` is invariant under the exchange of `x` and `y`, by the reversal of time and a
translation. By Lemma 2.3(b) and monotone limits, `Z^θ_{0,1}(B_d × ℝ²)` and `Z^θ_{0,1}(ℝ² × B_d)`
have the same law."

Lean route: pathwise, `𝒵_{0,T}(ℝ² × B_r)` is the mass of `B_r × ℝ²` for the kernel of the noise
reversed in time and translated by `T` (`rightDisk_eq`); that noise is a white noise, so the two
masses have the same law (`Units.sameFddLaw_kernelFlow`); Lemma 2.3(b) for the two integrable
tests and the uniqueness of limits in law (`LimitProps.sameFddLaw_of_fddTendsto`) give the same
for a reference limit point (`map_leftDisk_eq`), and no monotone limits are needed.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.PartEProof

open LimitProps

/-- The image noises of a white noise under measure-preserving maps of space-time (a copy of
the private `LimitProps.isWhiteNoise_map`). -/
theorem isWhiteNoise_map' {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {S : ℝ × Plane → ℝ × Plane}
    (hS : Measurable S) (hmap : (spaceTimeMeasure ⊤).map S = spaceTimeMeasure ⊤) :
    IsWhiteNoise ⊤ (mapNoise (l' := ⊤) S 1 ξ) P := by
  refine (mapNoise_isWhiteNoise ⊤ ⊤ S 1 hS one_ne_zero ?_ Ω P ξ hξ).1
  rw [hmap, one_pow, inv_one, ENNReal.ofReal_one, one_smul]

section Equation

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The noise reversed in time and translated by `T`. -/
noncomputable abbrev flipNoise (T : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) : NoiseSpace ⊤ → Ω → ℝ :=
  shiftNoise' (-T) 0 (reverseNoise ξ)

theorem isWhiteNoise_flipNoise {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (T : ℝ) :
    IsWhiteNoise ⊤ (flipNoise T ξ) P := by
  obtain ⟨hm, hmap⟩ := (spaceTimeMaps ⊤ (by simp)).2.1
  have hξ' := isWhiteNoise_map' hξ hm hmap
  obtain ⟨hm', hmap'⟩ := (spaceTimeMaps ⊤ (by simp)).1 (-(-T)) (fun _ => -0) measurable_const
  exact isWhiteNoise_map' hξ' hm' hmap'

/-- **Pathwise exchange of the ends**: `𝒵_{0,T}(ℝ² × B_r)` is the mass of `B_r × ℝ²` for the
flipped noise. -/
theorem rightDisk_eq (hd : 0 < d) (hv : 0 ≤ v) (ξ : NoiseSpace ⊤ → Ω → ℝ) {T : ℝ} (hT : 0 < T)
    (r : ℝ) (ω : Ω) :
    kernelFlow η d v ξ 0 T ω (rightDisk r) =
      kernelFlow η d v (flipNoise T ξ) 0 T ω (leftDisk r) := by
  have h1 := kernelFlow_translate η hd hv (reverseNoise ξ) (-T) 0 0 T ω
  have h2 := kernelFlow_reverse η hd hv ξ (show -T < 0 by linarith) ω
  rw [← h1]
  simp only [translate, zero_add, add_neg_cancel, sub_zero]
  rw [← h2]
  simp only [reverse, neg_zero, neg_neg]
  rw [Measure.map_apply (by fun_prop) (measurableSet_leftDisk r),
    Measure.map_apply measurable_swap (by exact measurableSet_leftDisk r)]
  congr 1
  ext z
  simp [leftDisk, rightDisk]

/-- At every strength, the masses of `B_r × ℝ²` and of `ℝ² × B_r` have the same law. -/
theorem sameFddLaw_disks (hd : 0 < d) (hv : 0 ≤ v) {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 0 < T) (r : ℝ) :
    SameFddLaw P (fun (_ : Unit) ω => (kernelFlow η d v ξ 0 T ω (leftDisk r)).toReal)
      P (fun (_ : Unit) ω => (kernelFlow η d v ξ 0 T ω (rightDisk r)).toReal) := by
  have h := Units.sameFddLaw_kernelFlow η hd hv hξ (isWhiteNoise_flipNoise hξ T)
    (fun _ : Unit => (0 : ℝ)) (fun _ => T) (fun _ => (leftDisk r).indicator 1)
    (fun _ => (stronglyMeasurable_one.indicator (measurableSet_leftDisk r)))
  simp only [integral_indicator_one (measurableSet_leftDisk r), measureReal_def] at h
  simpa only [rightDisk_eq η hd hv ξ hT r] using h

end Equation

theorem testValue_leftTest' {Ω : Type*} (Z : Flow Ω) {T : ℝ} (hT : 0 < T) (r : ℝ) :
    integrableTestValue Z (leftTest hT r) = fun ω => (Z 0 T ω (leftDisk r)).toReal :=
  funext (testValue_leftTest Z hT r)

theorem testValue_rightTest' {Ω : Type*} (Z : Flow Ω) {T : ℝ} (hT : 0 < T) (r : ℝ) :
    integrableTestValue Z (rightTest hT r) = fun ω => (Z 0 T ω (rightDisk r)).toReal :=
  funext (testValue_rightTest Z hT r)

/-- **The two ends have the same law, for a reference limit point.** -/
theorem map_leftDisk_eq {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (h : Transfer.RefSeqLimit η v N P Z₀) {T : ℝ} (hT : 0 < T) (r : ℝ) :
    P.map (fun ω => (Z₀ 0 T ω (leftDisk r)).toReal) =
      P.map (fun ω => (Z₀ 0 T ω (rightDisk r)).toReal) := by
  have hpt := kernelLimit_partTests η v h.1 h.2.1 N Ω P Z₀ h.2.2.1 h.2.2.2
  have hs := sameFddLaw_of_fddTendsto (P := N.P)
    (X := fun k (_ : Unit) => integrableTestValue
      (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (leftTest hT r))
    (X' := fun k (_ : Unit) => integrableTestValue
      (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (rightTest hT r))
    (Y := fun _ => integrableTestValue Z₀ (leftTest hT r))
    (Y' := fun _ => integrableTestValue Z₀ (rightTest hT r))
    (fun n _ => hpt n fun _ => leftTest hT r) (fun n _ => hpt n fun _ => rightTest hT r)
    (fun k => by
      simp only [testValue_leftTest', testValue_rightTest']
      exact sameFddLaw_disks η (Real.exp_pos _) (h.1 k).le (N.white k).toIsWhiteNoise hT r)
  have h1 := hs 1 fun _ => ()
  simp only [testValue_leftTest', testValue_rightTest'] at h1
  have hm : ∀ S : Set (Plane × Plane), MeasurableSet S →
      Measurable fun ω (_ : Fin 1) => (Z₀ 0 T ω S).toReal := fun S hS =>
    measurable_pi_iff.2 fun _ => measurable_flow_disk h.2.2.1 0 T hS
  have h2 := congrArg (Measure.map fun f : Fin 1 → ℝ => f 0) h1
  rwa [Measure.map_map (measurable_pi_apply 0) (hm _ (measurableSet_leftDisk r)),
    Measure.map_map (measurable_pi_apply 0) (hm _ (measurableSet_rightDisk r))] at h2

end KPZ.SHF.PartEProof
