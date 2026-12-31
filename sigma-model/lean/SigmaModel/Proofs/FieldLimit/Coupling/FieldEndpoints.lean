module

public import SigmaModel.Proofs.FieldLimit.Coupling.PairedTerminal
public import SigmaModel.Proofs.FieldLimit.Coupling.PairedProfiles
public import SigmaModel.Proofs.FieldLimit.Coupling.PastTail
import all SigmaModel.Proofs.FieldLimit.Coupling.PairedTerminal
import all SigmaModel.Proofs.FieldLimit.Coupling.ProfileMap

/-! # The microscopic endpoint comparisons with localized smooth tests,
L8192–L8203. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

variable {n R L J : ℕ} [NeZero R] [NeZero L]
  {Ω : Type} [MeasurableSpace Ω]

omit [NeZero R] in
theorem fieldSmooth_sub {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    {m : ℝ} (hm : 1 ≤ m) (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ)
    {f g : E2 → ℝ} (hf : Integrable f) (hg : Integrable g) (q : Config (Site R R) n) :
    fieldSmooth (L := L) ρ c S k m ζ h (f - g) q =
      fieldSmooth (L := L) ρ c S k m ζ h f q - fieldSmooth (L := L) ρ c S k m ζ h g q := by
  have hgi : Integrable ((-1 : ℝ) • g) := hg.const_mul (-1)
  rw [sub_eq_add_neg, show -g = (-1 : ℝ) • g by simp, fieldSmooth_add hζ hh hm hf hgi,
    fieldSmooth_smul hζ hh hm]
  simp [sub_eq_add_neg]

theorem scalar_eLpNorm_le_vector {P : Measure Ω} (F : Ω → Amb n) (hF : Measurable F)
    (j : Fin n) (p : ℝ≥0∞) :
    eLpNorm (fun o => F o j) p P ≤ eLpNorm F p P :=
  eLpNorm_mono_ae ((PiLp.continuous_apply 2 _ j).measurable.comp hF).aestronglyMeasurable
    (ae_of_all _ fun o => PiLp.norm_apply_le (F o) j)

/-- The distant-past start difference is the anchored zero-mass test, so the
anchored-value estimate bounds its scalar L² norm. -/
theorem field_start_estimate (P : Measure Ω) (μ : Measure (Config (Site R R) n))
    (q : Ω → Config (Site R R) n) (hq : MeasurePreserving q P μ)
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) {m : ℝ} (hm : 1 ≤ m)
    (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (C B : ℝ) (hC : 0 ≤ C)
    (hzero : ∀ f, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) 2 μ ≤
        ENNReal.ofReal C * eLpNorm f 1 volume)
    (f : E2 → ℝ) (t s : ℝ) (ht : 0 ≤ t) (hs : 1 ≤ s)
    (hf : Integrable (backwardProfile (s + t) f 0))
    (hg : Integrable (backwardProfile s ((∫ x, f x) • h) 0))
    (hker : Integrable (fun x => limitKernel h t f (-s, x)))
    (hmass : (∫ x, limitKernel h t f (-s, x)) = 0)
    (hbound : eLpNorm (fun x => limitKernel h t f (-s, x)) 1 volume ≤ ENNReal.ofReal B)
    (j : Fin n) :
    eLpNorm (fun o =>
      fieldSmooth (L := L) ρ c S k m ζ h (backwardProfile (s + t) f 0) (q o) j -
      fieldSmooth (L := L) ρ c S k m ζ h
        (backwardProfile s ((∫ x, f x) • h) 0) (q o) j) 2 P ≤ ENNReal.ofReal (C * B) := by
  let a := fun x => limitKernel h t f (-s, x)
  let Y := fieldSmooth (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  have hY : Continuous (Y a) := (fieldSmoothAmbient_smooth hζ hh hm hy a).continuous.comp
    (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
  have he (o : Ω) : Y a (q o) j =
      Y (backwardProfile (s + t) f 0) (q o) j -
        Y (backwardProfile s ((∫ x, f x) • h) 0) (q o) j := by
    dsimp only [Y]
    rw [show a = _ from (paired_backward_start h f ht hs).symm, fieldSmooth_sub hζ hh hm
      ρ c S k hf hg]
    rfl
  change eLpNorm (fun o => Y _ (q o) j - Y _ (q o) j) 2 P ≤ _
  simp_rw [← he]
  apply (scalar_eLpNorm_le_vector (Y a ∘ q) (hY.measurable.comp hq.measurable) j 2).trans
  rw [eLpNorm_comp_measurePreserving hY.measurable.aestronglyMeasurable hq,
    ENNReal.ofReal_mul hC]
  exact (hzero a hker hmass).trans (mul_le_mul' le_rfl hbound)

/-- The localized spin and smooth tests agree in L² to the value-approximation
error also after selecting a scalar coordinate at a stationary observation. -/
theorem field_endpoint_estimate (P : Measure Ω) (μ : Measure (Config (Site R R) n))
    (q : Ω → Config (Site R R) n) (hq : MeasurePreserving q P μ)
    (β r B : ℝ) (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) {m : ℝ} (hm : 1 ≤ m)
    (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (f : E2 → ℝ) (hf : Integrable f) (hfs : ∀ x, m < ‖x‖ → f x = 0)
    (C : ℝ) (he : eLpNorm (fun x => fieldSpinValue β r B (fieldLocalize ζ h m f) x -
      fieldSmooth (L := L) ρ c S k m ζ h f x) 2 μ ≤ ENNReal.ofReal C)
    (j : Fin n) :
    eLpNorm (fun o => fieldSpinValue β r B f (q o) j -
      fieldSmooth (L := L) ρ c S k m ζ h f (q o) j) 2 P ≤ ENNReal.ofReal C := by
  rw [fieldLocalize_eq_of_support hζ (by linarith) hfs] at he
  let Y := fieldSmooth (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  have hY : Continuous (Y f) := (fieldSmoothAmbient_smooth hζ hh hm hy f).continuous.comp
    (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
  let F := fun x => fieldSpinValue β r B f x - Y f x
  have hF : Continuous F := (continuous_fieldSpinValue β r B hf).sub hY
  change eLpNorm (fun o => F (q o) j) 2 P ≤ _
  apply (scalar_eLpNorm_le_vector (F ∘ q) (hF.measurable.comp hq.measurable) j 2).trans
  rw [eLpNorm_comp_measurePreserving hF.measurable.aestronglyMeasurable hq]
  exact he

omit [NeZero R] in
/-- The original spin field is linear in the scalar multiple of a profile. -/
theorem fieldSpinValue_smul (β r B a : ℝ) (h : E2 → ℝ) (q : Config (Site R R) n) :
    fieldSpinValue β r B (a • h) q = a • fieldSpinValue β r B h q := by
  unfold fieldSpinValue
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  exact integral_smul _ _

omit [NeZero R] in
/-- The smooth anchor is continuous as the same finite sum of smooth
cell directions that defines the scalar field tests. -/
theorem fieldMeanAnchor_continuous (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) {m : ℝ}
    (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) (hm : 1 ≤ m)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k)) :
    Continuous (fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h) := by
  obtain ⟨I, hI⟩ := finite_fieldWeight_support hζ hh hm
  unfold fieldMeanAnchor
  have hsum (q : Config (Site R R) n) : (∑' z : Lattice,
      fieldWeight m⁻¹ (fieldLocalize ζ h m h) z •
        fieldDirection (L := L) ρ c S k z q) =
      ∑ z ∈ I, fieldWeight m⁻¹ (fieldLocalize ζ h m h) z •
        fieldDirection (L := L) ρ c S k z q :=
    tsum_eq_sum (s := I) fun z hz => by rw [hI h z hz, zero_smul]
  simp_rw [hsum]
  apply continuous_finsetSum
  intro z _
  have hc : Continuous (fieldDirection (t := R) (w := R) (n := n) (L := L) ρ c S k z) :=
    hy.continuous.comp (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply _))
  exact hc.const_smul (fieldWeight m⁻¹ (fieldLocalize ζ h m h) z)

end SigmaModel.FieldCouplingProof
