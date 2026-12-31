module

public import SigmaModel.Proofs.FieldLimit.Coupling.RangeInputs
public import SigmaModel.Proofs.FieldLimit.Coupling.FieldEndpoints
public import SigmaModel.Proofs.FieldLimit.Coupling.AnchorWindow
public import SigmaModel.Proofs.FieldLimit.Coupling.CostArithmetic
import all SigmaModel.Proofs.FieldLimit.Coupling.HeatTime
import all SigmaModel.Proofs.FieldLimit.Coupling.PairedTerminal

/-! # Uniform start and release costs for the microscopic observations,
L8192–L8203. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

variable {n R L : ℕ} [NeZero R] [NeZero L]
  {β r B c C : ℝ} {ρ : ℝ → ℝ} {ζ h : E2 → ℝ} {S : ℕ → ℝ} {T : ℝ}

theorem value_rate (H : FieldRangeBounds n L R β r B c ρ ζ h S T C) (hC : 0 ≤ C)
    (hm : 1 ≤ fieldSide L r B) {f : E2 → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ContDiff ℝ 10 f)
    (hfD : ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ D) :
    eLpNorm (fun q => fieldSpinValue β r B (fieldLocalize ζ h (fieldSide L r B) f) q -
      fieldSmooth (L := L) ρ c S (fieldLevel L r B) (fieldSide L r B) ζ h f q)
      2 (torusLaw β R R n) ≤ ENNReal.ofReal (2 * C * D / fieldSide L r B) := by
  have hfj : fieldJet 1 f ≤ ENNReal.ofReal (2 * D) := by
    simpa using fieldJet_le_of_pointwise (j := 1) hD (fun j hj => hfD j (by omega))
  apply (H.value f (hf.of_le (by norm_num)) (hfj.trans_lt ENNReal.ofReal_lt_top)).trans
  calc
    _ ≤ ENNReal.ofReal (C / fieldSide L r B) * ENNReal.ofReal (2 * D) :=
      mul_le_mul' le_rfl hfj
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The L¹ slice of the past kernel has the inverse square-root time rate. -/
theorem past_slice_l1 {f g : E2 → ℝ} {s Cp D : ℝ} (hs : 1 ≤ s)
    (hCp : 0 ≤ Cp)
    (hf : eLpNorm f 1 volume ≤ ENNReal.ofReal D)
    (hg : ENNReal.ofReal (Real.sqrt s) * eLpNorm g 1 volume +
      ENNReal.ofReal s * eLpNorm g 2 volume ≤ ENNReal.ofReal Cp * eLpNorm f 1 volume) :
    eLpNorm g 1 volume ≤ ENNReal.ofReal (Cp * D / Real.sqrt s) := by
  have h := (le_add_of_nonneg_right bot_le).trans hg
  have hb := h.trans (mul_le_mul' le_rfl hf)
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have heq : ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal (Cp * D / Real.sqrt s) =
      ENNReal.ofReal Cp * ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_mul hsqrt.le, ← ENNReal.ofReal_mul hCp]
    congr 1
    field_simp [hsqrt.ne']
  rw [← heq] at hb
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hsqrt).ne'
    ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm] using hb)

/-- The start estimate in the uniform field cost convention. -/
theorem uniform_start_estimate {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (q : Ω → Config (Site R R) n)
    (hq : MeasurePreserving q P (torusLaw β R R n))
    (H : FieldRangeBounds n L R β r B c ρ ζ h S T C) (hC : 0 ≤ C)
    (hm : 1 ≤ fieldSide L r B) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S (fieldLevel L r B)))
    (f : E2 → ℝ) (hf : Integrable f) (hhi : Integrable h) (t s Cp D : ℝ)
    (ht : 0 ≤ t) (hs : 1 ≤ s) (hCp : 0 ≤ Cp) (hD : 0 ≤ D)
    (hL1 : eLpNorm f 1 volume ≤ ENNReal.ofReal D)
    (hker : Integrable (fun x => limitKernel h t f (-s, x)))
    (hmass : (∫ x, limitKernel h t f (-s, x)) = 0)
    (hbound : ENNReal.ofReal (Real.sqrt s) *
        eLpNorm (fun x => limitKernel h t f (-s, x)) 1 volume +
      ENNReal.ofReal s * eLpNorm (fun x => limitKernel h t f (-s, x)) 2 volume ≤
        ENNReal.ofReal Cp * eLpNorm f 1 volume)
    (j : Fin n) :
    let m := fieldSide L r B
    let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S (fieldLevel L r B) m ζ h
    eLpNorm (fun o =>
      Y (backwardProfile (s + t) f 0) (ambient (q o)) j -
        Y (backwardProfile s ((∫ x, f x) • h) 0) (ambient (q o)) j)
      2 P ≤ ENNReal.ofReal (C * Cp * D * (1 + (Real.log 2)⁻¹) *
        Real.log (2 * m) / Real.sqrt s) := by
  let m := fieldSide L r B
  have hB := past_slice_l1 hs hCp hL1 hbound
  obtain ⟨_, _, Hheat⟩ := Bg.PlaneHeat.proof
  have hfi : Integrable (backwardProfile (s + t) f 0) :=
    ((Hheat f hf).2.1 _ (by linarith)).1
  have hgi : Integrable (backwardProfile s ((∫ x, f x) • h) 0) :=
    ((Hheat _ (hhi.const_mul _)).2.1 _ (by linarith)).1
  apply (field_start_estimate P _ q hq ρ c S _ hm ζ h hζ hh hy
    (C * Real.sqrt (Real.log (2 * m))) _ (by positivity) H.anchor f t s ht hs
    hfi hgi hker hmass hB j).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * ((1 + (Real.log 2)⁻¹) * Real.log (2 * m)) *
        (Cp * D / Real.sqrt s) := by
      gcongr
      exact sqrt_log_bound m hm
    _ = _ := by ring

/-- The release comparison for a field sample minus its mass-scaled anchor. -/
theorem uniform_end_estimate {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (q : ℝ≥0 → Ω → Config (Site R R) n)
    (H : FieldRangeBounds n L R β r B c ρ ζ h S T C) (hC : 0 ≤ C)
    (hβ : 0 < β) (hm : 1 ≤ fieldSide L r B) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S (fieldLevel L r B)))
    {J : ℕ} (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ)
    (hf : ∀ i, Integrable (f i)) (hh' : Integrable h)
    (s D : ℝ) (hs : 0 ≤ s) (hD : 0 ≤ D) (i : Fin J) (j : Fin n) (ht : 0 ≤ τ i)
    (hmap₁ : MeasurePreserving (q ((pointTime β r * (s + τ i)).toNNReal)) P
      (torusLaw β R R n))
    (hmap₂ : MeasurePreserving (q ((pointTime β r * s).toNNReal)) P (torusLaw β R R n))
    (hf₁ : ContDiff ℝ 10 (f i)) (hg₁ : ContDiff ℝ 10 ((∫ x, f i x) • h))
    (hfs : ∀ x, fieldSide L r B < ‖x‖ → f i x = 0)
    (hgs : ∀ x, fieldSide L r B < ‖x‖ → ((∫ y, f i y) • h) x = 0)
    (hfD : ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ D)
    (hgD : ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 *
      ‖iteratedFDeriv ℝ j ((∫ y, f i y) • h) x‖ ≤ D) :
    let θ := pointTime β r
    let m := fieldSide L r B
    let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S (fieldLevel L r B) m ζ h
    eLpNorm (fun o =>
      fieldSpinSamples β r B h f τ (fun u => q (u + (s * θ).toNNReal) o) (i, j) -
      (Y (f i) (ambient (q ((θ * (s + τ i)).toNNReal) o)) j -
        Y ((∫ x, f i x) • h) (ambient (q ((θ * s).toNNReal) o)) j)) 2 P ≤
      ENNReal.ofReal (4 * C * D / m) := by
  let θ := pointTime β r
  let m := fieldSide L r B
  let k := fieldLevel L r B
  let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  let g := (∫ x, f i x) • h
  let z₁ := fun o => fieldSpinValue β r B (f i) (q ((θ * (s + τ i)).toNNReal) o) j -
    Y (f i) (ambient (q ((θ * (s + τ i)).toNNReal) o)) j
  let z₂ := fun o => fieldSpinValue β r B g (q ((θ * s).toNNReal) o) j -
    Y g (ambient (q ((θ * s).toNNReal) o)) j
  have hv₁ := field_endpoint_estimate P _ _ hmap₁ β r B ρ c S k hm ζ h hζ hh hy
    (f i) (hf i) hfs _ (value_rate H hC hm hD hf₁ hfD) j
  have hv₂ := field_endpoint_estimate P _ _ hmap₂ β r B ρ c S k hm ζ h hζ hh hy
    g (hh'.const_mul _) hgs _ (value_rate H hC hm hD hg₁ hgD) j
  have heq : (fun o => fieldSpinSamples β r B h f τ (fun u => q (u + (s * θ).toNNReal) o)
      (i, j) - (Y (f i) (ambient (q ((θ * (s + τ i)).toNNReal) o)) j -
        Y g (ambient (q ((θ * s).toNNReal) o)) j)) = z₁ - z₂ := by
    funext o
    rw [shifted_spinSamples_coord β r B h f τ hf (fun u => q u o) s hs hβ i j ht,
      ← fieldSpinValue_smul]
    dsimp [z₁, z₂, g]
    ring
  change eLpNorm (fun o => _) 2 P ≤ ENNReal.ofReal (4 * C * D / m)
  rw [heq]
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hm
  convert sub_lp_bound z₁ z₂ _ _ (by positivity) (by positivity) hv₁ hv₂ using 1
  congr 1
  dsimp [m]
  ring

end SigmaModel.FieldCouplingProof
