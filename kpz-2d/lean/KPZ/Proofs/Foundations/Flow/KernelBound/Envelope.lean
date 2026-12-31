module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Samples
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# An interval-measurable derivative and reciprocal envelope

The envelope uses only countably many evaluations of the interval-local
version. Continuity transfers the sample bounds to the full box.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

variable {N : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private theorem max_pow_le_add (a b : ℝ≥0∞) (p : ℕ) :
    max a b ^ p ≤ a ^ p + b ^ p := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

/-- A common regional envelope for reciprocal and scaled derivative norms on the box. -/
theorem exists_regional_box_envelope [IsProbabilityMeasure P] {Rσ : MeasurableSpace Ω}
    (hσ : Rσ ≤ mΩ) {L : ℝ} (hL : 0 ≤ L) (j : ℕ) {c scale : ℝ}
    (hc : 0 < c) (hscale : 0 < scale)
    (F G : Ω → (Fin N → ℝ) → ℝ) (D : ℕ → ℝ)
    (hFs : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (F ω))
    (hFm : ∀ p : ℕ, 1 ≤ p → ∫⁻ ω, (boxDerivSup j L (F ω)) ^ p ∂P ≤ ENNReal.ofReal (D p))
    (hGm : ∀ p : ℕ, 1 ≤ p → ∫⁻ ω, (boxDerivSup j L (G ω)) ^ p ∂P ≤ ENNReal.ofReal (D p))
    (raw : (Fin N → ℝ) × Ω → ℝ)
    (hraw : Measurable[(inferInstance : MeasurableSpace (Fin N → ℝ)).prod Rσ] raw)
    (heq : ∀ z, ∀ᵐ ω ∂P, raw (z, ω) = F ω z)
    (hFG : ∀ z ∈ Icc (0 : Fin N → ℝ) (fun _ => L), ∀ᵐ ω ∂P,
      0 ≤ F ω z ∧ 0 ≤ G ω z ∧ c ≤ F ω z * G ω z) :
    ∃ A : Ω → ℝ, Measurable[Rσ] A ∧ (∀ ω, 1 ≤ A ω) ∧
      (∀ p : ℕ, 1 ≤ p → ∫⁻ ω, ENNReal.ofReal (A ω) ^ p ∂P ≤ ENNReal.ofReal
        (1 + (scale * Fintype.card (JetIndices N j)) ^ p * max 0 (D p) +
          c⁻¹ ^ p * max 0 (D p))) ∧
      ∀ᵐ ω ∂P, ∀ z ∈ Icc (0 : Fin N → ℝ) (fun _ => L),
        (A ω)⁻¹ ≤ F ω z ∧ ∀ i ≤ j, scale * ‖iteratedFDeriv ℝ i (F ω) z‖ ≤ A ω := by
  let J := sampledJetSup hL j raw
  let I (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ,
    (ENNReal.ofReal (raw ((boxSample (N := N) hL n : Fin N → ℝ), ω)))⁻¹
  let S := scale * Fintype.card (JetIndices N j)
  have hS : 0 ≤ S := mul_nonneg hscale.le (Nat.cast_nonneg _)
  let E (ω : Ω) := max (max 1 (ENNReal.ofReal S * J ω)) (I ω)
  let A (ω : Ω) := max 1 (E ω).toReal
  have hJr : Measurable[Rσ] J := by
    let : MeasurableSpace Ω := Rσ
    exact measurable_sampledJetSup hL j hraw
  have hIr : Measurable[Rσ] I := by
    let : MeasurableSpace Ω := Rσ
    apply Measurable.iSup
    intro n
    exact ((hraw.comp (measurable_prodMk_left
      (x := (boxSample (N := N) hL n : Fin N → ℝ)))).ennreal_ofReal).inv
  have hmE : Measurable[Rσ] E :=
    (measurable_const.max (measurable_const.mul hJr)).max hIr
  have hJ : Measurable[mΩ] J := hJr.mono hσ le_rfl
  have hI : Measurable[mΩ] I := hIr.mono hσ le_rfl
  have hcompJ : ∀ᵐ ω ∂P, J ω = sampledJetSup hL j (fun q => F q.2 q.1) ω :=
    @ae_sampledJetSup_congr N Ω mΩ P L hL j raw _ heq
  have hJle : ∀ᵐ ω ∂P, J ω ≤ boxDerivSup j L (F ω) := by
    filter_upwards [hcompJ, hFs] with ω he hs
    rw [he]
    exact sampledJetSup_le_boxDerivSup hL j ω hs
  have hvalues : ∀ᵐ ω ∂P, ∀ n : ℕ,
      let z := (boxSample (N := N) hL n : Fin N → ℝ)
      raw (z, ω) = F ω z ∧ 0 ≤ G ω z ∧ 0 < F ω z ∧ c ≤ F ω z * G ω z :=
    ae_all_iff.2 fun n => by
      let z := boxSample (N := N) hL n
      filter_upwards [heq z, hFG z z.2] with ω hEq h
      refine ⟨hEq, h.2.1, ?_, h.2.2⟩
      exact pos_of_mul_pos_left (hc.trans_le h.2.2) h.2.1
  have hIle : ∀ᵐ ω ∂P, I ω ≤ ENNReal.ofReal c⁻¹ * boxDerivSup j L (G ω) := by
    filter_upwards [hvalues] with ω hω
    refine iSup_le fun n => ?_
    let z := boxSample (N := N) hL n
    obtain ⟨he, hG, hF, hprod⟩ := hω n
    rw [he, ← ENNReal.ofReal_inv_of_pos hF]
    have hr : (F ω z)⁻¹ ≤ c⁻¹ * G ω z := by
      rw [← one_div, div_le_iff₀ hF, mul_assoc, mul_comm (G ω z)]
      exact (inv_mul_cancel₀ hc.ne').symm.le.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
    have hg : ENNReal.ofReal (G ω z) ≤ boxDerivSup j L (G ω) := by
      unfold boxDerivSup
      refine le_iSup_of_le (z : Fin N → ℝ) (le_iSup_of_le z.2 (le_iSup_of_le 0
        (le_iSup_of_le (Finset.mem_range.mpr (Nat.zero_lt_succ j)) ?_)))
      rw [← ofReal_norm, norm_iteratedFDeriv_zero, Real.norm_of_nonneg hG]
    exact (ENNReal.ofReal_le_ofReal hr).trans (by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹)]
      exact mul_le_mul' le_rfl hg)
  have hEm (p : ℕ) (hp : 1 ≤ p) :
      ∫⁻ ω, E ω ^ p ∂P ≤ ENNReal.ofReal (1 + S ^ p * max 0 (D p) + c⁻¹ ^ p * max 0 (D p)) := by
    have hu : ∫⁻ ω, (ENNReal.ofReal S * J ω) ^ p ∂P ≤ ENNReal.ofReal S ^ p * ENNReal.ofReal (D p) := by
      simp_rw [mul_pow]
      rw [lintegral_const_mul' (μ := P) _ _ (by finiteness)]
      exact mul_le_mul' le_rfl ((lintegral_mono_ae
        (hJle.mono fun _ h => pow_le_pow_left' h p)).trans (hFm p hp))
    have hi : ∫⁻ ω, I ω ^ p ∂P ≤ ENNReal.ofReal c⁻¹ ^ p * ENNReal.ofReal (D p) := by
      refine (lintegral_mono_ae (hIle.mono fun _ h => pow_le_pow_left' h p)).trans ?_
      simp_rw [mul_pow]
      rw [lintegral_const_mul' _ _ (by finiteness)]
      exact mul_le_mul' le_rfl (hGm p hp)
    calc
      _ ≤ ∫⁻ ω, 1 + (ENNReal.ofReal S * J ω) ^ p + I ω ^ p ∂P := by
        apply lintegral_mono
        intro ω
        refine (max_pow_le_add _ _ _).trans ?_
        have hx := max_pow_le_add 1 (ENNReal.ofReal S * J ω) p
        rw [one_pow] at hx
        exact add_le_add hx le_rfl
      _ ≤ _ := by
        rw [lintegral_add_right (μ := P) (fun ω => 1 + (ENNReal.ofReal S * J ω) ^ p)
          (hI.pow_const p), lintegral_add_left (μ := P) measurable_const
          (fun ω => (ENNReal.ofReal S * J ω) ^ p), lintegral_one, measure_univ]
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add zero_le_one
          (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (pow_nonneg hS _),
          ENNReal.ofReal_mul (pow_nonneg (by positivity : 0 ≤ c⁻¹) _),
          ENNReal.ofReal_pow hS, ENNReal.ofReal_pow (by positivity : 0 ≤ c⁻¹)]
        simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right (zero_le : 0 ≤ ENNReal.ofReal (D p))]
        exact add_le_add (add_le_add le_rfl hu) hi
  have hEone (ω : Ω) : 1 ≤ E ω := (le_max_left _ _).trans (le_max_left _ _)
  have hA (ω : Ω) : ENNReal.ofReal (A ω) ≤ E ω := by
    rw [show A ω = max 1 (E ω).toReal from rfl, ENNReal.ofReal_max, ENNReal.ofReal_one]
    exact max_le (hEone ω) ENNReal.ofReal_toReal_le
  refine ⟨A, measurable_const.max (ENNReal.measurable_toReal.comp hmE),
    fun _ => le_max_left _ _, fun p hp => ?_, ?_⟩
  · exact (lintegral_mono (fun ω => pow_le_pow_left' (hA ω) p)).trans (hEm p hp)
  have hEfin : ∀ᵐ ω ∂P, E ω < ∞ := by
    apply ae_lt_top (μ := P) (hmE.mono hσ le_rfl)
    simpa only [pow_one] using ((hEm 1 le_rfl).trans_lt ENNReal.ofReal_lt_top).ne
  have hJfin : ∀ᵐ ω ∂P, J ω < ∞ := by
    apply ae_lt_top (μ := P) hJ
    exact (((lintegral_mono_ae hJle).trans (by simpa only [pow_one] using hFm 1 le_rfl)).trans_lt
      ENNReal.ofReal_lt_top).ne
  filter_upwards [hFs, hvalues, hEfin, hJfin, hcompJ] with ω hs hω hEf hJf hEq z hz
  have haEq : ENNReal.ofReal (A ω) = E ω := by
    apply le_antisymm (hA ω)
    exact (ENNReal.ofReal_toReal hEf.ne).ge.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have ha : 0 < A ω := zero_lt_one.trans_le (le_max_left _ _)
  constructor
  · let Q := Icc (0 : Fin N → ℝ) (fun _ => L)
    have hclosed : IsClosed {z : Q | (A ω)⁻¹ ≤ F ω z} :=
      isClosed_le continuous_const (hs.continuous.comp continuous_subtype_val)
    have hsamp (n : ℕ) : (A ω)⁻¹ ≤ F ω (boxSample (N := N) hL n : Fin N → ℝ) := by
      let z := boxSample (N := N) hL n
      obtain ⟨he, _, hF, _⟩ := hω n
      have hsamp' : (ENNReal.ofReal (raw (z, ω)))⁻¹ ≤ I ω := by
        unfold I
        exact le_iSup (fun n => (ENNReal.ofReal (raw ((boxSample (N := N) hL n : Fin N → ℝ), ω)))⁻¹) n
      have hh := hsamp'.trans ((le_max_right _ _ : I ω ≤ E ω).trans haEq.ge)
      rw [he, ← ENNReal.ofReal_inv_of_pos hF] at hh
      have hr : (F ω z)⁻¹ ≤ A ω := (ENNReal.ofReal_le_ofReal_iff ha.le).mp hh
      exact (inv_le_inv₀ ha (inv_pos.mpr hF)).mpr hr |>.trans_eq (inv_inv _)
    have hsub : range (boxSample (N := N) hL) ⊆ {z : Q | (A ω)⁻¹ ≤ F ω z} := by
      rintro _ ⟨n, rfl⟩
      exact hsamp n
    exact closure_minimal hsub hclosed (denseRange_boxSample hL (⟨z, hz⟩ : Q))
  · intro i hi
    have hn := norm_iteratedFDeriv_le_sampledJetSup hL j ω hs (hEq ▸ hJf.ne) hz hi
    rw [← hEq] at hn
    have hSJ : ENNReal.ofReal S * J ω ≤ ENNReal.ofReal (A ω) :=
      (le_max_right _ _).trans ((le_max_left _ _ : max 1 (ENNReal.ofReal S * J ω) ≤ E ω).trans haEq.ge)
    have hr : S * (J ω).toReal ≤ A ω := by
      rw [← ENNReal.ofReal_toReal hJf.ne, ← ENNReal.ofReal_mul hS] at hSJ
      exact (ENNReal.ofReal_le_ofReal_iff ha.le).mp hSJ
    exact (mul_le_mul_of_nonneg_left hn hscale.le).trans (by simpa only [S, mul_assoc] using hr)

end KPZ.Foundations.KernelProof
