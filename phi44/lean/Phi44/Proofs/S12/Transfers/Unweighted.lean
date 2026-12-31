module

public import Phi44.Proofs.S12.Transfers.Gram

/-!
# Unweighted transfer duality

The conditional estimate of Proposition 12.3, paper lines 4070–4074.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

private theorem vectorSq_ne_top {I : Type*} [Fintype I] (v : I → ℂ) :
    vectorSq v ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

private theorem pairing_self_sq {I : Type*} [Fintype I] (v : I → ℂ) :
    ‖pairing v v‖ₑ ^ 2 = vectorSq v * vectorSq v := by
  simp only [pairing, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    ← ofReal_norm, Complex.norm_real]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)]
  have he : ENNReal.ofReal (∑ i, Complex.normSq (v i)) = vectorSq v := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Complex.normSq_nonneg _), vectorSq]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Complex.sq_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he, pow_two]

private theorem vectorSq_le_of_pairing {I : Type*} [Fintype I] (a : I → ℂ) {K : ℝ≥0∞}
    (h : ∀ v, ‖pairing v a‖ₑ ^ 2 ≤ vectorSq v * K) : vectorSq a ≤ K := by
  by_cases hz : vectorSq a = 0
  · rw [hz]; exact zero_le
  have ht := h a
  rw [pairing_self_sq] at ht
  exact (ENNReal.mul_le_mul_iff_right hz (vectorSq_ne_top a)).mp ht

variable (Ch : ObservationChain) (J : Ch.LinkFamily)
variable
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hp : ∀ i (hi : i ≤ Ch.M) y, IsProbabilityMeasure (Ch.stepLaw i hi y))
  (hJ : ∀ i ≤ Ch.M, ∀ u v,
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))

include hK hp in
private theorem condSq_measurable (e : ℕ)
    (F : TorusField (Ch.extSide e) → ℝ≥0∞) (hF : Measurable F) :
    ∀ d (h : e + d ≤ Ch.M + 1), Measurable (Ch.condSqUp e d h F) := by
  intro d
  induction d with
  | zero => intro h; exact hF
  | succ d ih =>
    intro h
    have hi : e + d ≤ Ch.M := by omega
    let K : Kernel _ _ := ⟨Ch.stepLaw (e + d) hi, hK _ hi⟩
    let : IsMarkovKernel K := ⟨hp _ hi⟩
    exact (ih (by omega)).lintegral_kernel (κ := K)

include hK hp hJ in
/-- Duality of the forward product square and the adjoint conditional transfer. -/
public theorem pairing_linkUp_sq_le (e : ℕ)
    (F : TorusField (Ch.extSide e) → Unit → TorusSite (Ch.extSide e) → ℂ)
    (hF : ∀ i, Measurable (fun φ => F φ () i))
    (hI : ∀ d (h : e + (d + 1) ≤ Ch.M + 1) φ y,
      Integrable (fun ψ => ∑ i, (J (e + d) φ ψ i y : ℂ) *
        Ch.linkUp J e d (by omega) F ψ () i) (Ch.stepLaw (e + d) (by omega) φ)) :
    ∀ d (h : e + d ≤ Ch.M + 1) v φ,
      ‖pairing v (Ch.linkUp J e d h F φ ())‖ₑ ^ 2 ≤
        gramC Ch J e d h v φ * Ch.condSqUp e d h (fun ψ => vectorSq (F ψ ())) φ := by
  intro d
  induction d with
  | zero =>
    intro h v φ
    exact pairing_sq_le v (F φ ())
  | succ d ih =>
    intro h v φ
    have hi : e + d ≤ Ch.M := by omega
    let μ := Ch.stepLaw (e + d) hi φ
    let L (ψ : TorusField (Ch.extSide (e + d))) (y : TorusSite (Ch.extSide (e + (d + 1)))) :=
      ∑ i, (J (e + d) φ ψ i y : ℂ) * Ch.linkUp J e d (by omega) F ψ () i
    have hL y : Integrable (fun ψ => L ψ y) μ := hI d h φ y
    have hpair : pairing v (Ch.linkUp J e (d + 1) h F φ ()) =
        ∫ ψ, pairing v (L ψ) ∂μ := by
      simp only [pairing, ObservationChain.linkUp, ObservationChain.linkStepExt]
      rw [integral_finsetSum _ (fun y _ => (hL y).const_mul (conj (v y)))]
      exact Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).symm
    rw [hpair, gramC, ObservationChain.condSqUp]
    have hmA : Measurable (fun ψ => gramC Ch J e d (by omega) (act (J (e + d) φ ψ) v) ψ) := by
      apply (measurable_gramC Ch J hK hJ hp e d (by omega)).comp (measurable_id.prodMk _)
      refine Measurable.of_eval fun i => Finset.measurable_sum _ fun y _ => ?_
      exact (((hJ _ hi i y).comp measurable_prodMk_left).complex_ofReal).mul_const (v y)
    have hmB : Measurable (fun ψ => Ch.condSqUp e d (by omega) (fun η => vectorSq (F η ())) ψ) :=
      condSq_measurable Ch hK hp e _ (Finset.measurable_sum _ fun i _ => (hF i).enorm.pow_const _)
        d (by omega)
    have hInt : Integrable (fun ψ => pairing v (L ψ)) μ :=
      integrable_finsetSum _ fun y _ => (hL y).const_mul (conj (v y))
    refine integral_sq_le μ _ hInt hmA.aemeasurable hmB.aemeasurable (ae_of_all _ fun ψ => ?_)
    rw [show pairing v (L ψ) = pairing (act (J (e + d) φ ψ) v) (Ch.linkUp J e d (by omega) F ψ ())
      from pairing_transpose _ _ _]
    exact ih (by omega) _ ψ

include hK hp hJ in
/-- A bound on the conditional Gram form gives the unweighted array bound,
applied one row at a time. -/
public theorem unweighted_row (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide e) → Unit → TorusSite (Ch.extSide e) → ℂ)
    (hF : ∀ i, Measurable (fun φ => F φ () i))
    (hI : ∀ d' (h' : e + (d' + 1) ≤ Ch.M + 1) φ y,
      Integrable (fun ψ => ∑ i, (J (e + d') φ ψ i y : ℂ) *
        Ch.linkUp J e d' (by omega) F ψ () i) (Ch.stepLaw (e + d') (by omega) φ))
    (φ : TorusField (Ch.extSide (e + d))) (K : ℝ≥0∞)
    (hGram : ∀ v, gramC Ch J e d h v φ ≤ K * vectorSq v) :
    vectorSq (Ch.linkUp J e d h F φ ()) ≤
      K * Ch.condSqUp e d h (fun ψ => vectorSq (F ψ ())) φ := by
  apply vectorSq_le_of_pairing
  intro v
  refine (pairing_linkUp_sq_le Ch J hK hp hJ e F hF hI d h v φ).trans ?_
  rw [← mul_assoc, mul_comm (vectorSq v)]
  exact mul_le_mul_left (hGram v) _

end Phi44.Proofs.Transfers
