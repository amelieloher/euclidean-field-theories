module

public import KPZ.Defs.Observations
import KPZ.Proofs.Foundations.TorusMeasures.WeightedKernel
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec05.Trial.Transfer

/-! The signed action of the free transition and its weighted test estimates
(the proof of Lemma 6.5). -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Contraction

private theorem bounded_integrable {A : Type*} [MeasurableSpace A] (ν : SignedMeasure A)
    {f : A → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ν.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hM x))

public theorem exists_signedTransfer {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {n : ℕ} {r t : ℝ} (hr : 0 < r) (ν : SignedMeasure (Fin n → Plane)) :
    ∃ σ : SignedMeasure (Fin n → Plane), IsProjectedMeasure l σ ∧
      ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
        (∃ M, ∀ X, |f X| ≤ M) → integrateSigned σ f = integrateSigned ν (freeTransfer l r t f) := by
  let κ := (Trial.transferKernel l n).comap
    (fun Z : Fin n → Plane => ((r,t),Z)) (measurable_const.prodMk measurable_id)
  let : IsMarkovKernel (Trial.transferKernel l n) :=
    Trial.transferKernel_markov (zero_lt_one.trans_le hl) hlt n
  let : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))
  obtain ⟨ρ, hρ, _⟩ := Foundations.weightedPositionKernelIntegral _ n ν κ
    (fun _ => 1) measurable_const (fun _ => integrable_const _) (by
      simp only [abs_one, integral_const, probReal_univ, one_smul]
      exact integrable_const _)
  let π := projectPositions l (n := n)
  obtain ⟨hm, hid, _, hlat, _, _⟩ := Foundations.projectedPositionVariation.1 l hl hlt n
  refine ⟨ρ.map π, ?_, ?_⟩
  · change (ρ.map π).map π = ρ.map π
    ext A hA
    rw [VectorMeasure.map_apply _ hm hA, VectorMeasure.map_apply _ hm (hm hA),
      VectorMeasure.map_apply _ hm hA]
    congr 1
    ext X
    change π (π X) ∈ A ↔ π X ∈ A
    change projectPositions l (projectPositions l X) ∈ A ↔ projectPositions l X ∈ A
    rw [hid]
  · intro f hf hp ⟨M, hM⟩
    have hcomp : f ∘ π = f := by
      funext X
      have h := hp (X - π X) (hlat X) (π X)
      simpa only [Function.comp_apply, add_sub_cancel] using h.symm
    rw [integrateSigned, VectorMeasure.integral_map hm hf.aestronglyMeasurable (by
      rw [hcomp]; exact bounded_integrable ρ hf hM), ← integrateSigned]
    change integrateSigned ρ (f ∘ π) = _
    rw [hcomp,
      (hρ f hf ⟨M, hM⟩).2]
    simp only [one_mul]
    congr 1
    funext Z
    exact Trial.transferKernel_integral hr f hf Z

private theorem signedIntegral_bound {n : ℕ} (ν : SignedMeasure (Fin n → Plane))
    (W g : (Fin n → Plane) → ℝ) (hW : Measurable W) {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ x, |g x| ≤ D * W x) :
    ENNReal.ofReal |integrateSigned ν g| ≤ ENNReal.ofReal D * weightedVariation W ν := by
  have h := VectorMeasure.enorm_integral_le_lintegral_enorm
        (μ := ν) (B := ContinuousLinearMap.mul ℝ ℝ) (f := g)
  simp only [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul,
    ← SignedMeasure.totalVariation_eq_variation, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [weightedVariation, ← lintegral_const_mul _ hW.ennreal_ofReal]
  exact lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (hg x)).trans_eq (ENNReal.ofReal_mul hD)

public theorem variation_le_of_transfer_tests {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {n : ℕ} {r t : ℝ} {ν σ : SignedMeasure (Fin n → Plane)}
    (hr : 0 < r) (hσ : IsProjectedMeasure l σ)
    (he : ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∃ M, ∀ X, |f X| ≤ M) → integrateSigned σ f = integrateSigned ν (freeTransfer l r t f))
    {U W : (Fin n → Plane) → ℝ} (hU : Measurable U) (hpU : IsPeriodicTest l U)
    (hU₀ : ∀ x, 0 ≤ U x) (hUb : ∃ M, ∀ x, U x ≤ M) (hW : Measurable W)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ U X) →
      ∃ b : ℝ, b * ν Set.univ = 0 ∧ Measurable (freeTransfer l r t f) ∧
        ∀ X, |freeTransfer l r t f X - b| ≤ D * W X) :
    weightedVariation U σ ≤ ENNReal.ofReal D * weightedVariation W ν := by
  obtain ⟨_, _, _, _, _, hd⟩ := Foundations.projectedPositionVariation.1 l hl hlt n
  rw [hd σ hσ U hU hpU hU₀ hUb]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hp => iSup_le fun hfb => ?_
  obtain ⟨M, hM⟩ := hUb
  have hfM (X : Fin n → Plane) := (hfb X).trans (hM X)
  obtain ⟨b, hb₀, hg, hgb⟩ := hb f hf hp hfb
  have hlim (X : Fin n → Plane) : |freeTransfer l r t f X| ≤ M := by
    let := Trial.transferKernel_markov (zero_lt_one.trans_le hl) hlt n
    rw [← Trial.transferKernel_integral hr f hf, ← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const
        (μ := Trial.transferKernel l n ((r,t),X)) (f := f) (C := M)
        (ae_of_all _ fun Y => (Real.norm_eq_abs _).trans_le (hfM Y)))
  have hgi := bounded_integrable ν hg hlim
  have hbi := bounded_integrable ν (f := fun _ => b) measurable_const (fun _ => le_rfl)
  rw [he f hf hp ⟨M, hfM⟩]
  have hs : integrateSigned ν (fun X => freeTransfer l r t f X - b) =
      integrateSigned ν (freeTransfer l r t f) := by
    let : IsFiniteMeasure ν.variation := SignedMeasure.totalVariation_eq_variation ν ▸ inferInstance
    unfold integrateSigned
    change ν.integral (freeTransfer l r t f - fun _ => b) (ContinuousLinearMap.mul ℝ ℝ) = _
    rw [VectorMeasure.integral_sub hgi hbi, VectorMeasure.integral_const]
    change _ - b * ν Set.univ = _
    rw [hb₀, sub_zero]
  rw [← hs]
  exact signedIntegral_bound ν W _ hW hD hgb

end KPZ.Contraction
