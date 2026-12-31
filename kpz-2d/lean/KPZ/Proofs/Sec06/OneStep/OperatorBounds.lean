module

public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Sec06.OneStep.ProfileEven
import KPZ.Proofs.Sec06.OneStep.Cancellation
import KPZ.Proofs.Sec06.OneStep.Units
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Variation bounds and cancellation for the adjoint coefficient maps. -/

open MeasureTheory
open scoped ENNReal Polynomial

namespace KPZ.OneStep

public theorem coefficient_variation_le (h5 : Foundations.ProjectedPositionVariation.Stmt)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {m a : ℕ} {ν : PositionMeasures (m+2*a)}
    {ρ : PositionMeasures m} (hρ : IsProjectedMeasure l ρ)
    (b : Fin (a+1) → ℝ) (G : Fin (a+1) → ((Fin m → Plane) → ℝ) → (Fin (m+2*a) → Plane) → ℝ)
    (Wout : (Fin m → Plane) → ℝ) (Win : (Fin (m+2*a) → Plane) → ℝ)
    (hm : Measurable Wout) (hp : IsPeriodicTest l Wout) (hpos : ∀ X, 0 ≤ Wout X)
    (hb : ∃ B, ∀ X, Wout X ≤ B) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hcoeff : ∀ q, |b q| ≤ L)
    (hact : ∀ f, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ Wout X) →
      integrateSigned ρ f = ∑ q, b q * integrateSigned ν (G q f))
    (hbound : ∀ q f, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ Wout X) →
      ∀ X, |G q f X| ≤ R * Win X) :
    weightedVariation Wout ρ ≤ ENNReal.ofReal ((a+1)*L*R) * weightedVariation Win ν := by
  rw [(h5.1 l hl hlt m).2.2.2.2.2 ρ hρ Wout hm hp hpos hb]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hfp => iSup_le fun hfB => ?_
  rw [hact f hf hfp hfB]
  calc
    _ ≤ ENNReal.ofReal (∑ q : Fin (a+1), |b q * integrateSigned ν (G q f)|) :=
      ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _q : Fin (a+1), ENNReal.ofReal L *
        (ENNReal.ofReal R * weightedVariation Win ν) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      apply Finset.sum_le_sum
      intro q _
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hcoeff q))
      have hh := signedIntegral_bound ν (hbound q f hf hfp hfB)
      refine hh.trans_eq ?_
      simp_rw [ENNReal.ofReal_mul hR]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
      have hA : 0 ≤ (a:ℝ)+1 := by positivity
      have hh : ENNReal.ofReal (a:ℝ) + 1 = ENNReal.ofReal ((a:ℝ)+1) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg a) zero_le_one, ENNReal.ofReal_one]
      rw [hh, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA,
        ← ENNReal.ofReal_mul (mul_nonneg hA hL)]

public theorem coefficient_zero_row (scale : ℝ) (D : ℕ → ℝ) (a : ℕ) :
    annularTrialCoefficient scale D 0 a = if a = 0 then 1 else 0 := by
  simp only [annularTrialCoefficient, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]

public theorem coefficient_free_transfer {l : ℝ≥0∞} (hlt : l < ⊤)
    {r t scale : ℝ} (hr : 0 < r) (ha : 0 < scale)
    {η : Mollifier} {d : ℝ} {D : ℕ → ℝ} {m : ℕ} {ν : PositionMeasures (m+2*0)}
    {ρ : PositionMeasures m} (hρ : IsProjectedMeasure l ρ)
    (ht : t/scale^2 = r/scale^2+1)
    (hact : ∀ f : (Fin m → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) → integrateSigned ρ f =
        integrateSigned ν (fun X => profileTrialTest η d (l / ENNReal.ofReal scale)
          (r/scale^2) D (fun Z => f (fun j => scale • Z j)) 0 1 0
            (fun j => scale⁻¹ • X j))) :
    IsFreeTransfer l r t ν ρ := by
  refine ⟨hρ, fun f hf hp hb => ?_⟩
  change integrateSigned ρ f = integrateSigned ν (freeTransfer l r t f)
  rw [hact f hf hp hb]
  congr 1
  funext X
  simp only [profileTrialTest, ite_true]
  rw [← ht]
  exact (freeTransfer_rescale hlt ha hr f X).symm

public theorem coefficient_positive_cancel (h5 : Foundations.ProjectedPositionVariation.Stmt)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {l' : ℝ≥0∞} (hl' : 0 < l') (hlt' : l' < ⊤)
    {η : Mollifier} {d s scale : ℝ} (hs : 0 < s) {D : ℕ → ℝ}
    {m a : ℕ} {ν : PositionMeasures (m+2*a)} {ρ : PositionMeasures m}
    (hρ : IsProjectedMeasure l ρ) (b : ℕ → ℝ) (hzero : b 0 = 0)
    (hact : ∀ f : (Fin m → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) → integrateSigned ρ f =
        ∑ q : Fin (a+1), b q * integrateSigned ν (fun X =>
          profileTrialTest η d l' s D (fun Z => f (fun j => scale • Z j)) q 1 0
            (fun j => scale⁻¹ • X (Fin.castLE (by omega) j)))) :
    IsSymmetricPositions ρ ∧ ρ Set.univ = 0 := by
  constructor
  · intro σ
    let p (X : Fin m → Plane) := X ∘ σ
    let π := projectPositions l (n := m)
    have hπ := (h5.1 l hl hlt m).1
    have hp : Measurable p := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hproj : IsProjectedMeasure l (ρ.map p) := by
      ext S hS
      change ((ρ.map p).map π) S = (ρ.map p) S
      rw [VectorMeasure.map_apply _ hπ hS, VectorMeasure.map_apply _ hp (hπ hS),
        VectorMeasure.map_apply _ hp hS]
      have he : p ⁻¹' (π ⁻¹' S) = π ⁻¹' (p ⁻¹' S) := rfl
      rw [he, ← VectorMeasure.map_apply _ hπ (hp hS)]
      exact congrArg (fun w : PositionMeasures m => w (p ⁻¹' S)) hρ
    apply projected_ext h5 hl hlt hproj hρ
    intro f hf hfp hb
    rw [signedIntegral_map_bdd ρ hp hf hb]
    have hper : IsPeriodicTest l (fun X => f (p X)) :=
      fun β hβ X => hfp (β ∘ σ) (fun i => hβ (σ i)) (p X)
    rw [hact (fun X => f (p X)) (hf.comp hp) hper (fun X => hb (p X)), hact f hf hfp hb]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : (q : ℕ) = 0
    · simp only [hq, hzero, zero_mul]
    · congr 1
      apply congrArg (integrateSigned ν)
      funext X
      exact profileTrialTest_comp_perm η d l' s D
        (fun j => periodized_trialProfile_even η d (D j) l')
        (Nat.pos_of_ne_zero hq) σ (fun Z => f (fun j => scale • Z j)) _ _
  · have hh := hact (fun _ => 1) measurable_const (fun _ _ _ => rfl) (fun _ => by norm_num)
    have hx : integrateSigned ρ (fun _ => 1) = ρ Set.univ := by
      let : IsFiniteMeasure ρ.variation := by
        rw [← SignedMeasure.totalVariation_eq_variation]
        infer_instance
      unfold integrateSigned
      rw [← show Set.univ.indicator (fun _ : Fin m → Plane => (1 : ℝ)) = fun _ => 1 from
        Set.indicator_univ _, VectorMeasure.integral_indicator_const 1 MeasurableSet.univ]
      exact one_mul _
    rw [← hx, hh]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq : (q : ℕ) = 0
    · simp only [hq, hzero, zero_mul]
    · simp only [profileTrialTest_one_zero hl' hlt' hs D (Nat.pos_of_ne_zero hq),
        integrateSigned, VectorMeasure.integral_zero, mul_zero]

end KPZ.OneStep
