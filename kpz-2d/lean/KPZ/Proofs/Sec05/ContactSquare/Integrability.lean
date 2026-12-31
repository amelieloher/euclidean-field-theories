module

public import KPZ.Proofs.Sec05.ContactSquare.KernelBound
public import KPZ.Statements.Sec05.Background
import KPZ.Proofs.Sec05.ContactSquare.PlanarKernel
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.Lattice

/-!
# Measurability and integrability of the signed transfer

The argument for Step 2 of the proof of Proposition 5.13 can estimate the signed transfer at
each starting configuration and then average. For fixed parameters the
kernel bound gives actual Bochner integrability.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.ContactSquare

private theorem torusHeat_measurable {l : ℝ≥0∞} (hL : l.toReal ≠ 0) {t : ℝ} (ht : 0 < t)
    (n : ℕ) : Measurable (torusHeat l (n := n) t) :=
  Finset.measurable_prod _ fun i _ =>
    (freeHeat_periodized_spatial hL ht).1.continuous.measurable.comp (measurable_pi_apply i)

public theorem weightedKernel_measurable (hFK : Foundations.FeynmanKacRegularity.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤)
    {S t : ℝ} (ht : 0 < t) (hSt : t < S) (n : ℕ) :
    Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      weightedKernel η d v l S t p.1 p.2) := by
  let V := pairSumPotential η d v l (n := n)
  have hV := pairSumPotential_contDiff η hd hl n (v := v)
  obtain ⟨hc, hder⟩ := forward_kernel_of hFK V hV
    (periodic_iteratedFDeriv_bounded hl hlt hV (pairSumPotential_periodic η d v l n))
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let K (p : ℝ × (Fin n → Plane) × (Fin n → Plane)) := feynmanKacKernel V 0 p.1 p.2.1 p.2.2
  have hc' : ContinuousOn (fun p => (K p).toReal) (Ioi 0 ×ˢ univ) := hc
  have hm (β : Fin n → lattice l) :
      Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
        feynmanKacKernel V 0 t p.1 (p.2 + fun i => (β i : Plane))) := by
    let A (p : (Fin n → Plane) × (Fin n → Plane)) :=
      (t, p.1, p.2 + fun i => (β i : Plane))
    have hA : Continuous A :=
      continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.add continuous_const))
    have hmap : MapsTo A univ (Ioi 0 ×ˢ univ) := fun _ _ => ⟨ht, mem_univ _⟩
    have hr : Continuous (fun p => (K (A p)).toReal) :=
      continuousOn_univ.mp (hc'.comp hA.continuousOn hmap)
    have he (p : (Fin n → Plane) × (Fin n → Plane)) : ENNReal.ofReal (K (A p)).toReal = K (A p) :=
      ENNReal.ofReal_toReal (hder t ht p.1 (A p).2.2).1.ne
    change Measurable (fun p => K (A p))
    simpa only [he] using hr.measurable.ennreal_ofReal
  have hA : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      attractedKernel η d v l t p.1 p.2) := Measurable.tsum hm
  have hL := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  exact hA.ennreal_toReal.mul
    (((torusHeat_measurable hL (sub_pos.mpr hSt) n).comp measurable_snd).div
      ((torusHeat_measurable hL (ht.trans hSt) n).comp measurable_fst))

private theorem finiteMeasure_cellPi {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (n : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin n → Plane)).restrict (cellPi l n)) := by
  refine ⟨(Measure.restrict_apply_univ _).trans_lt ?_⟩
  apply (measure_mono (t := Metric.closedBall (0 : Fin n → Plane) l.toReal) ?_).trans_lt
    (isCompact_closedBall _ _).measure_lt_top
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
  intro i
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    KPZ.cell_subset_ball hl hlt (hX i (mem_univ i))

/-- Integrating the signed test in the weighted density gives a measurable bounded function
of the incoming configuration and genuine integrability at every incoming position. -/
public theorem attractedTransfer_measurable_bounded
    (hK : KernelCloseFactors.Stmt) (hFK : Foundations.FeynmanKacRegularity.Stmt)
    (η : Mollifier) (n : ℕ) (hn : 2 ≤ n) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ {d v : ℝ}, WeakCoupling η u₀ d v →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {S t : ℝ}, d ^ 2 ≤ t → t ≤ 1 → 1 ≤ S - t →
    ∀ φ : (Fin n → Plane) → ℝ, Measurable φ → (∃ J, ∀ X, |φ X| ≤ J) →
    ∃ M : ℝ, 0 ≤ M ∧ (∀ Z, IntegrableOn (fun X => weightedKernel η d v l S t Z X * φ X)
      (cellPi l n)) ∧ Measurable (attractedTransfer η d v l (S - t) S φ) ∧
      ∀ Z, |attractedTransfer η d v l (S - t) S φ Z| ≤ M := by
  obtain ⟨u₀, C, hu₀, hC, hbound⟩ := weightedKernel_bound hK η n hn
  refine ⟨u₀, hu₀, ?_⟩
  intro d v hw l hl hlt S t hdt ht₁ hr φ hφ hφb
  obtain ⟨J, hJ⟩ := hφb
  have hJ₀ := (abs_nonneg (φ 0)).trans (hJ 0)
  have ht := (pow_pos hw.d_pos 2).trans_le hdt
  have hSt : S - t < S := by linarith
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨B, hB, hB'⟩ := endpointFactors_bounded hw l n
  let N := C * t⁻¹ ^ n * (B * B) * J
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let μ := (volume : Measure (Fin n → Plane)).restrict (cellPi l n)
  let : IsFiniteMeasure μ := finiteMeasure_cellPi hl₀ hlt n
  let F (Z X : Fin n → Plane) := weightedKernel η d v l S t Z X * φ X
  have hF : Measurable (Function.uncurry F) :=
    (weightedKernel_measurable hFK hw.d_pos hl₀ hlt ht (by linarith) n).mul (hφ.comp measurable_snd)
  have hF' (Z X) : |F Z X| ≤ N := by
    obtain ⟨_, hz, hb⟩ := hbound hw hl hlt hdt ht₁ hr Z X
    unfold F N
    rw [abs_mul, abs_of_nonneg hz]
    exact mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hB' Z) (hB' X) (endpointFactors_nonneg hw l X) hB)
      (by positivity))) (hJ X) (abs_nonneg _) (by positivity)
  have hφi (Z) : Integrable (F Z) μ :=
    .of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable N
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hF' Z X)
  have he (Z) : attractedTransfer η d v l (S - t) S φ Z = ∫ X, F Z X ∂μ := by
    unfold attractedTransfer
    rw [ite_eq_left hSt, show S - (S - t) = t by ring]
    rfl
  refine ⟨N * μ.real univ, by positivity, hφi, ?_, ?_⟩
  · rw [funext he]
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  · intro Z
    rw [he]
    calc
      _ ≤ ∫ X, |F Z X| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _X, N ∂μ := integral_mono (hφi Z).abs (integrable_const _) (hF' Z)
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- A bounded measurable test remains integrable when averaged against an almost
sure probability-valued product family. -/
public theorem integrable_random_product_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → Measure Plane) (hA : Measurable A)
    (hprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (A ω)) {n : ℕ}
    (f : (Fin n → Plane) → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    Integrable (fun ω => ∫ X, f X ∂Measure.pi (fun _ => A ω)) P := by
  obtain ⟨B, hB, hBprob, he⟩ := exists_probability_version P A hA hprob
  let : ∀ ω, IsProbabilityMeasure (B ω) := hBprob
  let κ : Kernel Ω (Fin n → Plane) := ⟨_, measurable_probability_pi B hB n⟩
  apply Integrable.congr (f := fun ω => ∫ X, f X ∂κ ω)
  · refine .of_bound (hf.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable M ?_
    apply ae_of_all
    intro ω
    have : IsProbabilityMeasure (κ ω) := by change IsProbabilityMeasure (Measure.pi _); infer_instance
    have hi : Integrable f (κ ω) := .of_bound hf.aestronglyMeasurable M
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hM X)
    rw [Real.norm_eq_abs]
    exact (abs_integral_le_integral_abs.trans (integral_mono hi.abs (integrable_const _) hM)).trans_eq
      (by simp [integral_const])
  · filter_upwards [he] with ω hω
    change (∫ X, f X ∂Measure.pi (fun _ => B ω)) = _
    rw [hω]

end KPZ.ContactSquare
