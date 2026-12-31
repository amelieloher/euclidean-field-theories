module

public import SigmaModel.Proofs.Euclid.Covariance.HeatTools
public import SigmaModel.Proofs.Euclid.Covariance.GibbsPairing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the scalar heat equation against a polynomial test
P2:L2616–2619. Finite time domination is supplied by EuclidHeatEquation.
-/

public section

open MeasureTheory Finset Filter Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidCovariance

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem generator_bound (b : ℝ) (W f : EuclidCoords ι d → ℝ)
    (hf : Bg.HasPolynomialJets f) (z : EuclidCoords ι d)
    {A B C : ℝ} (hA : 0 ≤ A)
    (hW : ∀ c, |euclidGrad W z c| ≤ A)
    (h1 : ‖iteratedFDeriv ℝ 1 f z‖ ≤ B)
    (h2 : ‖iteratedFDeriv ℝ 2 f z‖ ≤ C) :
    |euclidGenerator b W f z| ≤ Fintype.card (EuclidCoord ι d) * (A * B + |b⁻¹| * C) := by
  rw [← Real.norm_eq_abs, euclidGenerator]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : EuclidCoord ι d, (A * B + |b⁻¹| * C) := by
      apply sum_le_sum
      intro c _
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul (hW c) ((grad_le_jet f z c).trans h1) (abs_nonneg _) hA)
        (mul_le_mul_of_nonneg_left ((second_le_jet f hf z c c).trans h2) (abs_nonneg _))
    _ = _ := by simp [mul_add]

private theorem time_majorant (b γ : ℝ) (W h : EuclidCoords ι d → ℝ)
    (hb : 0 < b) (hW : EuclidPotential W γ) (hh : Bg.HasPolynomialJets h)
    (P : ℝ → EuclidCoords ι d → ℝ) (T : ℝ)
    (hP : ∀ t ∈ Icc 0 T, Bg.HasPolynomialJets (P t))
    (hjet : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ z t, t ∈ Icc 0 T →
      ‖iteratedFDeriv ℝ r (P t) z‖ ≤ C * (1 + ‖z‖)^k) :
    ∃ M : EuclidCoords ι d → ℝ, Integrable M (euclidLaw b W) ∧
      (∀ t ∈ Icc 0 T, ∀ z, ‖P t z * h z‖ ≤ M z ∧
        ‖-euclidGenerator b W (P t) z * h z‖ ≤ M z) := by
  obtain ⟨C0, k0, hC0, h0⟩ := hjet 0
  obtain ⟨C1, k1, hC1, h1⟩ := hjet 1
  obtain ⟨C2, k2, hC2, h2⟩ := hjet 2
  obtain ⟨CW, kW, hCW, hw⟩ := hW.2.1.2 1
  obtain ⟨Ch, kh, hCh, hH⟩ := hh.2 0
  let R := fun z : EuclidCoords ι d => 1 + ‖z‖
  let n : ℝ := Fintype.card (EuclidCoord ι d)
  let M0 := fun z => C0 * Ch * R z ^ (k0+kh)
  let M1 := fun z => n * CW * C1 * Ch * R z ^ (kW+k1+kh) +
    n * |b⁻¹| * C2 * Ch * R z ^ (k2+kh)
  have : IsProbabilityMeasure (euclidLaw b W) :=
    (EuclidNormalize.proof d γ b W hb hW).2.2.1
  have hpow (k : ℕ) : Integrable (fun z => R z ^ k) (euclidLaw b W) :=
    integrable_shifted_power (fun k => by
      simpa using gibbs_norm_moments b γ W hb hW k) (fun _ => norm_nonneg _) 1
        (by norm_num) k
  refine ⟨fun z => M0 z + M1 z,
    ((hpow _).const_mul _).add (((hpow _).const_mul _).add ((hpow _).const_mul _)), ?_⟩
  intro t ht z
  have h0' := h0 z t ht
  have hH' := hH z
  rw [norm_iteratedFDeriv_zero] at h0' hH'
  have hp : 0 ≤ R z := by dsimp [R]; positivity
  have hM0 : 0 ≤ M0 z := by dsimp [M0]; positivity
  have hM1 : 0 ≤ M1 z := by dsimp [M1, n]; positivity
  constructor
  · refine (norm_mul _ _).le.trans ?_
    refine (mul_le_mul h0' hH' (norm_nonneg _) (by positivity)).trans ?_
    change C0 * R z ^ k0 * (Ch * R z ^ kh) ≤ M0 z + M1 z
    have he : C0 * R z ^ k0 * (Ch * R z ^ kh) = M0 z := by
      dsimp [M0]
      rw [pow_add]
      ring
    rw [he]
    linarith
  · rw [norm_mul, norm_neg, Real.norm_eq_abs]
    have hg := generator_bound b W (P t) (hP t ht) z
      (show 0 ≤ CW * R z ^ kW by positivity)
      (fun c => (grad_le_jet W z c).trans (hw z)) (h1 z t ht) (h2 z t ht)
    refine (mul_le_mul hg hH' (norm_nonneg _) (by positivity)).trans ?_
    change n * (CW * R z ^ kW * (C1 * R z ^ k1) + |b⁻¹| * (C2 * R z ^ k2)) *
      (Ch * R z ^ kh) ≤ M0 z + M1 z
    have he : n * (CW * R z ^ kW * (C1 * R z ^ k1) + |b⁻¹| * (C2 * R z ^ k2)) *
        (Ch * R z ^ kh) = M1 z := by
      dsimp [M1]
      simp only [pow_add]
      ring
    rw [he]
    linarith

theorem heat_pairing (b γ : ℝ) (W h : EuclidCoords ι d → ℝ)
    (hb : 0 < b) (hW : EuclidPotential W γ) (hh : Bg.HasPolynomialJets h)
    (P : ℝ → EuclidCoords ι d → ℝ)
    (hP : ∀ t, 0 ≤ t → Bg.HasPolynomialJets (P t))
    (hder : ∀ z t, 0 ≤ t → HasDerivWithinAt (fun s => P s z)
      (-euclidGenerator b W (P t) z) (Ici 0) t)
    (hjet : ∀ (r : ℕ) (T : ℝ), 0 ≤ T → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ z t, t ∈ Icc 0 T → ‖iteratedFDeriv ℝ r (P t) z‖ ≤ C * (1 + ‖z‖)^k) :
    let μ := euclidLaw b W
    let Q := fun t => ∫ z, P t z * h z ∂μ
    ContinuousOn Q (Ici 0) ∧ ∀ t, 0 < t →
      HasDerivAt Q (-b⁻¹ * ∫ z, ∑ c, euclidGrad (P t) z c * euclidGrad h z c ∂μ) t := by
  intro μ Q
  let F := fun t z => P t z * h z
  let F' := fun t z => -euclidGenerator b W (P t) z * h z
  have hFm (t : ℝ) (ht : 0 ≤ t) : Measurable (F t) :=
    ((hP t ht).1.continuous.mul hh.1.continuous).measurable
  have hF'm (t : ℝ) (ht : 0 ≤ t) : Measurable (F' t) := by
    have hG : Measurable (euclidGenerator b W (P t)) := by
      apply Finset.measurable_sum
      intro c _
      have h1 := (polynomial_grad (P t) (hP t ht) c).1.continuous.measurable
      have h2 := (polynomial_grad _ (polynomial_grad (P t) (hP t ht) c)
        c).1.continuous.measurable
      exact ((polynomial_grad W hW.2.1 c).1.continuous.measurable.mul h1).sub
        (measurable_const.mul h2)
    exact hG.neg.mul hh.1.continuous.measurable
  have hmajor (T : ℝ) (hT : 0 ≤ T) :=
    time_majorant b γ W h hb hW hh P T (fun t ht => hP t ht.1) (fun r => hjet r T hT)
  constructor
  · intro t ht
    obtain ⟨M, hM, hbound⟩ := hmajor (t+1) (by linarith [ht.out])
    have hmem : ∀ᶠ s in nhdsWithin t (Set.Ici 0), s ∈ Set.Icc 0 (t+1) := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ici (0 : ℝ)) (a := t),
        eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (show t < t+1 by linarith))] with s hs hl
      exact ⟨hs, hl.le⟩
    apply continuousWithinAt_of_dominated (F := F) (bound := M)
    · exact hmem.mono fun s hs => (hFm s hs.1).aestronglyMeasurable
    · exact hmem.mono fun s hs => ae_of_all _ fun z => (hbound s hs z).1
    · exact hM
    · exact ae_of_all _ fun z => (hder z t ht).continuousWithinAt.mul continuousWithinAt_const
  · intro t ht
    obtain ⟨M, hM, hbound⟩ := hmajor (t+1) (by linarith)
    have hs : Ioo 0 (t+1) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
    have hFi : Integrable (F t) μ :=
      hM.mono' (hFm t ht.le).aestronglyMeasurable
        (ae_of_all _ fun z => (hbound t ⟨ht.le, by linarith⟩ z).1)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      hs (Filter.Eventually.mono hs fun s hs => (hFm s hs.1.le).aestronglyMeasurable) hFi
      (hF'm t ht.le).aestronglyMeasurable
      (ae_of_all _ fun z s hs => (hbound s ⟨hs.1.le, hs.2.le⟩ z).2) hM
      (ae_of_all _ fun z s hs =>
        ((hder z s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).mul_const (h z))).2
    have he : (∫ z, F' t z ∂μ) =
        -b⁻¹ * ∫ z, ∑ c, euclidGrad (P t) z c * euclidGrad h z c ∂μ := by
      simp only [F', neg_mul, integral_neg]
      rw [generator_pairing b γ W (P t) h hb hW (hP t ht.le) hh]
    rw [he] at hd
    exact hd

end

end SigmaModel.EuclidCovariance
