module

public import SigmaModel.Proofs.Euclid.Weighted.CoreSequence
public import SigmaModel.Proofs.Euclid.Weighted.Radial

/-! Passage from compact smooth tests to bounded radial tests, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology
noncomputable section

private theorem pair_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f v G : Ω → ℝ} {vn : ℕ → Ω → ℝ}
    (hf : MemLp f 2 μ) (hG : MemLp G 2 μ)
    (hm : ∀ n, AEStronglyMeasurable (vn n) μ)
    (hb : ∀ n, ∀ᵐ z ∂μ, |vn n z| ≤ G z)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => vn n z) atTop (𝓝 (v z))) :
    Tendsto (fun n => ∫ z, f z * vn n z ∂μ) atTop (𝓝 (∫ z, f z * v z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => |f z| * G z)
  · exact fun n => hf.aestronglyMeasurable.mul (hm n)
  · exact hf.norm.integrable_mul hG
  · intro n
    filter_upwards [hb n] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · filter_upwards [ht] with z hz
    exact tendsto_const_nhds.mul hz

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}
variable {μ : Measure (EuclidCoords ι d)}
variable {U Q : EuclidCoords ι d → EuclidTensor ι d j}
variable {D : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ}

/-- The derivative of a bounded smooth radial test evaluated on a weak jet. -/
@[expose] def radialJet (h : ℝ → ℝ) (u : EuclidTensor ι d j)
    (du : EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (A : EuclidIndex ι d j) (c : EuclidCoord ι d) : ℝ :=
  h (sqNorm u) * du A c + 2 * deriv h (sqNorm u) * (∑ B, u B * du B c) * u A

omit [DecidableEq ι] in
private theorem radialJet_nonneg (h : ℝ → ℝ) (hh : ∀ s ≥ 0, 0 ≤ h s)
    (hd : ∀ s ≥ 0, 0 ≤ deriv h s) (u : EuclidTensor ι d j)
    (du : EuclidIndex ι d j → EuclidCoord ι d → ℝ) (c : EuclidCoord ι d) :
    0 ≤ ∑ A, du A c * radialJet h u du A c := by
  have he : (∑ A, du A c * radialJet h u du A c) =
      h (sqNorm u) * ∑ A, (du A c)^2 +
        2 * deriv h (sqNorm u) * (∑ A, u A * du A c)^2 := by
    unfold radialJet
    simp_rw [mul_add]
    rw [sum_add_distrib]
    congr 1
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · rw [pow_two, ← mul_assoc]
      conv_rhs => rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact add_nonneg (mul_nonneg (hh _ (sqNorm_nonneg u)) (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (hd _ (sqNorm_nonneg u))) (sq_nonneg _))

private theorem deriv_limit (h : ℝ → ℝ)
    (hh : ∀ s ≥ 0, ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) h s)
    (S : CoreSequence μ U D) (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
    ∀ᵐ z ∂μ, Tendsto (fun n => Bg.coordDeriv c (fun t => radial h (S.v n t) A) z)
      atTop (𝓝 (radialJet h (U z) (D z) A c)) := by
  filter_upwards [S.convergence, S.dconvergence] with z hz hdz
  have ht : Tendsto (fun n => sqNorm (S.v n z)) atTop (𝓝 (sqNorm (U z))) :=
    tendsto_finsetSum _ fun B _ => (hz B).2.2.pow 2
  have hhs := hh _ (sqNorm_nonneg (U z))
  have h0 := hhs.continuousAt.tendsto.comp ht
  have h1 : ContinuousAt (deriv h) (sqNorm (U z)) := by
    change ContinuousAt (fun x => fderiv ℝ h x 1) (sqNorm (U z))
    exact (hhs.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have h1' := h1.tendsto.comp ht
  have h2 := tendsto_finsetSum univ fun B _ => (hz B).2.2.mul (hdz B c).2.2
  simp only [radialJet]
  simp_rw [radial_deriv h (fun s hs => (hh s hs).differentiableAt (by simp))
    ((S.smooth _).differentiable (by simp))]
  exact (h0.mul (hdz A c).2.2).add
    (((tendsto_const_nhds.mul h1').mul h2).mul (hz A).2.2)

private theorem value_limit (h : ℝ → ℝ)
    (hh : ∀ s ≥ 0, ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) h s)
    (S : CoreSequence μ U D) (A : EuclidIndex ι d j) :
    ∀ᵐ z ∂μ, Tendsto (fun n => radial h (S.v n z) A) atTop (𝓝 (radial h (U z) A)) := by
  filter_upwards [S.convergence] with z hz
  have ht : Tendsto (fun n => sqNorm (S.v n z)) atTop (𝓝 (sqNorm (U z))) :=
    tendsto_finsetSum _ fun B _ => (hz B).2.2.pow 2
  exact ((hh _ (sqNorm_nonneg (U z))).continuousAt.tendsto.comp ht).mul (hz A).2.2

/-- A weak equation on compact tests implies the accretivity inequality for bounded smooth
radial multipliers. The coefficients Q collect the mass minus the source. -/
theorem weak_radial_test (b : ℝ) (hb : 0 < b)
    (hD : ∀ A c, MemLp (fun z => D z A c) 2 μ)
    (hQ : ∀ A, MemLp (fun z => Q z A) 2 μ)
    (S : CoreSequence μ U D)
    (hweak : ∀ v : EuclidCoords ι d → EuclidTensor ι d j,
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v → HasCompactSupport v →
      (∫ z, b⁻¹ * (∑ A, ∑ c, D z A c * Bg.coordDeriv c (fun t => v t A) z) +
        ∑ A, Q z A * v z A ∂μ) = 0)
    (h : ℝ → ℝ) (C : ℝ) (hh : ∀ s ≥ 0, 0 ≤ h s ∧ h s ≤ C)
    (hd : ∀ s ≥ 0, 0 ≤ deriv h s ∧ s * deriv h s ≤ C)
    (hs : ∀ s ≥ 0, ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) h s) :
    (∫ z, ∑ A, Q z A * radial h (U z) A ∂μ) ≤ 0 := by
  let T := fun n z => radial h (S.v n z)
  have hT (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (T n) :=
    (radial_smooth h hs).comp (S.smooth n)
  have hTc (n : ℕ) : HasCompactSupport (T n) :=
    (S.compact n).comp_left (g := radial h) (by ext A; simp [radial])
  have hC := (hh 0 le_rfl).1.trans (hh 0 le_rfl).2
  have hvbound (A : EuclidIndex ι d j) (n : ℕ) :
      ∀ᵐ z ∂μ, |T n z A| ≤ C * S.bound A z := by
    filter_upwards [S.convergence] with z hz
    rw [show T n z A = h (sqNorm (S.v n z)) * S.v n z A from rfl, abs_mul,
      abs_of_nonneg (hh _ (sqNorm_nonneg _)).1]
    exact mul_le_mul (hh _ (sqNorm_nonneg _)).2 ((hz A).1 n) (abs_nonneg _) hC
  let H := fun A c z => C * S.dbound A c z + 2 * C * ∑ B, S.dbound B c z
  have hH (A : EuclidIndex ι d j) (c : EuclidCoord ι d) : MemLp (H A c) 2 μ :=
    ((S.dboundLp A c).const_mul C).add
      ((memLp_finsetSum _ fun B _ => S.dboundLp B c).const_mul (2*C))
  have hdbound (A : EuclidIndex ι d j) (c : EuclidCoord ι d) (n : ℕ) :
      ∀ᵐ z ∂μ, |Bg.coordDeriv c (fun t => T n t A) z| ≤ H A c z := by
    filter_upwards [S.dconvergence] with z hz
    refine (radial_deriv_bound h C hh hd (fun s hs' => (hs s hs').differentiableAt (by simp))
      ((S.smooth n).differentiable (by simp)) z c A).trans ?_
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left ((hz A c).1 n) hC
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun B _ => (hz B c).1 n)
        (mul_nonneg (by norm_num) hC)
  have hTm (n : ℕ) (A : EuclidIndex ι d j) :=
    (contDiff_pi.mp (hT n) A).continuous.aestronglyMeasurable (μ := μ)
  have hDm (n : ℕ) (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
      AEStronglyMeasurable (Bg.coordDeriv c (fun t => T n t A)) μ := by
    exact ((Bg.HasPolynomialJetsAlgebra.proof _ _ (compact_coord_poly (hT n) (hTc n) A)
      (compact_coord_poly (hT n) (hTc n) A)).2.2.2.2 c).1.continuous.aestronglyMeasurable
  have htl (A : EuclidIndex ι d j) := pair_limit (hQ A) ((S.boundLp A).const_mul C)
    (fun n => hTm n A) (hvbound A) (value_limit h hs S A)
  have hdl (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :=
    pair_limit (hD A c) (hH A c) (fun n => hDm n A c) (hdbound A c)
      (deriv_limit h hs S A c)
  have hti (n : ℕ) (A : EuclidIndex ι d j) :
      Integrable (fun z => Q z A * T n z A) μ :=
    (hQ A).integrable_mul (((S.boundLp A).const_mul C).mono'
      (hTm n A) (by simpa only [Real.norm_eq_abs] using hvbound A n))
  have hdi (n : ℕ) (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
      Integrable (fun z => D z A c * Bg.coordDeriv c (fun t => T n t A) z) μ :=
    (hD A c).integrable_mul ((hH A c).mono' (hDm n A c)
      (by simpa only [Real.norm_eq_abs] using hdbound A c n))
  -- The limits themselves have the same L² majorants.
  have htLp (A : EuclidIndex ι d j) :
      MemLp (fun z => radial h (U z) A) 2 μ := by
    apply ((S.boundLp A).const_mul C).mono'
    · exact aestronglyMeasurable_of_tendsto_ae _ (fun n => hTm n A) (value_limit h hs S A)
    · filter_upwards [ae_all_iff.mpr (hvbound A), value_limit h hs S A] with z hz ht
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ht)
        (Eventually.of_forall hz)
  have hdLp (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
      MemLp (fun z => radialJet h (U z) (D z) A c) 2 μ := by
    apply (hH A c).mono'
    · exact aestronglyMeasurable_of_tendsto_ae _ (fun n => hDm n A c)
        (deriv_limit h hs S A c)
    · filter_upwards [ae_all_iff.mpr (hdbound A c), deriv_limit h hs S A c] with z hz ht
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ht)
        (Eventually.of_forall hz)
  have hdI (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
      Integrable (fun z => D z A c * radialJet h (U z) (D z) A c) μ :=
    (hD A c).integrable_mul (hdLp A c)
  have htI (A : EuclidIndex ι d j) : Integrable (fun z => Q z A * radial h (U z) A) μ :=
    (hQ A).integrable_mul (htLp A)
  have hlin (n : ℕ) :
      b⁻¹ * (∑ A, ∑ c, ∫ z, D z A c * Bg.coordDeriv c (fun t => T n t A) z ∂μ) +
        ∑ A, ∫ z, Q z A * T n z A ∂μ = 0 := by
    have hh' := hweak (T n) (hT n) (hTc n)
    rw [integral_add ((integrable_finsetSum _ fun A _ =>
      integrable_finsetSum _ fun c _ => hdi n A c).const_mul b⁻¹)
      (integrable_finsetSum _ fun A _ => hti n A),
      integral_const_mul, integral_finsetSum _ (fun A _ => hti n A),
      integral_finsetSum _ (fun A _ => integrable_finsetSum _ fun c _ => hdi n A c)] at hh'
    simp_rw [integral_finsetSum _ (fun c _ => hdi n _ c)] at hh'
    exact hh'
  have hl := ((tendsto_const_nhds (x := b⁻¹)).mul
      (tendsto_finsetSum univ fun A _ => tendsto_finsetSum univ fun c _ => hdl A c)).add
    (tendsto_finsetSum univ fun A _ => htl A)
  have heq := tendsto_nhds_unique hl
    (show Tendsto (fun n => b⁻¹ *
        (∑ A, ∑ c, ∫ z, D z A c * Bg.coordDeriv c (fun t => T n t A) z ∂μ) +
        ∑ A, ∫ z, Q z A * T n z A ∂μ) atTop (𝓝 0) by
      simp only [hlin]; exact tendsto_const_nhds)
  rw [integral_finsetSum _ (fun A _ => htI A)]
  have hnon : 0 ≤ ∑ A, ∑ c, ∫ z, D z A c * radialJet h (U z) (D z) A c ∂μ := by
    rw [sum_comm]
    apply sum_nonneg
    intro c _
    rw [← integral_finsetSum _ (fun A _ => hdI A c)]
    exact integral_nonneg fun z => radialJet_nonneg h (fun s hs' => (hh s hs').1)
      (fun s hs' => (hd s hs').1) (U z) (D z) c
  nlinarith [mul_nonneg (inv_nonneg.mpr hb.le) hnon]

end
end SigmaModel.EuclidWeighted
