module

public import KPZ.Statements.PathMass
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import KPZ.Proofs.Sec10.Comparison.Approximation
import KPZ.Proofs.Sec10.Comparison.Covariance
import KPZ.Proofs.Sec10.Comparison.FiniteTest
import KPZ.Proofs.Sec10.Comparison.GaussianLaw
import KPZ.Proofs.Sec08.TailsHeight.MassLimit
import KPZ.Proofs.Foundations.Profile.PathProfile
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Comparison of bounded smooth tests of full path masses

The same finite lists approximate the profiles in both models. This gives
the limit in the proof of Lemma 10.1 by convergence in mean of the masses.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.PeriodicComparison

private theorem integral_of_finite_index {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {n : ℕ} {i : U → Fin n} (hi : Measurable i) (f : Fin n → ℝ) :
    (∫ x, f (i x) ∂μ) = ∑ j, (μ.map i).real {j} * f j := by
  let : IsProbabilityMeasure (μ.map i) := ⟨by rw [Measure.map_apply hi MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hf : Integrable f (μ.map i) := Integrable.of_finite
  rw [← integral_map hi.aemeasurable hf.aestronglyMeasurable, integral_fintype hf]
  rfl

private theorem tendsto_integral_comp_of_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ} {M' : ℕ → Ω → ℝ}
    (hM : Integrable M P) (hM' : ∀ n, Integrable (M' n) P)
    {φ : ℝ → ℝ} {K : NNReal} (hLip : LipschitzWith K φ) {C : ℝ}
    (hb : ∀ z, |φ z| ≤ C)
    (hlim : Tendsto (fun n => ∫ ω, |M' n ω - M ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, φ (M' n ω) ∂P) atTop (𝓝 (∫ ω, φ (M ω) ∂P)) := by
  have hi {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) : Integrable (fun ω => φ (f ω)) P :=
    (integrable_const C).mono' (hLip.continuous.comp_aestronglyMeasurable hf)
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hb (f ω))
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound (n : ℕ) :
      dist (∫ ω, φ (M' n ω) ∂P) (∫ ω, φ (M ω) ∂P) ≤
        (K : ℝ) * ∫ ω, |M' n ω - M ω| ∂P := by
    rw [dist_eq_norm, ← integral_sub (hi (hM' n).aestronglyMeasurable)
      (hi hM.aestronglyMeasurable), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono ((hi (hM' n).aestronglyMeasurable).sub (hi hM.aestronglyMeasurable)).norm
      (((hM' n).sub hM).norm.const_mul K)
    intro ω
    simpa only [Real.dist_eq, Real.norm_eq_abs, Pi.sub_apply] using hLip.dist_le_mul (M' n ω) (M ω)
  refine tendsto_const_nhds.squeeze ?_ (fun _ => dist_nonneg) hbound
  simpa only [mul_zero] using hlim.const_mul (K : ℝ)

/-- Compare bounded Lipschitz smooth concave tests for a common path prior. -/
public theorem bounded_lawMass_comparison {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {ξ₁ : NoiseSpace ⊤ → Ω₁ → ℝ} {ξ₂ : NoiseSpace l → Ω₂ → ℝ}
    (hξ₁ : IsWhiteNoise ⊤ ξ₁ P₁) (hξ₂ : IsWhiteNoise l ξ₂ P₂)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ) (μ : Measure Path) [IsProbabilityMeasure μ]
    {φ φ₁ φ₂ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    {K : NNReal} (hLip : LipschitzWith K φ) {C : ℝ} (hC : 0 ≤ C)
    (hb₀ : ∀ z, |φ z| ≤ C)
    (h₁ : ∀ z > 0, HasDerivAt φ (φ₁ z) z)
    (h₂ : ∀ z > 0, HasDerivAt φ₁ (φ₂ z) z)
    (hconc : ∀ z > 0, φ₂ z ≤ 0)
    (hb : ∀ z > 0, z * |φ₁ z| ≤ C ∧ z ^ 2 * |φ₂ z| ≤ C) :
    (∫ ω, φ (lawMass η d v ξ₂ I s t μ ω).toReal ∂P₂) ≤
      ∫ ω, φ (lawMass η d v ξ₁ I s t μ ω).toReal ∂P₁ := by
  let J := I ∩ Icc s t
  have hJ : MeasurableSet J := hI.inter measurableSet_Icc
  have hJf : volume J < ⊤ :=
    ((Metric.isBounded_Icc s t).subset inter_subset_right : Bornology.IsBounded J).measure_lt_top
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let c := (volume J).toReal * pairPotential η d v 0 / 2
  obtain ⟨X, i, hi, hlim⟩ := exists_finite_path_profiles η hd hv hl hJ hJf
  let f (k : ℝ≥0∞) := pathProfile η d v k J
  let a (n : ℕ) (j : Fin (n + 1)) := (μ.map (i n)).real {j}
  have ha (n : ℕ) : ∀ j, 0 ≤ a n j := fun _ => ENNReal.toReal_nonneg
  have hsum (n : ℕ) : ∑ j, a n j = 1 := by
    let : IsProbabilityMeasure (μ.map (i n)) := ⟨by rw [Measure.map_apply (hi n) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    simp only [a, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hc {k : ℝ≥0∞} (hdk : ENNReal.ofReal d ≤ k) (Y : Path) : ‖f k Y‖ ≤ Real.sqrt (2 * c) := by
    have hn := pathProfile_norm_sq_eq η hd hv hdk hJ hJf Y
    change ‖f k Y‖ ^ 2 = _ at hn
    rw [show 2 * c = ‖f k Y‖ ^ 2 by rw [hn]; dsimp only [c]; ring, Real.sqrt_sq_eq_abs, abs_norm]
  have hconvert {k : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace k → Ω → ℝ} (hξ : IsWhiteNoise k ξ P)
      (hdk : ENNReal.ofReal d ≤ k)
      (hkin : ∀ Y, Tendsto (fun n => f k (X (i n Y))) atTop (𝓝 (f k Y))) :
      Tendsto (fun n => ∫ ω, φ (∑ j, a n j * Real.exp (ξ (f k (X j)) ω - c)) ∂P)
        atTop (𝓝 (∫ ω, φ (lawMass η d v ξ I s t μ ω).toReal ∂P)) := by
    let f' (n : ℕ) (Y : Path) := f k (X (i n Y))
    have hg : Measurable (f k) :=
      (Foundations.pathProfile η d v k hd hv ((ENNReal.ofReal_pos.mpr hd).trans_le hdk)
        J hJ hJf).2.1.measurable
    have hg' (n : ℕ) : Measurable (f' n) := (measurable_of_finite (fun j : Fin (n + 1) => f k (X j))).comp (hi n)
    have hmean := TailsHeight.tendsto_integral_abs_mass_sub (μ := μ) hξ hg' hg c
      (Real.sqrt (2 * c)) (fun n Y => hc hdk (X (i n Y))) (hc hdk) hkin
    have hcomp := tendsto_integral_comp_of_mean
      (TailsHeight.integrable_testMass hξ hg c _ (hc hdk))
      (fun n => TailsHeight.integrable_testMass hξ (hg' n) c _ (fun Y => hc hdk (X (i n Y))))
      hLip hb₀ hmean
    have hfin (n : ℕ) (ω : Ω) :
        TailsHeight.testMass ξ c μ (f' n) ω =
          ∑ j, a n j * Real.exp (ξ (f k (X j)) ω - c) :=
      integral_of_finite_index (hi n) (fun j => Real.exp (ξ (f k (X j)) ω - c))
    have hW (Y : Path) (ω : Ω) :
        TailsHeight.testWeight ξ c (f k Y) ω = weight η d v ξ J Y ω := by
      unfold TailsHeight.testWeight weight
      congr 2
      dsimp only [c]
      ring
    have he := TailsHeight.ae_testMass_eq_lintegral (μ := μ) hξ hg c _ (hc hdk)
    simp_rw [hW] at he
    have hn (ω : Ω) : 0 ≤ TailsHeight.testMass ξ c μ (f k) ω :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hre : (fun ω => φ (TailsHeight.testMass ξ c μ (f k) ω)) =ᵐ[P]
        fun ω => φ (lawMass η d v ξ I s t μ ω).toReal := by
      filter_upwards [he] with ω hω
      change ENNReal.ofReal (TailsHeight.testMass ξ c μ (f k) ω) = lawMass η d v ξ I s t μ ω at hω
      rw [← hω, ENNReal.toReal_ofReal (hn ω)]
    simpa only [hfin, integral_congr_ae hre] using hcomp
  apply le_of_tendsto_of_tendsto' (hconvert hξ₂ hdl fun Y => (hlim Y).2)
    (hconvert hξ₁ le_top fun Y => (hlim Y).1)
  intro n
  obtain ⟨hF, hF₀, hF₁, hF₂, hFmix⟩ := finite_mass_test (a n) (ha n)
    (by rw [hsum]; exact zero_lt_one) c hφ h₁ h₂ hconc hC
    (fun z hz => ⟨hb₀ z, hb z hz⟩)
  exact whiteNoise_fin_comparison hξ₁ hξ₂ (fun j => f ⊤ (X j)) (fun j => f l (X j))
    (fun j => by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      exact (pathProfile_norm_sq_eq η hd hv le_top hJ hJf (X j)).trans
        (pathProfile_norm_sq_eq η hd hv hdl hJ hJf (X j)).symm)
    (fun j k => planar_inner_profile_le_periodic η hd hv hdl hlt hJ hJf (X j) (X k))
    hF (mul_nonneg zero_le_two hC) hF₀ hF₁ hF₂ hFmix

end KPZ.PeriodicComparison
