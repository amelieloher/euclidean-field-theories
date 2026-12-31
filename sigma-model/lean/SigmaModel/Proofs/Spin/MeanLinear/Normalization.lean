module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import SigmaModel.Proofs.Spin.Linear.Selected
public import SigmaModel.Statements.Spin.Assembly
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Radial normalization
The degree-one estimates of L3635–L3640 for SpinMeanLinearComparison.
-/

public section

namespace SigmaModel.SpinMeanLinear

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- Scalar multiplier of the selected unit-vector readout. -/
def normalization (s : ℝ) : ℝ := selector s / s

theorem normalization_bounds (s : ℝ) (hs : 0 ≤ s) :
    |normalization s| ≤ 2 ∧ |normalization s - 1| ≤ 4 * |s - 1| := by
  have hsel := Bg.SelectorFlatDeriv.proof
  by_cases h : s ≤ 1/2
  · rw [normalization, hsel.2.2.1 s h, zero_div]
    rw [abs_of_nonpos (by linarith : (0 : ℝ)-1 ≤ 0),
      abs_of_nonpos (by linarith : s-1 ≤ 0)]
    constructor
    · norm_num
    · linarith
  have hpos : 0 < s := by linarith
  have hnorm : 0 ≤ normalization s := div_nonneg (hsel.2.1 _).1 hs
  have hnorm₂ : normalization s ≤ 2 := (div_le_iff₀ hpos).mpr (by
    linarith [(hsel.2.1 s).2])
  refine ⟨by rwa [abs_of_nonneg hnorm], ?_⟩
  by_cases hs' : 3/4 ≤ s
  · rw [normalization, hsel.2.2.2.1 s hs']
    have he : 1/s-1 = (1-s)/s := by field_simp
    rw [he, abs_div, abs_of_pos hpos, abs_sub_comm]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [abs_nonneg (s-1)]
  · rw [abs_of_nonpos (by linarith : s-1 ≤ 0)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem selected_one_eq {n : ℕ} (v : Amb n) :
    CostAngleChord.degreeOneIso n (normalization ‖v‖ • v) =
      selector ‖v‖ • harmonic 1 v := by
  by_cases hv : v = 0
  · subst v
    simp [normalization, Bg.SelectorFlatDeriv.proof.2.2.1 0 (by norm_num)]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let q : Sph n := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']⟩
  have hq := SpinContraction.harmonic_pos_smul 1 (inv_pos.mpr hn) v
  change harmonic 1 (q : Amb n) = harmonic 1 v at hq
  rw [← hq, CostAngleChord.harmonic_one_eq, ← map_smul]
  congr 1
  simp only [q, normalization, div_eq_mul_inv, smul_smul]

/-- Hölder's inequality at equal doubled moment orders. -/
theorem moment_smul {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0}
    {f : Ω → ℝ} {v : Ω → E} {A B : ℝ}
    (hA : 0 ≤ A) (hf : SpinLpLe μ (2*p) f A) (hv : SpinLpLe μ (2*p) v B) :
    SpinLpLe μ p (f • v) (A*B) := by
  let : ENNReal.HolderTriple ((2*p : ℝ≥0) : ℝ≥0∞) ((2*p : ℝ≥0) : ℝ≥0∞)
      (p : ℝ≥0∞) := by
    constructor
    rw [← two_mul, ENNReal.coe_mul, ENNReal.mul_inv]
    · rw [ENNReal.coe_ofNat, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
    · simp
    · simp
  refine ⟨hf.1.smul hv.1, (eLpNorm_smul_le_mul_eLpNorm (p := ((2*p : ℝ≥0) : ℝ≥0∞))
    (q := ((2*p : ℝ≥0) : ℝ≥0∞)) hf.1.aestronglyMeasurable hv.1.aestronglyMeasurable).trans ?_⟩
  rw [ENNReal.ofReal_mul hA]
  exact mul_le_mul' hf.2 hv.2

/-- The orthogonal component to a unit vector contracts the norm. -/
theorem transverse_norm_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e v : E) (he : ‖e‖ = 1) : ‖v - inner ℝ v e • e‖ ≤ ‖v‖ := by
  have h := norm_sub_sq_real v (inner ℝ v e • e)
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg (inner ℝ v e)]

/-- Normalizing a mean near a unit vector changes its transverse part by the
product of its chord and length defects. This estimate includes the cutoff. -/
theorem normalized_comparison {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    (v e : Ω → Amb n) (hv : StronglyMeasurable v) (he : StronglyMeasurable e)
    (hu : ∀ q, ‖e q‖ = 1) (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ q, ‖v q‖ ≤ K)
    (g A D : ℝ) (_hg : 0 ≤ g) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (w : ℝ) (hw : |w-1| ≤ A*g^2)
    (hch : SpinLpLe μ (2*p) (v-e) (D*g))
    (hlen : SpinLpLe μ (2*p) (fun q => ‖v q‖-1) (D*g^2)) :
    let U := fun q => (w * normalization ‖v q‖ - 1) • v q
    let R := fun q => inner ℝ (U q) (e q)
    SpinLpLe μ p R ((2*A+4*D)*K*g^2) ∧
      SpinLpLe μ p (fun q => U q-R q • e q) ((2*A+4*D)*D*g^3) := by
  intro U R
  let a := fun q => w * normalization ‖v q‖ - 1
  have ha : StronglyMeasurable a := by
    have hm : Measurable normalization :=
      Bg.SelectorFlatDeriv.proof.1.continuous.measurable.div measurable_id
    exact (((hm.comp hv.norm.measurable).stronglyMeasurable.const_smul w).sub
      stronglyMeasurable_const)
  have hap (q : Ω) : |a q| ≤ 2*(A*g^2)+4*|‖v q‖-1| := by
    have h := normalization_bounds ‖v q‖ (norm_nonneg _)
    dsimp only [a]
    rw [show w * normalization ‖v q‖ - 1 =
      (w-1)*normalization ‖v q‖+(normalization ‖v q‖-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hw h.1 (abs_nonneg _) (by positivity : 0 ≤ A*g^2)]
  have ha_lp : SpinLpLe μ (2*p) a ((2*A+4*D)*g^2) := by
    have hc : SpinLpLe μ (2*p) (fun _ => 2*(A*g^2)) (2*(A*g^2)) :=
      SpinLpLe.uniform stronglyMeasurable_const (fun _ => by
        rw [Real.norm_of_nonneg (by positivity)])
    have hq : 1 ≤ 2*p := one_le_two.trans (by
      simpa using mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ≥0) ≤ 2))
    have h := hc.add hq (hlen.norm.smul 4) (by positivity) (by positivity)
    have h' := h.of_pointwise ha (fun q => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      exact (hap q).trans (le_abs_self _))
    exact h'.mono (by rw [abs_of_pos (by norm_num : (0 : ℝ)<4)]; ring_nf; exact le_rfl)
  have hv' : StronglyMeasurable (fun q => v q-inner ℝ (v q) (e q) • e q) :=
    hv.sub (show StronglyMeasurable ((fun q => inner ℝ (v q) (e q)) • e) from
      (hv.inner he).smul he)
  have htrans : SpinLpLe μ (2*p) (fun q => v q-inner ℝ (v q) (e q) • e q) (D*g) := by
    apply hch.of_pointwise hv'
    intro q
    have h := transverse_norm_le (e q) (v q-e q) (hu q)
    have hee : inner ℝ (e q) (e q) = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    convert h using 1
    rw [inner_sub_left, hee, sub_smul, one_smul]
    abel
  have hprod := moment_smul (by positivity) ha_lp htrans
  have hU : StronglyMeasurable U := ha.smul hv
  refine ⟨?_, ?_⟩
  · have hnorm : SpinLpLe μ p a ((2*A+4*D)*g^2) := ⟨ha,
      (eLpNorm_le_eLpNorm_of_exponent_le (by
        exact_mod_cast (le_mul_of_one_le_left (show 0 ≤ p by positivity)
          (by norm_num : (1 : ℝ≥0) ≤ 2)))).trans ha_lp.2⟩
    have hh := hnorm.norm.smul K
    have hh' := hh.of_pointwise (g := R) (hU.inner he) (fun q => by
      have h := abs_real_inner_le_norm (U q) (e q)
      rw [hu, mul_one] at h
      change |inner ℝ (U q) (e q)| ≤ |K * ‖a q‖|
      rw [abs_mul, abs_of_nonneg hK, Real.norm_eq_abs, abs_abs]
      refine h.trans ?_
      change ‖a q • v q‖ ≤ K * |a q|
      rw [norm_smul, Real.norm_eq_abs, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hbound q) (abs_nonneg _))
    exact hh'.mono (by rw [abs_of_nonneg hK]; ring_nf; exact le_rfl)
  · have heq : (fun q => U q-R q • e q) =
        a • (fun q => v q-inner ℝ (v q) (e q) • e q) := by
      funext q
      change U q - R q • e q = a q • (v q - inner ℝ (v q) (e q) • e q)
      simp only [R,U,a,inner_smul_left, smul_sub, smul_smul, RCLike.conj_to_real]
    rw [heq]
    exact hprod.mono (by ring_nf; exact le_rfl)

end

end SigmaModel.SpinMeanLinear
