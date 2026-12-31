module

public import SigmaModel.Proofs.Stable.Free.Series
import SigmaModel.Proofs.Stable.Transform.GraphTransform
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
`RotorTransformConvergence`, L6401–L6405 and L6493–L6497.
The absolute majorant gives convergence in the sup norm on each compact field set.
-/

public section

open Filter Finset MeasureTheory MvPolynomial Set
open scoped Topology

namespace SigmaModel

noncomputable section

namespace RotorFree

private abbrev Field (V : Type*) (d : ℕ) := V × Fin (d + 1) → ℂ

private abbrev Term (V : Type*) (d : ℕ) := ℕ × (V × Fin (d + 1) →₀ ℕ)

private def seriesBound {V : Type*} (g : SpinGraph V) (d : ℕ) (R : ℝ) (b : Term V d) : ℝ :=
  (bondBound g d ^ b.1 / (b.1.factorial : ℝ)) * fieldBound R b.2

private theorem seriesBound_nonneg {V : Type*} (g : SpinGraph V) (d : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (b : Term V d) : 0 ≤ seriesBound g d R b :=
  mul_nonneg (div_nonneg (pow_nonneg (bondBound_nonneg g d) _) (by positivity))
    (fieldBound_nonneg hR _)

private theorem summable_seriesBound {V : Type*} [Fintype V] (g : SpinGraph V) (d : ℕ)
    {R : ℝ} (hR : 0 ≤ R) : Summable (seriesBound g d R) :=
  (Real.summable_pow_div_factorial (bondBound g d)).mul_of_nonneg (summable_fieldBound hR)
    (fun _ => div_nonneg (pow_nonneg (bondBound_nonneg g d) _) (by positivity))
    (fieldBound_nonneg hR)

private def polynomialScalar {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (N : V → ℕ) (b : Term V d) : ℂ :=
  normalizedCoeff (bondPower g (rotorProduct N) b.1) b.2 / (b.1.factorial : ℂ)

private def momentScalar {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (b : Term V d) : ℂ :=
  interactionMoment g b.1 b.2 / (b.1.factorial : ℂ)

private def spinScalar {V : Type*} {d : ℕ} (g : SpinGraph V) (q : Config V (d + 1))
    (b : Term V d) : ℂ :=
  (signedMonomial b.2 q * (g.interaction q : ℂ) ^ b.1) / (b.1.factorial : ℂ)

private theorem norm_polynomialScalar_le {V : Type} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (N : V → ℕ) (b : Term V d) :
    ‖polynomialScalar g N b‖ ≤ bondBound g d ^ b.1 / (b.1.factorial : ℝ) := by
  rw [polynomialScalar, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_normalizedCoeff_bondPower_le g N _ _) (by positivity)

private theorem norm_spinScalar_le {V : Type*} {d : ℕ} (g : SpinGraph V)
    (q : Config V (d + 1)) (b : Term V d) :
    ‖spinScalar g q b‖ ≤ bondBound g d ^ b.1 / (b.1.factorial : ℝ) := by
  rw [spinScalar, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ ‖(g.interaction q : ℂ)‖ ^ b.1 :=
      mul_le_of_le_one_left (by positivity) (norm_signedMonomial_le _ _)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (norm_interaction_le_bondBound g q) _

private theorem norm_momentScalar_le {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (b : Term V d) : ‖momentScalar g b‖ ≤ bondBound g d ^ b.1 / (b.1.factorial : ℝ) := by
  have := probability_productUnif V d
  simp only [momentScalar, interactionMoment, ← integral_div]
  exact (norm_integral_le_of_norm_le (integrable_const _)
    (ae_of_all _ fun q => norm_spinScalar_le g q b)).trans_eq (by simp)

private theorem norm_weightedTerm_le {V : Type*} {d : ℕ} (g : SpinGraph V) {R : ℝ}
    {z : Field V d} (hz : ∀ j, ‖z j‖ ≤ R) (b : Term V d) {c : ℂ}
    (hc : ‖c‖ ≤ bondBound g d ^ b.1 / (b.1.factorial : ℝ)) :
    ‖c * fieldTerm z b.2‖ ≤ seriesBound g d R b := by
  rw [norm_mul]
  exact mul_le_mul hc (norm_fieldTerm_le hz _) (norm_nonneg _)
    (div_nonneg (pow_nonneg (bondBound_nonneg g d) _) (by positivity))

private theorem integrable_spinTerm {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (z : Field V d) (b : Term V d) :
    Integrable (fun q => spinScalar g q b * fieldTerm z b.2) (productUnif V (d + 1)) := by
  have := probability_productUnif V d
  exact (((continuous_signedMonomial b.2).mul
    ((Complex.continuous_ofReal.comp g.continuous_interaction).pow b.1)).div_const _
      |>.mul_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem tsum_spinTerm {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (z : Field V d) (q : Config V (d + 1)) :
    ∑' b : Term V d, spinScalar g q b * fieldTerm z b.2 =
      Complex.exp (rotorSource z q + (g.interaction q : ℂ)) := by
  have hI : Summable (fun k : ℕ => ‖(g.interaction q : ℂ) ^ k / (k.factorial : ℂ)‖) := by
    simp_rw [norm_div, norm_pow, Complex.norm_natCast]
    exact Real.summable_pow_div_factorial _
  have hz : Summable (fun a => ‖signedMonomial a q * fieldTerm z a‖) :=
    (summable_norm_fieldTerm z).of_nonneg_of_le (fun _ => norm_nonneg _) fun a => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_signedMonomial_le a q)
  have h (b : Term V d) : spinScalar g q b * fieldTerm z b.2 =
      ((g.interaction q : ℂ) ^ b.1 / (b.1.factorial : ℂ)) *
        (signedMonomial b.2 q * fieldTerm z b.2) := by
    simp only [spinScalar, div_eq_mul_inv]
    ring
  simp_rw [h]
  rw [← tsum_mul_tsum_of_summable_norm hI hz, tsum_signedMonomial_fieldTerm, Complex.exp_add]
  have hE := (NormedSpace.expSeries_div_hasSum_exp (g.interaction q : ℂ)).tsum_eq
  rw [hE, ← Complex.exp_eq_exp_ℂ, mul_comm]

private theorem coordBound {σ : Type*} [Fintype σ] (z : σ → ℂ) (i : σ) :
    ‖z i‖ ≤ ∑ j, ‖z j‖ :=
  single_le_sum (fun _ _ => norm_nonneg _) (mem_univ i)

private theorem transform_eq_tsum {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (z : Field V d) :
    g.transform z = ∑' b : Term V d, momentScalar g b * fieldTerm z b.2 := by
  classical
  let R := ∑ j, ‖z j‖
  have hR : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  have := probability_productUnif V d
  have habs : Summable (fun b : Term V d =>
      ∫ q, ‖spinScalar g q b * fieldTerm z b.2‖ ∂productUnif V (d + 1)) := by
    refine (summable_seriesBound g d hR).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun b => ?_
    exact (integral_mono (integrable_spinTerm g z b).norm (integrable_const _)
      (fun q => norm_weightedTerm_le g (coordBound z) b (norm_spinScalar_le g q b))).trans_eq
        (by simp [R])
  have h := integral_tsum_of_summable_integral_norm (integrable_spinTerm g z) habs
  simp_rw [tsum_spinTerm, integral_mul_const, spinScalar, integral_div] at h
  exact h.symm

private theorem aeval_eq_tsum {σ : Type*} (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    aeval z p = ∑' a, normalizedCoeff p a * fieldTerm z a := by
  classical
  rw [tsum_eq_sum (s := p.support) (fun a ha => by simp [normalizedCoeff,
    notMem_support_iff.mp ha]), aeval_def, eval₂_eq]
  refine sum_congr rfl fun a _ => ?_
  have hw : (factorialWeight a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (factorialWeight_pos a).ne'
  simp only [normalizedCoeff, fieldTerm]
  change _ = (p.coeff a : ℂ) * _ * _
  field_simp
  rfl

private theorem deformation_eq_tsum {V : Type} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (N : V → ℕ) (z : Field V d) :
    aeval z (g.deformation N 0 1) =
      ∑' b : Term V d, polynomialScalar g N b * fieldTerm z b.2 := by
  classical
  let p : RotorPoly V d := rotorProduct N
  let R := ∑ j, ‖z j‖
  have hR : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  have hs := (summable_seriesBound g d hR).of_norm_bounded
    (fun b => norm_weightedTerm_le g (coordBound z) b (norm_polynomialScalar_le g N b))
  rw [hs.tsum_prod, tsum_eq_sum (s := range (p.totalDegree + 1))]
  · simp only [SpinGraph.deformation, SpinGraph.deformationOp, zero_smul, zero_add, one_smul,
      rotorExpNeg, map_sum]
    refine sum_congr rfl fun k _ => ?_
    have hb : bondPower g p k = ((-1 : ℝ) ^ k) • (g.bondOp d ^ k) p := by
      rw [bondPower, ← neg_one_smul ℝ (g.bondOp d), smul_pow, LinearMap.smul_apply]
    rw [map_smul]
    change ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • aeval z ((g.bondOp d ^ k) p) = _
    calc
      _ = (1 / (k.factorial : ℝ)) • aeval z (bondPower g p k) := by
        rw [hb, map_smul, smul_smul]
        congr 1
        ring
      _ = _ := by
        rw [aeval_eq_tsum]
        simp only [Complex.real_smul, div_eq_mul_inv, one_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast, ← tsum_mul_left]
        congr 1
        funext a
        simp only [polynomialScalar, div_eq_mul_inv, p]
        ring
  · intro k hk
    have hh : p.totalDegree < k := by
      rw [Finset.mem_range] at hk
      omega
    have hzero : bondPower g (rotorProduct (d := d) N) k = 0 :=
      bondPower_eq_zero_of_totalDegree_lt g p k hh
    simp [polynomialScalar, hzero, normalizedCoeff]

private def fieldMap {V : Type} {d : ℕ} (K : Set (Field V d))
    (a : V × Fin (d + 1) →₀ ℕ) : C(K, ℂ) where
  toFun z := fieldTerm z.val a
  continuous_toFun := by
    unfold fieldTerm Finsupp.prod
    exact (continuous_finsetProd _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).pow _).div_const _

private theorem tendstoLocallyUniformly_deformation {V : Type} [Fintype V] {d : ℕ}
    (g : SpinGraph V) :
    TendstoLocallyUniformly
      (fun (N : V → ℕ) z => aeval z (g.deformation (d := d) N 0 1))
      (g.transform (d := d)) atTop := by
  classical
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hz (z : K) (j : V × Fin (d + 1)) : ‖z.val j‖ ≤ R :=
    (norm_le_pi_norm z.val j).trans ((hR₀ z.val z.property).trans (le_max_left _ _))
  let f (N : V → ℕ) (b : Term V d) : C(K, ℂ) :=
    polynomialScalar g N b • fieldMap K b.2
  let l (b : Term V d) : C(K, ℂ) := momentScalar g b • fieldMap K b.2
  have hf N b : ‖f N b‖ ≤ seriesBound g d R b :=
    ((f N b).norm_le (seriesBound_nonneg g d hR b)).mpr fun z =>
      norm_weightedTerm_le g (hz z) b (norm_polynomialScalar_le g N b)
  have hl b : ‖l b‖ ≤ seriesBound g d R b :=
    ((l b).norm_le (seriesBound_nonneg g d hR b)).mpr fun z =>
      norm_weightedTerm_le g (hz z) b (norm_momentScalar_le g b)
  have ht (b : Term V d) : Tendsto (fun N => f N b) atTop (𝓝 (l b)) :=
    ((tendsto_normalizedCoeff_bondPower g b.1 b.2).div_const _).smul_const _
  have hs := summable_seriesBound g d hR
  have hlim := tendsto_tsum_of_dominated_convergence hs ht (Eventually.of_forall hf)
  let F (N : V → ℕ) : C(K, ℂ) := ∑' b, f N b
  let L : C(K, ℂ) := ⟨fun z => g.transform z.val,
    (RotorTransformAnalytic.proof d V g).2.1.continuous.comp continuous_subtype_val⟩
  have hF (N : V → ℕ) (z : K) : F N z = aeval z.val (g.deformation (d := d) N 0 1) := by
    have hsf : Summable (f N) := hs.of_norm_bounded (hf N)
    change (∑' b, f N b) z = _
    rw [← ContinuousMap.tsum_apply hsf, deformation_eq_tsum]
    rfl
  have hL : (∑' b, l b) = L := by
    have hsl : Summable l := hs.of_norm_bounded hl
    apply ContinuousMap.ext
    intro z
    rw [← ContinuousMap.tsum_apply hsl]
    exact (transform_eq_tsum g z.val).symm
  change Tendsto F atTop (𝓝 (∑' b, l b)) at hlim
  rw [hL, ContinuousMap.tendsto_iff_tendstoUniformly] at hlim
  rw [tendstoUniformlyOn_iff_restrict]
  change TendstoUniformly (fun N (z : K) => aeval z.val (g.deformation (d := d) N 0 1))
    (fun z : K => g.transform z.val) atTop
  simpa only [hF, L, ContinuousMap.coe_mk] using hlim

end RotorFree

theorem RotorTransformConvergence.proof : RotorTransformConvergence.Stmt := by
  intro d _ V _ g _
  exact RotorFree.tendstoLocallyUniformly_deformation g

end

end SigmaModel
