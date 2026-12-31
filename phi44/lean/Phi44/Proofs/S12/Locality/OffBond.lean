module

public import Phi44.Statements.S12.SecondDerivativeLocality
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S12.Locality.Bonds
import Phi44.Proofs.S12.Locality.Hessian
import Phi44.Proofs.S12.Locality.Norms
import Phi44.Proofs.S12.Locality.Partition
import Phi44.Proofs.S12.Locality.Response
import Phi44.Proofs.S12.Locality.Weak
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S12.OneForm.Quartic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The off-bond second derivative estimate

Subtract the localized one-form identities from the unlocalized identity,
as in (e.offbond), paper lines 4176–4183. The error is a finite sum over
directed bonds, so it includes the multiplicities of the two-site torus.
-/

open Filter MeasureTheory Finset
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

open Locality

variable {L : ℕ} [NeZero L]

private theorem locality_norm_sq_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) (r : ℝ) :
    (∫⁻ φ, ‖(r : ℂ) * f φ‖ₑ ^ 2 ∂μ).toReal = r ^ 2 * ∫ φ, ‖f φ‖ ^ 2 ∂μ := by
  rw [OneForm.sqNormReal (hf.const_mul (r : ℂ)), ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun φ => by
    change ‖(r : ℂ) * f φ‖ ^ 2 = r ^ 2 * ‖f φ‖ ^ 2
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The off-bond part of Lemma 12.5 holds for every function with the stated
weak generator and Hessian. -/
public theorem locality_offbond (hOne : OneFormIdentity.Stmt) (hFlow : FlowDomain.Stmt)
    (mass g : ℝ) (hg : 0 < g) {d C : ℝ} (hd : 1 ≤ d)
    (hC : 4 * (2 * (8 : ℝ) ^ 4) * (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2 ≤ C)
    (f : TorusField L → ℂ) (v : TorusField L → TorusSite L → ℂ) (h : TorusField L → ℂ)
    (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (hf : IsWeakGenerator (torusGibbs L mass g) f v h)
    (hU : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => v φ i) (fun φ j => U φ i j)) :
    farNormSq (torusGibbs L mass g) U d ≤
      sqNorm (torusGibbs L mass g) h +
        ENNReal.ofReal (C / d ^ 2) * sqNormField (torusGibbs L mass g) v := by
  let μ := torusGibbs L mass g
  let H := gibbsEnergy L mass g
  have hdens := locality_density (L := L) hFlow mass g hg
  have hH := OneForm.smoothGibbsEnergy (L := L) mass g
  have hd₀ := zero_lt_one.trans_le hd
  have hUL (i j : TorusSite L) := (hU i).2.1 j
  have hvL (i : TorusSite L) := (hU i).1
  let N (i j : TorusSite L) := ∫ φ, ‖U φ i j‖ ^ 2 ∂μ
  have hN (i j : TorusSite L) : 0 ≤ N i j := integral_nonneg fun _ => sq_nonneg _
  let Y (q : TorusSite L → ℝ) (φ : TorusField L) :=
    (∑ i, ∑ j, conj ((q i : ℂ) * v φ i) * (gibbsHessian L mass g φ i j : ℂ) *
      ((q j : ℂ) * v φ j)).re
  let Z (q : TorusSite L → ℝ) := ∫ φ, Y q φ ∂μ
  let D (q : TorusSite L → ℝ) (φ : TorusField L) :=
    ∑ i, (q i : ℂ) * (-U φ i i + (sitePartial i H φ : ℂ) * v φ i)
  have hsym (i j : TorusSite L) : (fun φ => U φ i j) =ᵐ[μ] fun φ => U φ j i :=
    locality_weak_hessian_symm hH.continuous hdens hf.1 hU i j
  have hform (q : TorusSite L → ℝ) :=
    hOne L mass g hg Finset.univ (fun φ i => (q i : ℂ) * v φ i)
      (fun φ i j => (q i : ℂ) * U φ i j) (fun _ _ hn => (hn (mem_univ _)).elim)
      (fun i => locality_weakGrad_mul (hU i) (q i : ℂ))
  have hpot (q : TorusSite L → ℝ) : Integrable (Y q) μ := by
    simp only [Y, locality_gibbsHessian_eq]
    exact (hform q).2.1.re
  have hform' (q : TorusSite L → ℝ) :
      (∑ i, ∑ j, q i ^ 2 * N i j) + Z q =
        (sqNorm μ (D q)).toReal + (1 / 2) * (∑ i, ∑ j, (q i - q j) ^ 2 * N i j) := by
    have hc (i j : TorusSite L) :
        (∫⁻ φ, ‖(q i : ℂ) * U φ i j - (q j : ℂ) * U φ j i‖ₑ ^ 2 ∂μ).toReal =
          (q i - q j) ^ 2 * N i j := by
      rw [← locality_norm_sq_mul (hUL i j) (q i - q j)]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [hsym j i] with φ hφ
      rw [hφ, Complex.ofReal_sub, sub_mul]
    have hDi : (fun φ => ∑ i, (-((q i : ℂ) * U φ i i) +
        (sitePartial i H φ : ℂ) * ((q i : ℂ) * v φ i))) = D q := by
      funext φ
      exact sum_congr rfl fun i _ => by ring
    have hh := (hform q).2.2
    change (∑ i, ∑ j, (∫⁻ φ, ‖(q i : ℂ) * U φ i j‖ₑ ^ 2 ∂μ).toReal) +
        (∫ φ, (∑ i, ∑ j, conj ((q i : ℂ) * v φ i) * (hessian H φ i j : ℂ) *
          ((q j : ℂ) * v φ j)).re ∂μ) =
      (sqNorm μ (fun φ => ∑ i, (-((q i : ℂ) * U φ i i) +
        (sitePartial i H φ : ℂ) * ((q i : ℂ) * v φ i)))).toReal +
        1 / 2 * ∑ i, ∑ j, (∫⁻ φ, ‖(q i : ℂ) * U φ i j - (q j : ℂ) * U φ j i‖ₑ ^ 2 ∂μ).toReal at hh
    rw [hDi] at hh
    have hcSum : (∑ i, ∑ j, (∫⁻ φ, ‖(q i : ℂ) * U φ i j - (q j : ℂ) * U φ j i‖ₑ ^ 2 ∂μ).toReal) =
        ∑ i, ∑ j, (q i - q j) ^ 2 * N i j :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => hc i j
    have hqSum : (∑ i, ∑ j, (∫⁻ φ, ‖(q i : ℂ) * U φ i j‖ₑ ^ 2 ∂μ).toReal) =
        ∑ i, ∑ j, q i ^ 2 * N i j :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => locality_norm_sq_mul (hUL i j) (q i)
    rw [hcSum, hqSum] at hh
    unfold Z Y
    simp_rw [locality_gibbsHessian_eq]
    exact hh
  have hDrift (i : TorusSite L) : MemLp (fun φ => (sitePartial i H φ : ℂ) * v φ i) 2 μ := by
    simpa only [Complex.ofReal_one, one_mul] using (hform fun _ => 1).1 i
  have hD₁ : D (fun _ => 1) =ᵐ[μ] fun φ => -h φ := by
    simpa only [D, μ, H, gibbsLaw, torusGibbs, Complex.ofReal_one, one_mul] using
      locality_weak_divergence hH hdens hf hU hDrift
  have hform₁ : (∑ i, ∑ j, N i j) + Z (fun _ => 1) = ∫ φ, ‖h φ‖ ^ 2 ∂μ := by
    have he : sqNorm μ (D (fun _ => 1)) = sqNorm μ h := by
      apply lintegral_congr_ae
      filter_upwards [hD₁] with φ hφ
      rw [hφ, enorm_neg]
    have hr : (sqNorm μ h).toReal = ∫ φ, ‖h φ‖ ^ 2 ∂μ := OneForm.sqNormReal hf.2.1
    simpa only [he, hr, one_pow, one_mul, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sum_const_zero, mul_zero, add_zero]
      using hform' (fun _ => 1)
  obtain ⟨S, p, _, hp, hdiam, _, _, hvar⟩ := locality_partition L hd₀
  let w (i j : TorusSite L) := (∑ a ∈ S, (p a i - p a j) ^ 2) / 2
  have hw (i j : TorusSite L) : 0 ≤ w i j :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hwp (i j : TorusSite L) : ∑ a ∈ S, p a i * p a j = 1 - w i j := by
    rw [locality_partition_product, hp, hp]
    dsimp [w]
    ring
  have hbase (i j : TorusSite L) (hh : d < torusDist i j) : w i j = 1 := by
    have hzero : (∑ a ∈ S, p a i * p a j) = 0 := by
      refine sum_eq_zero fun a _ => ?_
      by_contra hn
      have hh' := hdiam a i j (fun h => hn (by rw [h, zero_mul]))
        (fun h => hn (by rw [h, mul_zero]))
      linarith only [hh, hh', hd]
    linarith only [hwp i j, hzero]
  have hsum3 (a : TorusSite L → TorusSite L → TorusSite L → ℝ) :
      (∑ k ∈ S, ∑ i, ∑ j, a k i j) = ∑ i, ∑ j, ∑ k ∈ S, a k i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hloc : (∑ i, ∑ j, w i j * N i j) ≤ (∑ i, ∑ j, N i j) + ∑ a ∈ S, Z (p a) := by
    have hh := sum_le_sum (s := S) (f := fun a => (1 / 2) *
        (∑ i, ∑ j, (p a i - p a j) ^ 2 * N i j))
      (g := fun a => (∑ i, ∑ j, p a i ^ 2 * N i j) + Z (p a)) fun a _ => by
        rw [hform']
        exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    rw [← mul_sum, sum_add_distrib, hsum3, hsum3] at hh
    simp_rw [← sum_mul, hp, one_mul] at hh
    have he : (∑ i, ∑ j, w i j * N i j) =
        (1 / 2) * ∑ i, ∑ j, (∑ a ∈ S, (p a i - p a j) ^ 2) * N i j := by
      simp only [w, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    exact hh
  have hY (φ : TorusField L) :
      (∑ a ∈ S, Y (p a) φ) - Y (fun _ => 1) φ =
        ∑ i, ∑ j, localityBonds i j * w i j * (conj (v φ i) * v φ j).re := by
    have he (q : TorusSite L → ℝ) :
        Y q φ = ∑ i, ∑ j, (q i * q j) *
          (conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j).re := by
      unfold Y
      change Complex.reCLM (∑ i, ∑ j, _) = _
      simp only [map_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      change (conj ((q i : ℂ) * v φ i) * (gibbsHessian L mass g φ i j : ℂ) *
        ((q j : ℂ) * v φ j)).re = _
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      ring
    simp_rw [he, hsum3, ← sum_mul, hwp, one_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp [w]
    · rw [locality_hessian_bonds mass g φ i j hij, Complex.ofReal_neg]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im]
      ring
  have hC₀ : 0 ≤ C := (by positivity : 0 ≤ (4 : ℝ) * (2 * (8 : ℝ) ^ 4) *
    (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2).trans hC
  have hwB (i j : TorusSite L) (hb : localityBonds i j ≠ 0) : w i j ≤ C / d ^ 2 / 8 := by
    have hdist := locality_bonds_distance hb
    have hdist₀ := coercive_dist_nonneg i j
    have he := hvar i j
    have hrat := div_le_div_of_nonneg_right hdist hd₀.le
    have hs := pow_le_pow_left₀ (div_nonneg hdist₀ hd₀.le) hrat 2
    have hx := mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ (2 * (8 : ℝ) ^ 4) * (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2)
    have hCd := div_le_div_of_nonneg_right hC (sq_nonneg d)
    have hh := he.trans (by exact hx)
    simp only [div_pow, one_pow] at hh
    dsimp [w]
    have hmul : (2 * (8 : ℝ) ^ 4) * (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2 *
        (1 / d ^ 2) = ((4 * (2 * (8 : ℝ) ^ 4) * (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2) / d ^ 2) / 4 := by ring
    rw [hmul] at hh
    linarith only [hh, hCd]
  have hYbound : (∑ a ∈ S, Z (p a)) - Z (fun _ => 1) ≤
      (C / d ^ 2) * ∫ φ, ∑ i, ‖v φ i‖ ^ 2 ∂μ := by
    unfold Z
    rw [← integral_finsetSum S (fun a _ => hpot (p a)), ← integral_sub
      (integrable_finsetSum S (fun a _ => hpot (p a))) (hpot _), ← integral_const_mul]
    refine integral_mono ((integrable_finsetSum S fun a _ => hpot (p a)).sub (hpot _))
      ((integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hvL i)).const_mul _) fun φ => ?_
    rw [hY]
    have hh := locality_bonds_pair_le w (v φ) hw hwB
    convert hh using 1
    ring
  have htail : (∑ i, ∑ j, if d < torusDist i j then N i j else 0) ≤
      (∫ φ, ‖h φ‖ ^ 2 ∂μ) + (C / d ^ 2) * ∫ φ, ∑ i, ‖v φ i‖ ^ 2 ∂μ := by
    calc
      _ ≤ ∑ i, ∑ j, w i j * N i j := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        split_ifs with hh
        · rw [hbase i j hh, one_mul]
        · exact mul_nonneg (hw i j) (hN i j)
      _ ≤ _ := by linarith only [hloc, hform₁, hYbound]
  change farNormSq μ U d ≤ _ + ENNReal.ofReal (C / d ^ 2) * _
  rw [locality_far_sq U hUL, sqNorm, locality_norm_sq h hf.2.1, sqNormField,
    locality_field_sq v hvL, ← ENNReal.ofReal_mul (div_nonneg hC₀ (sq_nonneg _)),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (div_nonneg hC₀ (sq_nonneg _)) (integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal htail

end Phi44.Proofs
