module

public import Phi44.Defs.P1.LatticeOps
public import Phi44.Proofs.S1314.Ratio.Scales
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Comparing the real symbols with the critical flow

Lines 5033–5039 compare the inverse spectral density with the flow.
The momentum level difference is bounded by a constant times
`(R |p|)⁻¹`. Multiplication by the dispersion makes this bound uniform
on `0 < R |p| < 1`.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs.Ratio

private theorem reciprocal_covariance {G ω ν c E : ℝ} (hG : 0 < G)
    (hω : 0 < ω) (hν : 0 < ν) (hν' : ν ≤ 2) (hc : 0 < c) (hbound : c / ω ≤ G)
    (he : |ω * G - ν⁻¹| ≤ E) : |G⁻¹ - ν * ω| ≤ (2 / c) * ω * E := by
  have hlow : c ≤ G * ω := (div_le_iff₀ hω).mp hbound
  have hGinv : G⁻¹ ≤ ω / c := by
    apply (le_div_iff₀ hc).2
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hG).2 (by linarith only [hlow])
  have hid : G⁻¹ - ν * ω = (ν * G⁻¹) * -(ω * G - ν⁻¹) := by
    field_simp
    ring
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ν * G⁻¹)]
  calc
    _ ≤ (2 * (ω / c)) * E :=
      mul_le_mul (mul_le_mul hν' hGinv (by positivity) (by norm_num)) he (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem ae_bound_to_pointwise {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    {F : (Fin 4 → ℝ) → ℝ} (hF : Continuous F) {B : ℝ}
    (h : ∀ᵐ p ∂(volume.restrict U), F p ≤ B) :
    ∀ p ∈ U, F p ≤ B := by
  have he : F =ᵐ[volume.restrict U] fun p => min (F p) B :=
    h.mono fun _ hp => (min_eq_left hp).symm
  have he' := Measure.eqOn_open_of_ae_eq he hU hF.continuousOn
    (hF.min continuous_const).continuousOn
  intro p hp
  exact (he' hp).trans_le (min_le_right _ _)

/-- The real momentum comparison in lines 5113–5119, on a punctured ball. -/
public theorem real_momentum_estimate {b m : ℕ} (hb : 2 ≤ b) {R : ℝ}
    (hR : R ∈ Icc ((b : ℝ) ^ m) ((b : ℝ) ^ (m + 1)))
    {A Ainf G : (Fin 4 → ℝ) → ℝ} (hA : Continuous A) (hA0 : Ainf 0 = 0)
    {ν g : ℕ → ℝ} {K C c Cα ρ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c)
    (hg : ∀ n, 0 < g n) (hν : ∀ n, 0 < ν n ∧ ν n ≤ 2)
    (hcompare : ∀ n ≥ m, g n ≤ ρ * g m)
    (hstep : ∀ n, |ν (n + 1) - ν n| ≤ K * g n ^ 2)
    (hG : ∀ᵐ p ∂(volume.restrict brillouinZone), 0 < G p ∧ Ainf p = (G p)⁻¹)
    (hGlo : ∀ᵐ p : Fin 4 → ℝ, c / latticeSymbol p ≤ G p)
    (hcov : ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone →
      |latticeSymbol p * G p - (ν (momentumLevel b (euclidNorm p)))⁻¹| ≤
        C * g (momentumLevel b (euclidNorm p)) ^ 2)
    (hα : ∀ p : Fin 4 → ℝ, latticeSymbol p ≤ (R ^ 2)⁻¹ →
      |R ^ 2 * (A p - Ainf p) - R ^ 2 * (A 0 - Ainf 0)| ≤ Cα * g m ^ 2 * (1 + |Real.log (g m)|)) :
    ∀ p : Fin 4 → ℝ, 0 < euclidNorm p → R * euclidNorm p < 1 →
      R ^ 2 * |A p - A 0 - ν m * latticeSymbol p| ≤
        ((2 * C / c + (b : ℝ) * K) * ρ ^ 2 + Cα) * g m ^ 2 * (1 + |Real.log (g m)|) := by
  let U := {p : Fin 4 → ℝ | 0 < euclidNorm p ∧ R * euclidNorm p < 1}
  have hnorm : Continuous euclidNorm := by unfold euclidNorm; fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const hnorm).inter
    (isOpen_lt (continuous_const.mul hnorm) continuous_const)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hR₁ : 1 ≤ R := (one_le_pow₀ hb₁).trans hR.1
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hUzone : U ⊆ brillouinZone := by
    intro p hp
    have hu : 0 < euclidNorm p ∧ R * euclidNorm p < 1 := hp
    have hp' : euclidNorm p < 1 :=
      (le_mul_of_one_le_left hu.1.le hR₁).trans_lt hu.2
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h := (covariance_coordinate_le_norm p i).trans_lt hp'
      have hπ := Real.pi_gt_three
      linarith only [(abs_lt.mp h).1, hπ]
    · have h := (covariance_coordinate_le_norm p i).trans_lt hp'
      have hπ := Real.pi_gt_three
      linarith only [(abs_lt.mp h).2, hπ]
  refine fun p hp hp' => ae_bound_to_pointwise
    (F := fun q => R ^ 2 * |A q - A 0 - ν m * latticeSymbol q|)
    (B := ((2 * C / c + (b : ℝ) * K) * ρ ^ 2 + Cα) * g m ^ 2 * (1 + |Real.log (g m)|))
    hU ?_ ?_ p ⟨hp, hp'⟩
  · have hlat : Continuous latticeSymbol := by unfold latticeSymbol; fun_prop
    exact continuous_const.mul ((hA.sub continuous_const).sub (continuous_const.mul hlat)).abs
  · have hhG := ae_restrict_of_ae_restrict_of_subset hUzone hG
    filter_upwards [hhG, ae_restrict_of_ae hGlo, ae_restrict_of_ae hcov,
      ae_restrict_mem hU.measurableSet] with p hGp hGlop hcovp hpU
    have hpU' : 0 < euclidNorm p ∧ R * euclidNorm p < 1 := hpU
    let j := momentumLevel b (euclidNorm p)
    let ω := latticeSymbol p
    have hωu : ω ≤ euclidNorm p ^ 2 := by
      rw [show ω = omegaSymbol p from covariance_latticeSymbol_eq p]
      exact covariance_dispersion_upper p
    have hωl : 0 < ω := by
      have h := covariance_dispersion_lower (hUzone hpU)
      rw [← covariance_latticeSymbol_eq] at h
      exact (mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_pos hpU'.1)).trans_le h
    obtain ⟨hmj, hgap⟩ := momentum_gap hb hpU'.1 hR hpU'.2
    have hsq (n : ℕ) (hn : m ≤ n) : g n ^ 2 ≤ ρ ^ 2 * g m ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hg n).le (hcompare n hn) 2
    have hνstep : |ν j - ν m| ≤ ((j - m : ℕ) : ℝ) * (K * (ρ ^ 2 * g m ^ 2)) :=
      stiffness_gap hmj fun n hn => (hstep n).trans (mul_le_mul_of_nonneg_left (hsq n hn) hK)
    have hdisp : R ^ 2 * ω ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hωu (sq_nonneg R)
      rw [← mul_pow] at hh
      exact hh.trans (by nlinarith only [hpU'.2, mul_pos hR₀ hpU'.1, sq_nonneg (R * euclidNorm p - 1)])
    have hdispgap : ((j - m : ℕ) : ℝ) * (R ^ 2 * ω) ≤ b := by
      have hh := mul_le_mul_of_nonneg_left hωu (sq_nonneg R)
      rw [← mul_pow] at hh
      refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
      rw [pow_two, ← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos hR₀ hpU'.1).le) hpU'.2.le).trans hgap
    have hAinf := reciprocal_covariance hGp.1 hωl (hν j).1 (hν j).2 hc hGlop (hcovp (hUzone hpU))
    rw [← hGp.2] at hAinf
    have hfirst : R ^ 2 * |Ainf p - ν j * ω| ≤ (2 * C / c) * ρ ^ 2 * g m ^ 2 := by
      calc
        _ ≤ R ^ 2 * ((2 / c) * ω * (C * g j ^ 2)) :=
          mul_le_mul_of_nonneg_left hAinf (sq_nonneg _)
        _ = (R ^ 2 * ω) * ((2 * C / c) * g j ^ 2) := by ring
        _ ≤ (2 * C / c) * g j ^ 2 := mul_le_of_le_one_left (by positivity) hdisp
        _ ≤ (2 * C / c) * ρ ^ 2 * g m ^ 2 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hsq j hmj) (by positivity)
    have hsecond : R ^ 2 * |(ν j - ν m) * ω| ≤ ((b : ℝ) * K) * ρ ^ 2 * g m ^ 2 := by
      rw [abs_mul, abs_of_pos hωl]
      calc
        _ ≤ R ^ 2 * ((((j - m : ℕ) : ℝ) * (K * (ρ ^ 2 * g m ^ 2))) * ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hνstep hωl.le) (sq_nonneg _)
        _ = (((j - m : ℕ) : ℝ) * (R ^ 2 * ω)) * (K * (ρ ^ 2 * g m ^ 2)) := by ring
        _ ≤ _ := by
          rw [show (b : ℝ) * K * ρ ^ 2 * g m ^ 2 = b * (K * (ρ ^ 2 * g m ^ 2)) by ring]
          exact mul_le_mul_of_nonneg_right hdispgap (by positivity)
    have hthird := hα p (by rw [← one_div, le_div_iff₀ (sq_pos_of_pos hR₀)]; linarith only [hdisp])
    rw [hA0, sub_zero, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg R)] at hthird
    change R ^ 2 * |A p - A 0 - ν m * ω| ≤ _
    rw [show A p - A 0 - ν m * ω =
      ((A p - Ainf p) - A 0) + (Ainf p - ν j * ω) + (ν j - ν m) * ω by ring]
    have htri := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl :
      |((A p - Ainf p) - A 0) + (Ainf p - ν j * ω)| + |(ν j - ν m) * ω| ≤ _)
    calc
      _ ≤ R ^ 2 * (|((A p - Ainf p) - A 0)| + |Ainf p - ν j * ω| + |(ν j - ν m) * ω|) :=
        mul_le_mul_of_nonneg_left htri (sq_nonneg _)
      _ ≤ ((2 * C / c + (b : ℝ) * K) * ρ ^ 2 + Cα) * g m ^ 2 * (1 + |Real.log (g m)|) := by
        rw [mul_add, mul_add]
        have hbase : 0 ≤ (2 * C / c + (b : ℝ) * K) * ρ ^ 2 * g m ^ 2 := by positivity
        have hlog := le_mul_of_one_le_right hbase
          (le_add_of_nonneg_right (abs_nonneg (Real.log (g m))))
        linarith only [hfirst, hsecond, hthird, hlog]

end Phi44.Proofs.Ratio
