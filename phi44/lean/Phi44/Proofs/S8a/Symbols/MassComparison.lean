module

public import Phi44.Proofs.S8a.Symbols.Covariance
public import Phi44.Proofs.S8a.Symbols.Radial
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability

/-!
# Comparison of massive and massless integrals

The exact difference of reciprocal affine denominators gives the
mass comparison in paper line 1731. Both symbols are integrable
on the momentum box, including at mass zero.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs.Symbols

/-- Cosine multiplier with the Fourier convention of paper line 1718. -/
@[expose] public noncomputable def waveCos (x : Site) (q : Fin 4 → ℝ) : ℝ :=
  Real.cos (∑ j, q j * (x j : ℝ))

public theorem waveCos_continuous (x : Site) : Continuous (waveCos x) := by
  unfold waveCos
  fun_prop

public theorem waveCos_bound (x : Site) (q : Fin 4 → ℝ) : |waveCos x q| ≤ 1 :=
  Real.abs_cos_le_one _

public theorem covariance_integrable {b : ℕ} [NeZero b] (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (refSymbol b m ν t) momentumBox :=
  (referenceChainSymbolsIntegrable b m hν ht).1

public theorem covariance_mul_cos_integrable {b : ℕ} [NeZero b] (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site) :
    IntegrableOn (fun q => refSymbol b m ν t q * waveCos x q) momentumBox :=
  (covariance_integrable m hν ht).mul_bdd (waveCos_continuous x).aestronglyMeasurable
    (Eventually.of_forall (waveCos_bound x))

public theorem covariance_mass_difference {b : ℕ} [NeZero b] (m : ℕ)
    (hb : 3 ≤ b) (ho : Odd b) {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Ioc (0 : ℝ) 1) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq₀ : q ≠ 0) :
    |refSymbol b m ν t q - refSymbol b m ν 0 q| ≤ 1152 * radialMass t ‖q‖ := by
  let W := ∑ i, q i ^ 2
  let r := ‖q‖
  let a (k : Fin 4 → Fin (b ^ m)) := aliasA (b ^ m) ν 0 q k
  let f (k : Fin 4 → Fin (b ^ m)) := aliasF (b ^ m) q k
  have hr : 0 < r := norm_pos_iff.mpr hq₀
  have hW : 0 < W := (sq_pos_of_pos hr).trans_le (norm_sq_le_sum_sq q)
  have ha (k : Fin 4 → Fin (b ^ m)) : 0 < a k :=
    (show 0 < W / 8 by positivity).trans_le (by simpa only [add_zero] using aliasA_lower hq k hν.1 le_rfl)
  have hae (k : Fin 4 → Fin (b ^ m)) : aliasA (b ^ m) ν t q k = a k + t := by
    simp only [a, aliasA_affine, add_zero]
  have hlow (k : Fin 4 → Fin (b ^ m)) : (W + t) / 8 ≤ a k + t := by
    rw [← hae]
    exact aliasA_lower hq k hν.1 ht.1.le
  have he :
      refSymbol b m ν 0 q - refSymbol b m ν t q =
        ∑ k, (f k ^ 2 / a k) * (t / (a k + t)) := by
    simp only [refSymbol, hae, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change f k ^ 2 / a k - f k ^ 2 / (a k + t) = _
    field_simp [(ha k).ne', (add_pos (ha k) ht.1).ne']
    ring
  have hn : 0 ≤ refSymbol b m ν 0 q - refSymbol b m ν t q := by
    rw [he]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (sq_nonneg _) (ha k).le)
      (div_nonneg ht.1.le (add_pos (ha k) ht.1).le)
  rw [abs_sub_comm, abs_of_nonneg hn, he]
  have hs : ∑ k, f k ^ 2 / a k ≤ refSymbol b m ν 0 q :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)
  have htbound (k : Fin 4 → Fin (b ^ m)) : t / (a k + t) ≤ 8 * t / (W + t) := by
    calc
      _ ≤ t / ((W + t) / 8) :=
        div_le_div_of_nonneg_left ht.1.le (by positivity [ht.1]) (hlow k)
      _ = _ := by rw [div_div_eq_mul_div, mul_comm t]
  calc
    _ ≤ ∑ k, (f k ^ 2 / a k) * (8 * t / (W + t)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (htbound k) (div_nonneg (sq_nonneg _) (ha k).le)
    _ ≤ (144 / W) * (8 * t / (W + t)) := by
      rw [← Finset.sum_mul]
      have h := covariance_le m hb ho hν ⟨le_rfl, zero_le_one⟩ hq (Or.inr hq₀)
      rw [add_zero] at h
      exact mul_le_mul_of_nonneg_right (hs.trans h) (by positivity [ht.1])
    _ = 1152 * (t / (W * (W + t))) := by
      rw [div_mul_div_comm, ← mul_div_assoc]
      ring
    _ ≤ _ := by
      unfold radialMass
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left ht.1.le (mul_pos (sq_pos_of_pos hr) (add_pos (sq_pos_of_pos hr) ht.1))
      exact mul_le_mul (norm_sq_le_sum_sq q) (add_le_add (norm_sq_le_sum_sq q) le_rfl)
        (add_nonneg (sq_nonneg _) ht.1.le) hW.le

public theorem covariance_integral_mass_difference {b : ℕ} [NeZero b] (m : ℕ)
    (hb : 3 ≤ b) (ho : Odd b) {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Ioc (0 : ℝ) 1) (x : Site) :
    |(∫ q in momentumBox, refSymbol b m ν t q * waveCos x q) -
      (∫ q in momentumBox, refSymbol b m ν 0 q * waveCos x q)| ≤
        (3456 * radialConstant) * (t * Real.log (2 / t)) := by
  let μ := (volume : Measure (Fin 4 → ℝ)).restrict momentumBox
  have hIt := covariance_mul_cos_integrable (b := b) m hν ⟨ht.1.le, ht.2⟩ x
  have hI0 := covariance_mul_cos_integrable (b := b) m hν ⟨le_rfl, zero_le_one⟩ x
  have hI := ((radialMass_integrable ht.1).mono_set momentumBox_subset_ball).const_mul 1152
  have hbox : MeasurableSet momentumBox := (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  have hae : ∀ᵐ q ∂μ, q ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)
  rw [← integral_sub hIt hI0]
  have hL : ∀ᵐ q ∂μ, ‖refSymbol b m ν t q * waveCos x q -
      refSymbol b m ν 0 q * waveCos x q‖ ≤ 1152 * radialMass t ‖q‖ := by
    filter_upwards [self_mem_ae_restrict hbox, hae] with q hq hq₀
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (waveCos_bound x q)).trans
      (covariance_mass_difference (b := b) m hb ho hν ht hq hq₀)
  calc
    _ ≤ ∫ q in momentumBox, 1152 * radialMass t ‖q‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hI hL
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (radialMass_integral_le ht) (by norm_num : (0 : ℝ) ≤ 1152)).trans_eq (by ring)

end Phi44.Proofs.Symbols
