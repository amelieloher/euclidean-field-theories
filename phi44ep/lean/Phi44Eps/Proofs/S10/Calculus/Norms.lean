module

public import Phi44Eps.Statements.S10.Calculus
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Weights

/-!
# Lemma 10.6 (i): the total mass and the norm `‖μ‖₁`

Paper `paper/phi44eps.tex`, line 3571 (statement) and 3596 (proof): `|∫ dμ| ≤ C‖μ‖` and `‖μ‖ ≤ C‖μ‖₁`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open KernelNorm

/-- The total mass is bounded by the norm: localisation with one unit test of positive integral and constants (line 3596). -/
private theorem exists_mass_le (m : ℕ) (hm : 1 ≤ m) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ μ : SignedMeasure (Fin m → Space), ‖μ Set.univ‖ₑ ≤ D * configNorm μ := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  have hP := hψ.pos
  let j : Fin m := ⟨0, hm⟩
  let q : Fin m → Space → ℝ := fun i => if i = j then fun z => P⁻¹ * ψ z else fun _ => 1
  have hqj : q j = fun z => P⁻¹ * ψ z := ite_eq_left rfl
  have hqi {i : Fin m} (hi : i ≠ j) : q i = fun _ => 1 := ite_eq_right hi
  have hu := hψ.unitTest
  have hq : IsTuple q j 1 := by
    refine ⟨fun i => ?_, le_rfl, fun i z => ?_, ?_⟩
    · by_cases hi : i = j
      · rw [hi, hqj]; exact hu.contDiff.continuous
      · rw [hqi hi]; exact continuous_const
    · by_cases hi : i = j
      · rw [hi, hqj]; exact unitTest_abs_le hu z
      · rw [hqi hi, abs_one]
    · rw [hqj]; exact hψ.integrable.const_mul _
  let w : Fin m → Space → ℝ := fun i b => if i = j then 4 * (9 * nearOne 0 b) * P else 4 * 1 * P
  have hw (i : Fin m) : IsLoc ψ (w i) (q i) := by
    by_cases hi : i = j
    · simp only [w, hi, ite_true, hqj]; exact isLoc_unitTest hψ hu
    · simp only [w, hi, ite_false, hqi hi]; exact isLoc_one hψ
  have hprod (b : Fin m → Space) : ∏ i, ENNReal.ofReal (w i (b i)) ≤ ENNReal.ofReal (36 * P) ^ m * ENNReal.ofReal (nearOne 0 (b j)) := by
    have h1 (i : Fin m) : ENNReal.ofReal (w i (b i)) ≤ ENNReal.ofReal (36 * P) * if i = j then ENNReal.ofReal (nearOne 0 (b j)) else 1 := by
      by_cases hi : i = j
      · simp only [w, hi, ite_true]
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact le_of_eq (by congr 1; ring)
      · simp only [w, hi, ite_false, mul_one]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hP])
    refine (Finset.prod_le_prod fun i _ => h1 i).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_ite_eq' Finset.univ j]
    simp
  refine ⟨ENNReal.ofReal P * (ENNReal.ofReal (36 * P) ^ m * ballVol),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ballVol_ne_top), fun μ => ?_⟩
  have := isFiniteMeasure_variation μ
  have h1 (z : Fin m → Space) : tupleInt q z = P⁻¹ := by
    have h (a : Space) : ∏ i, q i (a + z i) = P⁻¹ * ψ (a + z j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hqj, Finset.prod_eq_one, mul_one]
      intro i hi
      rw [hqi (Finset.ne_of_mem_erase hi)]
    simp only [tupleInt, h]
    rw [integral_const_mul, integral_add_right_eq_self ψ (z j), hψ.integral, mul_one]
  have h2 : configForm μ q = P⁻¹ * μ Set.univ := by
    simp only [configForm_eq, h1]
    rw [VectorMeasure.integral_const]
    simp
  have h3 : ‖μ Set.univ‖ₑ = ENNReal.ofReal P * ‖configForm μ q‖ₑ := by
    rw [h2, ← Real.enorm_of_nonneg hP.le, ← enorm_mul, mul_inv_cancel_left₀ hP.ne']
  have hS := measurable_testSup hm μ
  have hn : Measurable fun b : Fin m → Space => ENNReal.ofReal (nearOne 0 (b j)) := ((measurable_nearOne 0).comp (measurable_pi_apply j)).ennreal_ofReal
  have hns : Measurable fun b : Fin m → Space => ENNReal.ofReal (nearOne 0 (b j)) * testSup μ b := hn.mul hS
  have hws : Measurable fun b : Fin m → Space => weight b * testSup μ b := measurable_weight.mul hS
  have h4 : ∫⁻ b : Fin m → Space, ENNReal.ofReal (nearOne 0 (b j)) * testSup μ b ≤ ballVol * configNorm μ := by
    rw [lintegral_eq_pinned hm hns, configNorm_eq, ← lintegral_const_mul _ hws]
    refine lintegral_mono fun b => ?_
    simp only [testSup_add]
    have hn' : Measurable fun x : Space => ENNReal.ofReal (nearOne 0 (b j + x)) := ((measurable_nearOne 0).comp (measurable_const_add _)).ennreal_ofReal
    rw [lintegral_mul_const _ hn', lintegral_nearOne]
    gcongr
    exact le_mul_of_one_le_left' (one_le_weight b)
  rw [h3, mul_assoc]
  gcongr
  refine (localize μ hψ hq hw).trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h4 _)
  rw [← lintegral_const_mul _ hns]
  refine lintegral_mono fun b => ?_
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_left (hprod b) _

/-- The norm is bounded by `‖μ‖₁`: for fixed `z` the integrand of the form vanishes unless `a` is close to a translate of `z` (line 3596). -/
private theorem exists_norm_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ μ : SignedMeasure (Fin m → Space), configNorm μ ≤ D * configNormOne μ.variation := by
  obtain ⟨D, hD, hweight⟩ := exists_weight_near
  refine ⟨D * ballVol ^ m, ENNReal.mul_ne_top hD (ENNReal.pow_ne_top ballVol_ne_top), fun μ => ?_⟩
  have := isFiniteMeasure_variation μ
  have := sigmaFinite_pinnedVolume m
  let K : (Fin m → Space) → ℝ≥0∞ := fun a => ∫⁻ z, ∫⁻ t : Space, near (fun i => z i + t) a ∂volume ∂μ.variation
  have hm3 : Measurable fun p : ((Fin m → Space) × (Fin m → Space)) × Space => near (fun i => p.1.2 i + p.2) p.1.1 :=
    measurable_near.comp (f := fun p : ((Fin m → Space) × (Fin m → Space)) × Space => ((fun i => p.1.2 i + p.2 : Fin m → Space), p.1.1)) (by fun_prop)
  have hKinv (a : Fin m → Space) (x : Space) : K (fun i => a i + x) = K a := by
    refine lintegral_congr fun z => ?_
    rw [← lintegral_add_right_eq_self _ x]
    refine lintegral_congr fun t => ?_
    simp only [← add_assoc]
    exact near_add (fun i => z i + t) a x
  have hK : ∀ a, testSup μ a ≤ K a := by
    refine testSup_le hKinv fun a q hq => ?_
    rw [configForm_eq]
    refine (enorm_integral_le μ _).trans (lintegral_mono fun z => (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_))
    by_cases h : ∀ i, ‖z i + t - a i‖ ≤ 2
    · rw [near_eq_one h, ← ofReal_norm, ← ENNReal.ofReal_one, Real.norm_eq_abs, Finset.abs_prod]
      exact ENNReal.ofReal_le_ofReal (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => unitTest_abs_le (hq i) _)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have h0 : q i (t + z i) = 0 := (hq i).eq_zero _ (by rw [add_comm t]; linarith only [hi])
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, enorm_zero]
      exact zero_le
  have hHm (z : Fin m → Space) : Measurable fun a : Fin m → Space => weight a * near z a := measurable_weight.mul (measurable_near_left z)
  have hin : Measurable fun p : (Fin m → Space) × (Fin m → Space) => ∫⁻ t : Space, near (fun i => p.2 i + t) p.1 := hm3.lintegral_prod_right'
  calc configNorm μ ≤ ∫⁻ a, weight a * K a ∂pinnedVolume m := by
        rw [configNorm_eq]
        exact lintegral_mono fun a => mul_le_mul_right (hK a) _
    _ = ∫⁻ a, (∫⁻ z, weight a * ∫⁻ t : Space, near (fun i => z i + t) a ∂volume ∂μ.variation) ∂pinnedVolume m :=
        lintegral_congr fun a => (lintegral_const_mul _ (hin.comp (measurable_prodMk_left (x := a)))).symm
    _ = ∫⁻ z, (∫⁻ a, weight a * (∫⁻ t : Space, near (fun i => z i + t) a) ∂pinnedVolume m) ∂μ.variation :=
        lintegral_lintegral_swap (((measurable_weight.comp measurable_fst).mul hin).aemeasurable)
    _ = ∫⁻ z, (∫⁻ a, weight a * near z a) ∂μ.variation := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_slide hm (H := fun a z => weight a * near z a) hHm (fun a b c => by rw [weight_add, near_add]) z]
        refine lintegral_congr fun a => (lintegral_const_mul _ ?_).symm
        exact hm3.comp (measurable_prodMk_left (x := (a, z)))
    _ ≤ ∫⁻ z, D * ballVol ^ m * weight z ∂μ.variation := by
        refine lintegral_mono fun z => (lintegral_weight_near_le z (B := D * weight z) fun a h => hweight m z a h).trans_eq ?_
        ring
    _ = D * ballVol ^ m * configNormOne μ.variation := by
        rw [lintegral_const_mul _ measurable_weight, configNormOne]
        simp only [weight_eq]

/-- **Lemma 10.6 (i)**, the first two bounds (line 3571). -/
public theorem kernelCalculusNorms : KernelCalculus.partNorms.Stmt := by
  intro m hm
  obtain ⟨D, hD, h1⟩ := exists_mass_le m hm
  obtain ⟨D', hD', h2⟩ := exists_norm_le m hm
  refine ⟨(D + D').toReal, fun μ => ?_⟩
  rw [ofReal_toReal_mul (ENNReal.add_ne_top.2 ⟨hD, hD'⟩), ofReal_toReal_mul (ENNReal.add_ne_top.2 ⟨hD, hD'⟩)]
  constructor
  · rw [← Real.norm_eq_abs, ofReal_norm]
    exact (h1 μ).trans (mul_le_mul_left (le_add_of_nonneg_right (zero_le)) _)
  · exact (h2 μ).trans (mul_le_mul_left (le_add_of_nonneg_left (zero_le)) _)

end Phi44Eps.Proofs
