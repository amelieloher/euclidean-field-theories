module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Data.Nat.Factorial.Basic

/-! Scaled profile and attachment cutoffs in SelectionIntegralBase, L1668. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set ObsJets
open scoped Matrix

private theorem generator_norm {n j : ℕ} (A : Fin j → Skew n) {u : ℝ} (hu : 0 < u)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      2 * u * ‖v‖) :
    ‖parameterGenerator A (2 * u * (j + 1))⁻¹‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [parameterGenerator_apply, one_mul]
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hA' (i : Fin j) : ‖matrixEnd n (A i)‖ ≤ 2 * u := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [matrixEnd_apply]
    exact hA i v
  calc
    _ ≤ ∑ i, ‖(z i * (2 * u * (j + 1))⁻¹) • matrixEnd n (A i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin j, ‖z‖ * (j + 1 : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2*u*(j+1))⁻¹)]
      calc
        _ ≤ (‖z‖ * (2 * u * (j + 1))⁻¹) * (2 * u) := by
          gcongr
          · exact norm_le_pi_norm z i
          · exact hA' i
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        _ = ‖z‖ * ((j : ℝ) / (j + 1)) := by ring
        _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hj).mpr (by linarith))

/-- The scaled spin displacement along simultaneous finite rotation directions. -/
theorem scaled_displacement {n j : ℕ} {G : Type} (A : Fin j → G → Skew n)
    (V : Config G n) (x : G) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      2 * u * ‖v‖) :
    let f := fun z => u⁻¹ • ((rotateSpins A z V x : Amb n) - V x)
    ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∀ k, ‖iteratedFDeriv ℝ k f 0‖ ≤ (2 * (j + 1 : ℝ)) ^ k := by
  let B := parameterGenerator (fun i => A i x) (2 * u * (j + 1))⁻¹
  have hB : ‖B‖ ≤ 1 := generator_norm _ hu hA
  let L := (2 * (j + 1 : ℝ)) • ContinuousLinearMap.id ℝ (Fin j → ℝ)
  have hL : ‖L‖ ≤ 2 * (j + 1 : ℝ) := by
    calc
      _ ≤ ‖(2 * (j + 1 : ℝ))‖ * ‖(ContinuousLinearMap.id ℝ (Fin j → ℝ))‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ _ := by rw [Real.norm_of_nonneg (by positivity)]; exact
        mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have he : (fun z => u⁻¹ • ((rotateSpins A z V x : Amb n) - V x)) =
      displacement u (V x) B ∘ L := by
    funext z
    rw [Function.comp_apply, displacement, rotated, rotateSpins_ambient, parameterGenerator_apply]
    congr 2
    rw [Finset.smul_sum]
    apply congrArg (fun M : SpinEnd n => NormedSpace.exp M (V x : Amb n))
    apply Finset.sum_congr rfl
    intro i _
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      smul_smul]
    congr 1
    have hj : (0 : ℝ) < j + 1 := by positivity
    field_simp
  dsimp only
  rw [he]
  refine ⟨(displacement_smooth u (V x) B).comp L.contDiff, fun k => ?_⟩
  rw [L.iteratedFDeriv_comp_right (displacement_smooth (r := (⊤ : ℕ∞)) u (V x) B) 0
    (by simp), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (norm_displacement_derivative hu hu' (V x) B hB k)
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) zero_le_one |>.trans_eq (one_mul _)

@[expose] noncomputable def radialCutoff {n : ℕ} (a b : ℝ) (v : Amb n) : ℝ :=
  Bg.descendingCutoff a b (‖v‖ ^ 2)

/-- The derivative and value bounds for a fixed radial profile. -/
theorem radial_cutoff_bounds (n r : ℕ) {a b : ℝ} (hab : a < b) (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ContDiff ℝ (⊤ : ℕ∞) (radialCutoff (n := n) a b) ∧
      (∀ v : Amb n, 0 ≤ radialCutoff a b v ∧ radialCutoff a b v ≤ 1) ∧
      (∀ v : Amb n, b ≤ ‖v‖ ^ 2 → radialCutoff a b v = 0) ∧
      ∀ i ≤ r, ∀ v : Amb n, ‖iteratedFDeriv ℝ i (radialCutoff a b) v‖ ≤ C := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨hs, h01, _, hzero, _⟩ := hc a b hab
  have hs' : ContDiff ℝ (⊤ : ℕ∞) (radialCutoff (n := n) a b) := by
    exact hs.comp (contDiff_id.norm_sq ℝ)
  have hk : HasCompactSupport (radialCutoff (n := n) a b) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Amb n) (√b))
    intro v hv
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply le_of_not_gt
    intro hv'
    exact (Function.mem_support.mp hv) (hzero _ (by
      exact (Real.sq_sqrt hb.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hv'.le _)))
  obtain ⟨C, _, hbound⟩ := hk.exists_bound_iteratedFDeriv hs' r
  exact ⟨max 1 C, le_max_left _ _, hs', fun v => h01 _, fun v hv => hzero _ hv,
    fun i hi v => (hbound i hi v).trans (le_max_right _ _)⟩

/-- Rescaling the squared-chord cutoffs preserves the derivatives when the rotations are scaled
by the same length. The value bound is one, even for long products of cutoffs. -/
theorem rotating_cutoff_bounds (n r : ℕ) {a b : ℝ} (hab : a < b) (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G : Type} {j : ℕ} (A : Fin j → G → Skew n) (V : Config G n) (x : G)
      (v : Amb n) (u : ℝ), 0 < u → u ≤ 1 →
      (∀ i w, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) w‖ ≤
        2 * u * ‖w‖) →
      let f := fun z => Bg.descendingCutoff (a * u ^ 2) (b * u ^ 2)
        (‖(rotateSpins A z V x : Amb n) - v‖ ^ 2)
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k f 0‖ ≤ (C * 2 * (j + 1)) ^ k := by
  obtain ⟨C₀, hC₀, hF, hv, _, hder⟩ := radial_cutoff_bounds n r hab hb
  let C := (r.factorial : ℝ) * C₀
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos r) hC₀
  refine ⟨C, hC, ?_⟩
  intro G j A V x v u hu hu' hA f
  let g := fun z => u⁻¹ • ((rotateSpins A z V x : Amb n) - V x)
  obtain ⟨hg, hgd⟩ := scaled_displacement A V x hu hu' hA
  let g' := fun z => g z + u⁻¹ • ((V x : Amb n) - v)
  have hg' : ContDiff ℝ (⊤ : ℕ∞) g' := hg.add contDiff_const
  have hgd' (k : ℕ) (hk : 1 ≤ k) :
      ‖iteratedFDeriv ℝ k g' 0‖ ≤ (2 * (j + 1 : ℝ)) ^ k := by
    rw [show g' = g + fun _ => u⁻¹ • ((V x : Amb n) - v) from rfl,
      iteratedFDeriv_add_apply ((hg.of_le (by simp : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt)
        contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, add_zero]
    exact hgd k
  have he : f = radialCutoff a b ∘ g' := by
    funext z
    have he' : g' z = u⁻¹ • ((rotateSpins A z V x : Amb n) - v) := by
      simp only [g', g, ← smul_add, sub_add_sub_cancel]
    simp only [f, Function.comp_apply, radialCutoff, he', Bg.descendingCutoff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
    congr 2
    have hab' : (b-a) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    field_simp
  rw [he]
  refine ⟨hF.comp hg', fun z => hv _, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero, pow_zero, Function.comp_apply, Real.norm_of_nonneg (hv _).1]
    exact (hv _).2
  · have H := norm_iteratedFDeriv_comp_le hF hg' (by simp) (0 : Fin j → ℝ)
        (C := C₀) (D := 2 * (j + 1))
        (fun i hi => hder i (hi.trans hk) (g' 0))
        (fun i hi _ => hgd' i hi)
    refine H.trans ?_
    have hfac : (k.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hk
    calc
      _ ≤ C * (2 * (j + 1 : ℝ)) ^ k := by dsimp [C]; gcongr
      _ ≤ (C * 2 * (j + 1 : ℝ)) ^ k := by
        rw [mul_assoc C, mul_pow C]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC hk0)
          (by positivity : 0 ≤ (2 * (j + 1 : ℝ)) ^ k)

end SigmaModel.IntegralBase




