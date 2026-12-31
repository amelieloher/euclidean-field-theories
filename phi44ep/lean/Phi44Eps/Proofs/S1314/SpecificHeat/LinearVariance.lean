module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S18A.Stationary.Periodic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window

/-!
# The second moment of a linear function of the observation

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5397–5399): "The noise `ζ_R` in `h_R` is independent of the field, and its covariance `D_R` is at least `cR^{-3-α}` at distances of at most `2CR`. Hence
`‖∂²F(0)[q_R,h_R]‖² ≥ ⟨v_R, D_R v_R⟩`". On the torus the covariance of `h_R` is `D + D G D` with nonnegative entries, and `v ≥ 0` is a function on `ℤ³`, which is paired with the periodic extension of `h_R`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.SpecificHeat

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The pairing of a function on `ℤ³` with the periodic extension of a function on the torus. -/
@[expose] noncomputable def pairLift (v : Site → ℝ) (h : TorusField N) : ℝ := ∑' y, h (torusProj N y) * v y

omit [NeZero N] in
private theorem exists_fold {v : Site → ℝ} (hv : Summable v) : ∃ V : TorusSite N → ℝ, FrozenLimit.Folds N v V :=
  ⟨fun x => ∑' w, if torusProj N w = x then v w else 0, fun x => (Summable.of_norm_bounded hv.norm fun w => by split_ifs <;> simp).hasSum⟩

/-- The pairing is a continuous function of the source. -/
theorem continuous_pairLift {v : Site → ℝ} (hv : Summable v) : Continuous (pairLift (N := N) v) := by
  obtain ⟨V, hV⟩ := exists_fold (N := N) hv
  have e : pairLift (N := N) v = fun h => ∑ x, h x * V x := funext fun h => (hV.hasSum h).tsum_eq
  rw [e]
  fun_prop

/-- **The second moment of the linear part.** -/
theorem second_moment_ge (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {v : Site → ℝ} (hv : Summable v) (hv0 : ∀ y, 0 ≤ v y) (s : Finset Site) {d : ℝ}
    (hd : ∀ y ∈ s, ∀ y' ∈ s, d ≤ torusCutKernel N ε R (torusProj N (y - y'))) :
    MemLp (pairLift (N := N) v) 2 (torusObsLaw N ε g lam R ⊤ 0) ∧ d * (∑ y ∈ s, v y) ^ 2 ≤ ∫ h, pairLift v h ^ 2 ∂torusObsLaw N ε g lam R ⊤ 0 := by
  classical
  obtain ⟨V, hV⟩ := exists_fold (N := N) hv
  have e : pairLift (N := N) v = fun h => ∑ x, V x * h x := funext fun h => (hV.hasSum h).tsum_eq.trans (sum_congr rfl fun x _ => mul_comm _ _)
  have hP : IsProbabilityMeasure (torusObsLaw N ε g lam R ⊤ 0) := ObsLaws.isProbabilityMeasure_obsLaw hg.1 R ⊤ 0
  have hS : (torusWindowMatrix N ε R ⊤).PosSemidef := ObsLaws.posSemidef_window hε.1 hε.2 hR le_top
  have hD (x y : TorusSite N) : torusWindowMatrix N ε R ⊤ x y = torusCutKernel N ε R (x - y) := by simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop]
  have hD0 (x y : TorusSite N) : 0 ≤ torusWindowMatrix N ε R ⊤ x y := ObsEnergy.torusWindowMatrix_nonneg hε.1 (by linarith [hε.2]) hR ENNReal.ofReal_lt_top x y
  have hJ : IsFerromagnetic (torusMatrix N ε lam (torusCutKernelTop N ε ⊤)) := ((interactionIncreases ε hε lam).2.2 N).1 ⊤ ENNReal.zero_lt_top
  have hG (x y : TorusSite N) : 0 ≤ fieldCov (torusCutLawTop N ε g lam ⊤ 0) x y := ((arbitraryFieldCovariance (TorusSite N) g (-lam) _ 0 hg hJ).2.2 x y).1
  have hL (x : TorusSite N) : MemLp (fun h : TorusField N => h x) 2 (torusObsLaw N ε g lam R ⊤ 0) := by
    have h := (integrable_norm_rpow_iff (μ := torusObsLaw N ε g lam R ⊤ 0) measurable_id.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).1 (by
      simpa using ObsEnergy.integrable_norm_pow_torusObsLaw (N := N) hg.1 ε lam R ⊤ 0 2)
    exact memLp_pi_iff.1 h x
  have hL' (x : TorusSite N) : MemLp (fun h : TorusField N => V x * h x) 2 (torusObsLaw N ε g lam R ⊤ 0) := (hL x).const_mul _
  have hM : MemLp (pairLift (N := N) v) 2 (torusObsLaw N ε g lam R ⊤ 0) := by
    rw [e]
    exact memLp_finsetSum _ fun x _ => hL' x
  refine ⟨hM, ?_⟩
  -- the folded function on the finite set
  let U (x : TorusSite N) : ℝ := ∑ y ∈ s, if torusProj N y = x then v y else 0
  have hU0 (x : TorusSite N) : 0 ≤ U x := sum_nonneg fun y _ => by split_ifs; exacts [hv0 y, le_rfl]
  have hUV (x : TorusSite N) : U x ≤ V x := sum_le_hasSum s (fun y _ => by split_ifs; exacts [hv0 y, le_rfl]) (hV x)
  have hVar : Var[pairLift (N := N) v; torusObsLaw N ε g lam R ⊤ 0] ≤ ∫ h, pairLift v h ^ 2 ∂torusObsLaw N ε g lam R ⊤ 0 := variance_le_expectation_sq hM.aestronglyMeasurable
  refine le_trans ?_ hVar
  rw [← covariance_self hM.aemeasurable, e, covariance_fun_sum_fun_sum hL' hL']
  simp only [covariance_const_mul_left, covariance_const_mul_right, ObsLaws.cov_obsLaw hg.1 hS]
  calc d * (∑ y ∈ s, v y) ^ 2 = ∑ y ∈ s, ∑ y' ∈ s, v y * (v y' * d) := by
        rw [pow_two, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun y' _ => by ring
    _ ≤ ∑ y ∈ s, ∑ y' ∈ s, v y * (v y' * torusWindowMatrix N ε R ⊤ (torusProj N y) (torusProj N y')) := by
        refine sum_le_sum fun y hy => sum_le_sum fun y' hy' => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hv0 y')) (hv0 y)
        rw [hD]
        have h := hd y hy y' hy'
        rwa [show torusProj N (y - y') = torusProj N y - torusProj N y' from by funext i; simp [torusProj]] at h
    _ = ∑ x, ∑ x', U x * (U x' * torusWindowMatrix N ε R ⊤ x x') := by
        have h1 (Φ : TorusSite N → ℝ) : ∑ x, U x * Φ x = ∑ y ∈ s, v y * Φ (torusProj N y) := by
          simp only [U, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          simp [ite_mul]
        simp only [← mul_sum]
        rw [h1]
        refine sum_congr rfl fun y _ => ?_
        rw [h1]
    _ ≤ _ := by
        refine sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_
        have h1 : torusWindowMatrix N ε R ⊤ x x' ≤ (torusWindowMatrix N ε R ⊤ + torusWindowMatrix N ε R ⊤ * Matrix.of (fieldCov (torusCutLawTop N ε g lam ⊤ 0)) * torusWindowMatrix N ε R ⊤) x x' := by
          rw [Matrix.add_apply]
          refine le_add_of_nonneg_right ?_
          simp only [Matrix.mul_apply]
          exact sum_nonneg fun z _ => mul_nonneg (sum_nonneg fun w _ => mul_nonneg (hD0 x w) (hG w z)) (hD0 z x')
        rw [mul_left_comm]
        exact mul_le_mul (hUV x') (mul_le_mul (hUV x) h1 (hD0 x x') ((hU0 x).trans (hUV x))) (mul_nonneg (hU0 x) (hD0 x x')) ((hU0 x').trans (hUV x'))

end Phi44Eps.Proofs.SpecificHeat
