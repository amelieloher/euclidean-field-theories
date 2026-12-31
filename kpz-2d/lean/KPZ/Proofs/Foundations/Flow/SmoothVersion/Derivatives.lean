module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From continuous coordinate increments to Fréchet derivatives

The derivative is the sum of the coordinate derivatives times the coordinate projections.
Each projection has operator norm at most one for the supremum norm.
-/

open Filter MeasureTheory Asymptotics
open scoped Topology

namespace KPZ.Foundations.SmoothVersion

variable {N : ℕ}

private noncomputable def coordinateMap (i : Fin N) : ℝ →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj i)

private theorem norm_coordinateMap_le (i : Fin N) : ‖coordinateMap i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro r
  change ‖r • (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ)‖ ≤ _
  rw [norm_smul, one_mul]
  have h : ‖(ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact norm_le_pi_norm x i
  exact mul_le_of_le_one_right (norm_nonneg r) h

private noncomputable def move (x y : Fin N → ℝ) (s : Finset (Fin N)) : Fin N → ℝ :=
  x + ∑ i ∈ s, (y i - x i) • Pi.single i 1

private theorem move_self (x : Fin N → ℝ) (s : Finset (Fin N)) : move x x s = x := by
  simp [move]

private theorem move_univ (x y : Fin N → ℝ) : move x y Finset.univ = y := by
  classical
  ext i
  simp [move, Finset.sum_apply, Pi.single_apply]

private theorem hasFDerivAt_mul_sub (x : Fin N → ℝ) (i : Fin N) {J : (Fin N → ℝ) → ℝ}
    (hJ : ContinuousAt J x) :
    HasFDerivAt (fun y => (y i - x i) * J y) (coordinateMap i (J x)) x := by
  apply HasFDerivAt.of_isLittleO
  have h₁ : (fun y => y i - x i) =O[𝓝 x] (fun y => ‖y - x‖) :=
    isBigO_of_le _ fun y => by
      rw [Real.norm_of_nonneg (norm_nonneg (y - x))]
      exact norm_le_pi_norm (y - x) i
  have h₂ : (fun y => J y - J x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (by simpa only [sub_self] using hJ.tendsto.sub (tendsto_const_nhds (x := J x)))
  have h := (h₁.mul_isLittleO h₂).congr_right (fun y => mul_one ‖y - x‖)
  apply (isLittleO_norm_right.1 h).congr_left
  intro y
  change _ = (y i - x i) * J y - (x i - x i) * J x - J x * (y i - x i)
  ring

private theorem derivative_of_coordinate_increments
    {f : (Fin N → ℝ) → ℝ} {g : Fin N → (Fin N → ℝ) → ℝ}
    (hg : ∀ i, Continuous (g i))
    (hI : ∀ i (z : Fin N → ℝ) (h : ℝ),
      f (z + h • Pi.single i 1) - f z =
        ∫ θ in (0 : ℝ)..h, g i (z + θ • Pi.single i 1))
    (x : Fin N → ℝ) :
    HasFDerivAt f (∑ i, coordinateMap i (g i x)) x := by
  classical
  suffices hs : ∀ s : Finset (Fin N),
      HasFDerivAt (fun y => f (move x y s)) (∑ i ∈ s, coordinateMap i (g i x)) x by
    simpa only [move_univ] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [move] using hasFDerivAt_const (𝕜 := ℝ) (f x) x
  | insert i s hi ih =>
    let J (y : Fin N → ℝ) :=
      ∫ t in (0 : ℝ)..1, g i (move x y s + (t * (y i - x i)) • Pi.single i 1)
    have hJ : Continuous J := by
      unfold J
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      have hm : Continuous (fun y => move x y s) :=
        continuous_const.add (continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).sub continuous_const).smul continuous_const)
      exact (hg i).comp (hm.comp continuous_fst |>.add
        ((continuous_snd.mul ((continuous_apply i).comp continuous_fst |>.sub continuous_const)).smul
          continuous_const))
    have hjx : J x = g i x := by simp [J, move_self]
    have hstep (y : Fin N → ℝ) :
        f (move x y (insert i s)) = (y i - x i) * J y + f (move x y s) := by
      have h := hI i (move x y s) (y i - x i)
      rw [show move x y (insert i s) = move x y s + (y i - x i) • Pi.single i 1 by
        simp only [move, Finset.sum_insert hi]; abel]
      rw [← sub_eq_iff_eq_add]
      rw [h]
      simpa only [J, smul_eq_mul, zero_mul, one_mul] using
        (intervalIntegral.smul_integral_comp_mul_right
          (fun t => g i (move x y s + t • Pi.single i 1)) (a := 0) (b := 1) (y i - x i)).symm
    rw [Finset.sum_insert hi]
    simpa only [hjx] using ((hasFDerivAt_mul_sub x i hJ.continuousAt).add ih).congr_of_eventuallyEq
      (Eventually.of_forall hstep)

/-- Continuous fields linked by coordinate increments give the stated number of derivatives.
The norm estimate uses a common bound for the fields at the evaluation point. -/
public theorem derivatives_of_increments (G : List (Fin N) → (Fin N → ℝ) → ℝ)
    {m : ℕ} (hC : ∀ α : List (Fin N), α.length ≤ m → Continuous (G α))
    (hI : ∀ α : List (Fin N), α.length < m → ∀ i (z : Fin N → ℝ) (h : ℝ),
      G α (z + h • Pi.single i 1) - G α z =
        ∫ θ in (0 : ℝ)..h, G (i :: α) (z + θ • Pi.single i 1)) :
    ContDiff ℝ m (G []) ∧ ∀ k ≤ m, ∀ z (B : ℝ), 0 ≤ B →
      (∀ α : List (Fin N), α.length ≤ m → |G α z| ≤ B) →
      ‖iteratedFDeriv ℝ k (G []) z‖ ≤ (N + 1 : ℝ) ^ k * B := by
  have hD (α : List (Fin N)) (ha : α.length < m) (z : Fin N → ℝ) :=
    derivative_of_coordinate_increments
      (fun i => hC (i :: α) (by simp only [List.length_cons]; omega)) (hI α ha) z
  have hAll (k : ℕ) : ∀ α : List (Fin N), α.length + k ≤ m →
      ContDiff ℝ k (G α) ∧ ∀ z (B : ℝ), 0 ≤ B →
        (∀ β : List (Fin N), β.length ≤ m → |G β z| ≤ B) →
        ‖iteratedFDeriv ℝ k (G α) z‖ ≤ (N + 1 : ℝ) ^ k * B := by
    induction k with
    | zero =>
      intro α ha
      refine ⟨contDiff_zero.2 (hC _ (by omega)), fun z B _ hB => ?_⟩
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul] using
        hB α (by omega)
    | succ k ih =>
      intro α ha
      have hlt : α.length < m := by omega
      have hf : fderiv ℝ (G α) = fun z => ∑ i, coordinateMap i (G (i :: α) z) :=
        funext fun z => (hD α hlt z).fderiv
      have hs (i : Fin N) := ih (i :: α) (by simp only [List.length_cons]; omega)
      have hd (i : Fin N) : ContDiff ℝ k (fun z => coordinateMap i (G (i :: α) z)) :=
        (coordinateMap i).contDiff.comp (hs i).1
      refine ⟨?_, ?_⟩
      · rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hf]
        exact ⟨fun z => (hD α hlt z).differentiableAt, by simp, ContDiff.sum fun i _ => hd i⟩
      · intro z B hB₀ hB
        rw [← norm_iteratedFDeriv_fderiv, hf, iteratedFDeriv_fun_sum_apply (fun i _ => (hd i).contDiffAt)]
        calc
          _ ≤ ∑ i : Fin N, ‖iteratedFDeriv ℝ k (fun z => coordinateMap i (G (i :: α) z)) z‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _i : Fin N, (N + 1 : ℝ) ^ k * B := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact ((coordinateMap i).norm_iteratedFDeriv_comp_left (hs i).1.contDiffAt
              le_rfl).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_coordinateMap_le i)).trans
                ((hs i).2 z B hB₀ hB))
          _ ≤ (N + 1 : ℝ) ^ (k + 1) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [pow_succ, mul_assoc, mul_left_comm]
            gcongr
            linarith
  exact ⟨(hAll m [] (by simp only [List.length_nil, zero_add, le_rfl])).1,
    fun k hk => (hAll k [] (by simpa only [List.length_nil, zero_add])).2⟩

end KPZ.Foundations.SmoothVersion
