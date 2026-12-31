module

public import SigmaModel.Statements.Screen.Fixed
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# Scalar duality for fixing spins
The smooth test functional and the graph minimum used by `ScreenFixDual` and
`ScreenFix` at L5816–L5825.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.ScreenFixing

open Bg FormCalc

variable {ι : Type} {n : ℕ}

/-- A continuous density on the compact spin configurations has finite mass. -/
theorem finite_withDensity (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    {J : Config ι n → ℝ} (hJ : Continuous J) :
    IsFiniteMeasure (ν.withDensity fun q => ENNReal.ofReal (J q)) := by
  obtain ⟨C, hC⟩ := (isCompact_range hJ).bddAbove
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ q, ENNReal.ofReal (J q) ∂ν) ≤ ∫⁻ _, ENNReal.ofReal C ∂ν := by
      exact lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hC ⟨q, rfl⟩)
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)

variable [Fintype ι]

private theorem isClass_funCls {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    {G : Config ι n → ℝ} (hG : Continuous G) :
    IsClass (funCls ν G) (fun q => funArr (G q)) := by
  apply (FieldClass.proof ℝ ι n 0 ν).1
  · have hc : Continuous (fun q => arr (funArr (G q) : Idx ι n 0 → ℝ)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Idx ι n 0 => ℝ)).comp
      apply continuous_pi
      intro I
      exact continuous_const.mul hG
    exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Filter.Eventually.of_forall fun q =>
      ⟨fun _ k => Fin.elim0 k, fun _ k => Fin.elim0 k⟩

/-- The degree-zero dual functional is an integral of the pointwise test expression. -/
theorem fibreDual_integral (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (w : ι → ℝ) {G : Config ι n → ℝ} (hG : Continuous G) (a : Smooth ℝ ι n 0) :
    fibreDual ν w (fun q => funArr (G q)) a =
      ∫ q, (2 * G q * a.val q default - (a.val q default) ^ 2 -
        ∑ I, (a.ext w q I) ^ 2) ∂ν := by
  obtain ⟨ha, hd, _⟩ := (SmoothFormClass.proof ℝ ι n 0 a w).2.2 ν
  let h₀ := (FieldClass.proof ℝ ι n 0 ν).2.1
  let h₁ := (FieldClass.proof ℝ ι n 1 ν).2.1
  obtain ⟨hi, he⟩ := h₀ _ _ _ _ (isClass_funCls hG) ha
  obtain ⟨hia, hea⟩ := h₀ _ _ _ _ ha ha
  obtain ⟨hid, hed⟩ := h₁ _ _ _ _ hd hd
  simp only [Fintype.sum_unique, RCLike.conj_to_real, funArr] at hi he hia hea
  simp only [RCLike.conj_to_real] at hid hed
  rw [fibreDual, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change 2 * ⟪funCls ν G, cls ν a.val⟫_ℝ - _ - _ = _
  rw [he, hea, hed]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    RCLike.ofReal_one, one_mul]
  simp_rw [pow_two, mul_assoc]
  rw [← integral_const_mul, ← integral_sub (hi.const_mul 2) hia]
  exact (integral_sub ((hi.const_mul 2).sub hia) hid).symm

/-- Each smooth scalar test gives a lower bound for the graph minimum. -/
theorem fibreDual_le_minCost (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (w : ι → ℝ) (G : Config ι n → ℝ) (a : Smooth ℝ ι n 0) :
    fibreDual ν w (fun q => funArr (G q)) a ≤ minCost w (funCls ν G) := by
  let A := extGraph ℝ ν w 0
  let U := funCls ν G
  let P := minPair A U
  let B := WithLp.toLp 2 (cls ν a.val, cls ν (a.ext w))
  have hB : B ∈ A := (SmoothFormClass.proof ℝ ι n 0 a w).2.2 ν |>.2.2
  obtain ⟨hres, _, hcost, _⟩ := MinPairResidual.proof ℝ _ _ A U
  have hs := (ResidualSquares.proof ℝ _ _ A 1 U P.fst P.snd one_pos hres).1 B hB
  rw [← hcost] at hs
  have hn : 0 ≤ ‖P.fst - B.fst‖ ^ 2 + (1 : ℝ)⁻¹ * ‖(1 : ℝ) • P.snd - B.snd‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by simp) (sq_nonneg _))
  have h := sub_nonneg.mp (hs ▸ hn)
  have hfst : B.fst = cls ν a.val := rfl
  have hsnd : B.snd = cls ν (a.ext w) := rfl
  simpa only [minCost, fibreDual, funCls, HilbertResidual.dual, inv_one, one_mul,
    hfst, hsnd, U, A] using h

/-- The graph projection is contractive, uniformly over the speeds. -/
theorem minCost_bounds (w : ι → ℝ) {ν : Measure (Config ι n)}
    (U : FormSp ℝ ν 0) : 0 ≤ minCost w U ∧ minCost w U ≤ ‖U‖ ^ 2 := by
  refine ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) ?_ _⟩
  unfold minPair
  exact (Submodule.norm_starProjection_apply_le _ _).trans_eq (by simp)

private theorem ext_zeroDegree (a : Smooth ℝ ι n 0) (w : ι → ℝ)
    (q : Config ι n) (I : Idx ι n 1) :
    a.ext w q I = w (I 0).1 * a.ext (fun _ => 1) q I := by
  simp [Smooth.ext]

/-- The scalar dual functional depends on the speeds through their squares. -/
theorem fibreDual_speed_formula (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (w : ι → ℝ) {G : Config ι n → ℝ} (hG : Continuous G) (a : Smooth ℝ ι n 0) :
    fibreDual ν w (fun q => funArr (G q)) a =
      (∫ q, (2 * G q * a.val q default - (a.val q default) ^ 2) ∂ν) -
      ∑ I, (w (I (0 : Fin 1)).1) ^ 2 *
        ∫ q, (a.ext (fun _ => 1) q I) ^ 2 ∂ν := by
  rw [fibreDual_integral ν w hG]
  have ha := (SmoothFormClass.proof ℝ ι n 0 a w).2.1
  have hd : Continuous (a.ext (fun _ => 1)) := by
    rw [← Smooth.val_d]
    exact (SmoothFormClass.proof ℝ ι n 1 _ w).2.1
  have h₁ : Integrable (fun q => 2 * G q * a.val q default - a.val q default ^ 2) ν :=
    (show Continuous (fun q => 2 * G q * a.val q default - a.val q default ^ 2) from
      ((continuous_const.mul hG).mul ((continuous_apply _).comp ha)).sub
        (((continuous_apply _).comp ha).pow _)
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ (I : Idx ι n 1) : Integrable
      (fun q => w (I 0).1 ^ 2 * (a.ext (fun _ => 1) q I) ^ 2) ν :=
    (continuous_const.mul (((continuous_apply I).comp hd).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [ext_zeroDegree a w, mul_pow]
  rw [integral_sub h₁ (integrable_finsetSum _ fun I _ => h₂ I), integral_finsetSum _]
  · simp only [integral_const_mul]
  · exact fun I _ => h₂ I

end SigmaModel.ScreenFixing
