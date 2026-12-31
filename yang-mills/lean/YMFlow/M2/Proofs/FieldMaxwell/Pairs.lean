module

public import YMFlow.M2.Proofs.FieldMaxwell.Flux
import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Torus.Torus01

/-!
# l.fieldmaxwell: the coefficients `𝔣_2((y,2),(y',2))[X,X]` and their moments

`Fv p = 𝔣_2((y,2),(y',2))[X,X]` for `p = (y,y')`; weighted summability, the translation sum
`K_𝔣((0,2),(z,2))[X,X] = Σ_y Fv(y, z+y)`, and the shear `(z,y) ↦ (y, z+y)`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.FieldMaxwell

open YMFlow

variable {N : ℕ}

/-- The pair of links `((y,2),(y',2))`. -/
@[expose] def g2 (p : Pt ℤ × Pt ℤ) : Fin 2 → Link ℤ := ![(p.1, (1 : Dir)), (p.2, (1 : Dir))]

theorem g2_inj : Function.Injective g2 := fun p q h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [g2, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq, and_true] at h0 h1
  exact Prod.ext h0 h1

/-- `Fv(y,y') = 𝔣_2((y,2),(y',2))[X,X]`. -/
@[expose] def Fv (f : (l : ℕ) → Form N l) (X : Lie N) (p : Pt ℤ × Pt ℤ) : ℝ := f 2 (g2 p) ![X, X]

/-- The base `1 + |y| + |y'|` of the weight. -/
@[expose] def bse (p : Pt ℤ × Pt ℤ) : ℝ := 1 + pdist p.1 0 + pdist p.2 0

theorem bse_pow_le_wt (p : Pt ℤ × Pt ℤ) {n : ℕ} (hn : n ≤ 4) : bse p ^ n ≤ wt (g2 p) :=
  base_pow_le_wt (g2 p) hn

theorem abs_fst_le_bse (p : Pt ℤ × Pt ℤ) : |((p.1 0 : ℤ) : ℝ)| ≤ bse p := by
  have := Lib.LatticeSym.abs_le_pdist p.1 0
  have : (0 : ℝ) ≤ pdist p.2 0 := Nat.cast_nonneg _
  unfold bse; linarith

theorem abs_snd_le_bse (p : Pt ℤ × Pt ℤ) : |((p.2 0 : ℤ) : ℝ)| ≤ bse p := by
  have := Lib.LatticeSym.abs_le_pdist p.2 0
  have : (0 : ℝ) ≤ pdist p.1 0 := Nat.cast_nonneg _
  unfold bse; linarith

theorem one_le_bse (p : Pt ℤ × Pt ℤ) : 1 ≤ bse p := by
  have : (0 : ℝ) ≤ pdist p.1 0 := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ pdist p.2 0 := Nat.cast_nonneg _
  unfold bse; linarith

theorem abs_Fv_le {f : (l : ℕ) → Form N l} {X : Lie N} (hX : ‖X‖ = 1) (p : Pt ℤ × Pt ℤ) :
    |Fv f X p| ≤ ‖f 2 (g2 p)‖ := by
  have := abs_vec2_le (f 2 (g2 p)) X X
  rw [hX, mul_one, mul_one, Real.norm_eq_abs] at this
  exact this

/-- Weighted summability of the family `Fv`. -/
theorem summable_Fv {f : (l : ℕ) → Form N l} (hf : IsDensity f) {X : Lie N} (hX : ‖X‖ = 1)
    {n : ℕ} (hn : n ≤ 4) {C : ℝ} (hC : 0 ≤ C) {u : Pt ℤ × Pt ℤ → ℝ}
    (hu : ∀ p, |u p| ≤ C * bse p ^ n * |Fv f X p|) : Summable u := by
  refine summable_of_le_wt hf g2_inj C (fun p => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_Fv_le (f := f) hX p
  have h2 := bse_pow_le_wt p hn
  have h3 : 0 ≤ bse p ^ n := pow_nonneg (by linarith [one_le_bse p]) n
  calc |u p| ≤ C * bse p ^ n * |Fv f X p| := hu p
    _ ≤ C * wt (g2 p) * ‖f 2 (g2 p)‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) h1 (abs_nonneg _)
          (mul_nonneg hC (wt_nonneg _))
    _ = _ := by ring

theorem shear_apply (q : Pt ℤ × Pt ℤ) : Lib.Torus.shiftEquiv_F2_1 q = (q.2, q.1 + q.2) := rfl

theorem shear_diff (q : Pt ℤ × Pt ℤ) :
    (((Lib.Torus.shiftEquiv_F2_1 q).2 0 : ℤ) : ℝ) - (((Lib.Torus.shiftEquiv_F2_1 q).1 0 : ℤ) : ℝ) = ((q.1 0 : ℤ) : ℝ) := by
  simp [shear_apply]

/-- `K_𝔣((0,2),(z,2))[X,X] = Σ_y 𝔣_2((y,2),(z+y,2))[X,X]`. -/
theorem kappa_eq {f : (l : ℕ) → Form N l} (hf : IsDensity f) (X : Lie N) (z : Pt ℤ) :
    densityForm f ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![X, X] =
      ∑' y : Pt ℤ, Fv f X (Lib.Torus.shiftEquiv_F2_1 (z, y)) := by
  have e1 : (fun x : Pt ℤ => f 2 (fun i =>
      ((![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] : Fin 2 → Link ℤ) i).shiftBy x)) =
      fun x => f 2 (g2 (-x, z - x)) := by
    funext x
    congr 1
    funext i
    fin_cases i <;> simp [g2, Link.shiftBy]
  have hinj : Function.Injective (fun x : Pt ℤ => g2 (-x, z - x)) := fun x x' h => by
    have := congrArg Prod.fst (g2_inj h)
    simpa using this
  have hn : Summable fun x : Pt ℤ => ‖f 2 (g2 (-x, z - x))‖ := by
    refine Summable.of_nonneg_of_le (fun x => ContinuousMultilinearMap.opNorm_nonneg _)
      (fun x => ?_) ((summable_wt hf).comp_injective hinj)
    exact le_mul_of_one_le_left (ContinuousMultilinearMap.opNorm_nonneg _) (one_le_wt _)
  have hs : Summable fun x : Pt ℤ => f 2 (g2 (-x, z - x)) :=
    Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) hn
  unfold densityForm
  rw [e1, ← (ContinuousMultilinearMap.hasSum_eval hs.hasSum ![X, X]).tsum_eq,
    ← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun y => ?_
  simp [Fv, shear_apply]

end YMFlow.M2.Proofs.FieldMaxwell
