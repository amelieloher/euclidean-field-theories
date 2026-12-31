module

public import SigmaModel.Proofs.Step.PolynomialSums.Dot
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! Bounds on the chart vectors in `FormalPolynomialSums` (L1904–L1927, L1943, L1962). -/

public section

namespace SigmaModel.PolynomialSums

variable {X X' : Type}

theorem uniform_vec_reindex {ι κ : Type*} {U : ι → FormalVec X X'}
    (hU : UniformVec U) (f : κ → ι) : UniformVec (fun k => U (f k)) :=
  uniform_reindex hU (fun p : κ × Leg X X' => (f p.1, p.2))

theorem uniform_vec_add {ι : Type*} {U V : ι → FormalVec X X'}
    (hU : UniformVec U) (hV : UniformVec V) : UniformVec (fun i => U i + V i) :=
  uniform_add hU hV

theorem uniform_vec_sub {ι : Type*} {U V : ι → FormalVec X X'}
    (hU : UniformVec U) (hV : UniformVec V) : UniformVec (fun i => U i - V i) :=
  uniform_sub hU hV

theorem uniform_vec_neg {ι : Type*} {U : ι → FormalVec X X'}
    (hU : UniformVec U) : UniformVec (fun i => -U i) :=
  uniform_neg hU

theorem uniform_vec_smul {ι : Type*} {U : ι → FormalVec X X'} {F : ι → Formal X X'}
    (hF : Uniform F) (hU : UniformVec U) : UniformVec (fun i => F i • U i) :=
  uniform_mul (uniform_reindex hF Prod.fst) hU

theorem uniform_legVec {ι : Type*} (a : ι → Leg X X') :
    UniformVec (fun i => legVec (a i)) := by
  classical
  intro j m
  refine ⟨|MvPowerSeries.coeff m (PowerSeries.coeff j (1 : Formal X X'))|,
    abs_nonneg _, fun p => ?_⟩
  change |MvPowerSeries.coeff m (PowerSeries.coeff j (legVec (a p.1) p.2))| ≤ _
  by_cases h : p.2 = a p.1
  · simp [legVec, h]
  · simp [legVec, Pi.single_eq_of_ne h]

private theorem uniform_pow {ι : Type*} {F : ι → Formal X X'} (hF : Uniform F) (n : ℕ) :
    Uniform (fun i => F i ^ n) := by
  simpa using uniform_prod (Finset.univ : Finset (Fin n)) (fun _ => F) (fun _ _ => hF)

theorem uniform_sqrt {ι : Type*} {F : ι → Formal X X'} (hF : Uniform F) :
    Uniform (fun i => formalSqrt (F i)) := by
  unfold formalSqrt
  apply uniform_sub
  · apply uniform_sub
    · exact uniform_sub (uniform_const 1) (uniform_smul hF (bounded_const _))
    · exact uniform_smul (uniform_pow hF 2) (bounded_const _)
  · exact uniform_smul (uniform_pow hF 3) (bounded_const _)

theorem uniform_tang {ι : Type*} {U V : ι → FormalVec X X'}
    (hU : UniformVec U) (hV : UniformVec V) :
    UniformVec (fun i => formalTang (U i) (V i)) :=
  uniform_vec_sub hV (uniform_vec_smul (uniform_dot hU hV) hU)

/-- Applying a kernel with bounded absolute row sums preserves the coefficient bounds. -/
theorem uniform_kernel {ι κ : Type} {A : κ → ι → ℝ} {U : ι → FormalVec X X'}
    (hA : ObsFold.AbsBound A) (hU : UniformVec U) :
    UniformVec (kerVec A U) := by
  obtain ⟨R, _, hR, _, hA⟩ := hA
  have hrow (x : κ) : Summable (fun y => |A x y|) ∧ (∑' y, |A x y|) ≤ R := by
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using hA.1 x
  intro j m
  obtain ⟨C, hC, hU⟩ := hU j m
  refine ⟨R * C, mul_nonneg hR hC, fun p => ?_⟩
  change |MvPowerSeries.coeff m (PowerSeries.coeff j (kerVec A U p.1 p.2))| ≤ _
  rw [kerVec, formalSum, PowerSeries.coeff_mk]
  change |∑' y, MvPowerSeries.coeff m (PowerSeries.coeff j (A p.1 y • U y p.2))| ≤ _
  simp only [PowerSeries.coeff_smul, MvPowerSeries.coeff_smul]
  have hle (y : ι) :
      |A p.1 y * MvPowerSeries.coeff m (PowerSeries.coeff j (U y p.2))| ≤ |A p.1 y| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hU (y, p.2)) (abs_nonneg _)
  have hs := (hrow p.1).1.mul_right C
  have hab := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  calc
    _ ≤ ∑' y, |A p.1 y * MvPowerSeries.coeff m (PowerSeries.coeff j (U y p.2))| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm
          (f := fun y => A p.1 y * MvPowerSeries.coeff m (PowerSeries.coeff j (U y p.2)))
          (by simpa only [Real.norm_eq_abs] using hab)
    _ ≤ ∑' y, |A p.1 y| * C := hab.tsum_le_tsum hle hs
    _ = (∑' y, |A p.1 y|) * C := tsum_mul_right
    _ ≤ R * C := mul_le_mul_of_nonneg_right (hrow p.1).2 hC

theorem uniform_outSpin : UniformVec (outSpin : X' → FormalVec X X') := by
  unfold outSpin
  apply uniform_vec_add
  · apply uniform_vec_smul _ (uniform_legVec fun _ => .pole)
    apply uniform_sqrt
    apply uniform_mul (uniform_const _)
    exact uniform_letter (fun y => .out y) (fun y => .out y)
  · exact uniform_vec_smul (uniform_const _) (uniform_legVec Leg.out)

end SigmaModel.PolynomialSums
