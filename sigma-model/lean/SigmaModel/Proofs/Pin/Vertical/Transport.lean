module

public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.FormCalc.Labels.PinProjections
public import SigmaModel.Proofs.Pin.Vertical.MatrixNorm

/-! PinVerticalTransport, L4626–L4629. Projection and shortest rotation agree
on the old tangent plane to second order in the chord. -/

public section

open scoped Matrix Matrix.Norms.Frobenius
namespace SigmaModel
namespace PinVertical

open Matrix Bg Bg.Shortest

private theorem spin_dot {n : ℕ} (a b : Amb n) :
    a ⬝ᵥ b = inner ℝ a b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rw [star_trivial, dotProduct_comm]

private theorem rotation_matrix {n : ℕ} (a b : Amb n) :
    spinMatrix (shortestRotation a b) =
      1 - (1 + inner ℝ a b)⁻¹ • vecMulVec (a + b) (a + b) +
        (2 : ℝ) • vecMulVec b a := by
  ext i j
  simp [spinMatrix, rotation_apply, EuclideanSpace.inner_single_right, Matrix.one_apply,
    vecMulVec_apply, Pi.add_apply, mul_assoc]
  ring

private theorem projection_rotation_rank {n : ℕ} (a b : Fin n → ℝ)
    (hb : b ⬝ᵥ b = 1) (c : ℝ) (hc : a ⬝ᵥ b = c)
    (hc₀ : 0 < 1 + c) :
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec b b
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec a a
    let O : Matrix (Fin n) (Fin n) ℝ :=
      1 - (1 + c)⁻¹ • vecMulVec (a + b) (a + b) + (2 : ℝ) • vecMulVec b a
    P * O = O - vecMulVec b a ∧
    P * Q - P * O = (1 + c)⁻¹ • vecMulVec (a - c • b) (b - c • a) := by
  intro P Q O
  have hba : b ⬝ᵥ a = c := (dotProduct_comm ..).trans hc
  have hrow : b ᵥ* O = a := by
    simp only [O, vecMul_add, vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec,
      dotProduct_add, hba, hb, smul_smul, mul_one]
    rw [add_comm c 1, inv_mul_cancel₀ (ne_of_gt hc₀), one_smul]
    module
  have hPO : P * O = O - vecMulVec b a := by
    simp only [P, sub_mul, one_mul, vecMulVec_mul, hrow]
  refine ⟨hPO, ?_⟩
  rw [hPO]
  simp only [P, Q, O, sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul_vecMulVec, hba]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [ne_of_gt hc₀]
  ring

private theorem tangent_dot_sq {n : ℕ} (a b : Fin n → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (c : ℝ) (hc : a ⬝ᵥ b = c) :
    (a - c • b) ⬝ᵥ (a - c • b) = 1 - c ^ 2 := by
  have hba : b ⬝ᵥ a = c := (dotProduct_comm ..).trans hc
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    ha, hb, hc, hba, smul_eq_mul]
  ring

private theorem rank_difference_norm {n : ℕ} (a b : Fin n → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (c : ℝ) (hc : a ⬝ᵥ b = c)
    (hc₀ : 0 < 1 + c) (hc₁ : c ≤ 1) :
    ‖(1 + c)⁻¹ • vecMulVec (a - c • b) (b - c • a)‖ = 1 - c := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hc₁)).mp
  rw [norm_smul, mul_pow, frobenius_norm_vecMulVec_sq,
    tangent_dot_sq a b ha hb c hc, tangent_dot_sq b a hb ha c ((dotProduct_comm ..).trans hc)]
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc₀)]
  field_simp [ne_of_gt hc₀]
  ring

private theorem rotation_norm {n : ℕ} (a b : Sph n)
    (hc : -1 < inner ℝ (a : Amb n) (b : Amb n)) :
    ‖spinMatrix (shortestRotation (a : Amb n) (b : Amb n))‖ = Real.sqrt n := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  rw [Finset.sum_comm]
  have hcol (j : Fin n) :
      (∑ i, ‖spinMatrix (shortestRotation (a : Amb n) (b : Amb n)) i j‖ ^ 2) = 1 := by
    change (∑ i, ‖shortestRotation (a : Amb n) (b : Amb n) (EuclideanSpace.single j 1) i‖ ^ 2) = 1
    rw [← EuclideanSpace.norm_sq_eq, (ShortestRotation.proof n a b hc).1]
    simp
  simp_rw [hcol]
  simp

private theorem conjugation_projection {n : ℕ} (q V : Sph n)
    (h O : Matrix (Fin n) (Fin n) ℝ) (hh : hᵀ = -h) :
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (q : Amb n) (q : Amb n)
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (V : Amb n) (V : Amb n)
    FormCalc.verticalPart q (FormCalc.verticalPart V h) -
      FormCalc.verticalPart q (O * h * Oᵀ) =
        (P * Q) * h * (P * Q)ᵀ - (P * O) * h * (P * O)ᵀ := by
  intro P Q
  have hOh : (O * h * Oᵀ)ᵀ = -(O * h * Oᵀ) := by
    simp only [transpose_mul, transpose_transpose, hh, mul_neg, neg_mul, mul_assoc]
  have hP : Pᵀ = P := by simp [P, transpose_sub, transpose_vecMulVec]
  have hQ : Qᵀ = Q := by simp [Q, transpose_sub, transpose_vecMulVec]
  have hv := FormCalc.PinProjections.proof n V h hh
  have hvq := FormCalc.PinProjections.proof n q (FormCalc.verticalPart V h) hv.2.1
  have hvo := FormCalc.PinProjections.proof n q (O * h * Oᵀ) hOh
  rw [hvq.2.2.2.2.1, hvo.2.2.2.2.1, hv.2.2.2.2.1]
  change P * (Q * h * Q) * P - P * (O * h * Oᵀ) * P = _
  simp only [transpose_mul, hP, hQ, mul_assoc]

private theorem projection_factor_bounds {n : ℕ} (q V : Sph n)
    (hc : -1 < inner ℝ (V : Amb n) (q : Amb n)) :
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (q : Amb n) (q : Amb n)
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (V : Amb n) (V : Amb n)
    let O := spinMatrix (shortestRotation (V : Amb n) (q : Amb n))
    ‖P * Q - P * O‖ = dist q V ^ 2 / 2 ∧
      ‖P * Q‖ + ‖P * O‖ ≤ 2 * (Real.sqrt n + 1) + 2 := by
  intro P Q O
  let a : Fin n → ℝ := (V : Amb n)
  let b : Fin n → ℝ := (q : Amb n)
  let c := inner ℝ (V : Amb n) (q : Amb n)
  have ha : a ⬝ᵥ a = 1 := (spin_dot (V : Amb n) (V : Amb n)).trans (inner_self_spin V)
  have hb : b ⬝ᵥ b = 1 := (spin_dot (q : Amb n) (q : Amb n)).trans (inner_self_spin q)
  have hab : a ⬝ᵥ b = c := spin_dot (V : Amb n) (q : Amb n)
  have hc₀ : 0 < 1 + c := by dsimp [c]; linarith
  have hc₁ : c ≤ 1 := by
    dsimp [c]
    simpa [norm_spin] using real_inner_le_norm (V : Amb n) (q : Amb n)
  have hO : O =
      1 - (1 + c)⁻¹ • vecMulVec (a + b) (a + b) + (2 : ℝ) • vecMulVec b a :=
    rotation_matrix (V : Amb n) (q : Amb n)
  have hPO : P * O = O - vecMulVec b a := by
    rw [hO]
    exact (projection_rotation_rank a b hb c hab hc₀).1
  have hD : ‖P * Q - P * O‖ = 1 - c := by
    rw [hO, (projection_rotation_rank a b hb c hab hc₀).2]
    exact rank_difference_norm a b ha hb c hab hc₀ hc₁
  have hchord : dist q V ^ 2 = 2 - 2 * c := by
    rw [dist_comm q V, chord_sq]
  have hba : ‖vecMulVec b a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [frobenius_norm_vecMulVec_sq, ha, hb]
    norm_num
  have hBn : ‖P * O‖ ≤ Real.sqrt n + 1 := calc
    _ = ‖O - vecMulVec b a‖ := congrArg norm hPO
    _ ≤ ‖O‖ + ‖vecMulVec b a‖ := norm_sub_le _ _
    _ = _ := congrArg₂ (· + ·) (rotation_norm V q hc) hba
  have hAn : ‖P * Q‖ ≤ 1 - c + (Real.sqrt n + 1) := calc
    ‖P * Q‖ = ‖P * Q - P * O + P * O‖ := by rw [sub_add_cancel]
    _ ≤ ‖P * Q - P * O‖ + ‖P * O‖ := norm_add_le _ _
    _ ≤ _ := by rw [hD]; exact add_le_add_right hBn _
  exact ⟨by rw [hD, hchord]; ring, by linarith⟩

end PinVertical

open PinVertical in
theorem PinVerticalTransport.proof : PinVerticalTransport.Stmt := by
  intro n
  let K : ℝ := 2 * (Real.sqrt n + 1) + 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 2, by positivity, ?_⟩
  intro q V hc h hh
  dsimp only
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec (q : Amb n) (q : Amb n)
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec (V : Amb n) (V : Amb n)
  let O := Bg.spinMatrix (Bg.shortestRotation (V : Amb n) (q : Amb n))
  rw [conjugation_projection q V h O hh]
  change soNormSq ((P * Q) * h * (P * Q)ᵀ - (P * O) * h * (P * O)ᵀ) ≤ _
  obtain ⟨hD, hB⟩ := projection_factor_bounds q V hc
  change ‖P * Q - P * O‖ = dist q V ^ 2 / 2 at hD
  change ‖P * Q‖ + ‖P * O‖ ≤ K at hB
  have hbound : ‖(P * Q) * h * (P * Q)ᵀ - (P * O) * h * (P * O)ᵀ‖ ≤
      dist q V ^ 2 * K * ‖h‖ := by
    refine (frobenius_conjugation_sub_le (P * Q) (P * O) h).trans ?_
    rw [hD]
    gcongr
    linarith [sq_nonneg (dist q V)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [frobenius_norm_sq_eq_two_soNormSq, mul_pow, mul_pow,
    frobenius_norm_sq_eq_two_soNormSq] at hsq
  nlinarith only [hsq]

end SigmaModel
