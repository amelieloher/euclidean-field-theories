module

public import SigmaModel.Proofs.Obs.Window.LogDet
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Spectral
public import SigmaModel.Statements.Exp.Weights

/-!
# Uniform bounds on window normalizations for MarkedValue (L1572–L1575)

The scalar resolvent proof and spectral diagonalization are adapted from the sigma-model
repository, SigmaModel/Proofs/Bg/Gauss/Algebra/LogDet.lean.

-/

public section

namespace SigmaModel.MarkedValue

open Matrix Finset MeasureTheory Set Filter Topology
open scoped Matrix

private theorem scalar_log (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => (1 + v)⁻¹ - (a + v)⁻¹) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), (1 + v)⁻¹ - (a + v)⁻¹) = Real.log a := by
  let f := fun v : ℝ => Real.log (1 + v) - Real.log (a + v)
  have hd (v : ℝ) (hv : v ∈ Ici (0 : ℝ)) :
      HasDerivAt f ((1 + v)⁻¹ - (a + v)⁻¹) v := by
    have hv' : 0 ≤ v := hv
    have h₁ := (Real.hasDerivAt_log (x := 1 + v) (by positivity)).comp v
      ((hasDerivAt_id v).const_add 1)
    have h₂ := (Real.hasDerivAt_log (x := a + v) (by positivity)).comp v
      ((hasDerivAt_id v).const_add a)
    simpa [f, Function.comp_def, Pi.sub_def] using h₁.sub h₂
  have ht : Tendsto f atTop (𝓝 0) := by
    have ha' : Tendsto (fun v : ℝ => a + v) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    have hinv : Tendsto (fun v : ℝ => (a + v)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ha'
    have hr : Tendsto (fun v : ℝ => 1 + (1 - a) * (a + v)⁻¹) atTop (𝓝 1) := by
      simpa using (hinv.const_mul (1 - a)).const_add 1
    have hl := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hr
    rw [Real.log_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    have h₁ : 0 < 1 + v := by positivity
    have h₂ : 0 < a + v := by positivity
    dsimp [f]
    rw [← Real.log_div h₁.ne' h₂.ne']
    congr 1
    field_simp; ring
  have hzero : 0 - f 0 = Real.log a := by simp [f]
  rcases le_total 1 a with h | h
  · have hs (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : 0 ≤ (1 + v)⁻¹ - (a + v)⁻¹ := by
      have hv' : 0 < v := hv
      exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith))
    exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hs ht,
      (integral_Ioi_of_hasDerivAt_of_nonneg' hd hs ht).trans hzero⟩
  · have hs (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : (1 + v)⁻¹ - (a + v)⁻¹ ≤ 0 := by
      have hv' : 0 < v := hv
      exact sub_nonpos.mpr ((inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith))
    exact ⟨integrableOn_Ioi_deriv_of_nonpos' hd hs ht,
      (integral_Ioi_of_hasDerivAt_of_nonpos' hd hs ht).trans hzero⟩

private theorem precision_budget {V : Type} [DecidableEq V] {A d : V → V → ℝ}
    {K r D : ℝ} (hd : IsSiteDist d D)
    (hA : IsWindowPrecision A d K⁻¹ K K⁻¹ r) (S : Finset V) :
    ObsWindow.MatrixBudget (fun i j : S => d i j) K⁻¹ (ObsWindow.precision A S 0) K := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [ObsWindow.precision, zero_smul, add_zero, Matrix.of_apply, ← Real.norm_eq_abs]
    rw [ObsWindow.sum_sites S (fun j => Real.exp (K⁻¹ * d i j) * ‖A i j‖)]
    exact ((hA.bound.1 i).1.sum_le_tsum S (fun _ _ => by positivity)).trans (hA.bound.1 i).2
  · intro i
    simp only [ObsWindow.precision, zero_smul, add_zero, transpose_apply, Matrix.of_apply,
      ← Real.norm_eq_abs]
    rw [ObsWindow.sum_sites S (fun j => Real.exp (K⁻¹ * d i j) * ‖A j i‖)]
    simp_rw [hd.symm i]
    exact ((hA.bound.2 i).1.sum_le_tsum S (fun _ _ => by positivity)).trans (hA.bound.2 i).2

private theorem diagonal_log_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hB : Bg.MatrixInSpectralInterval K⁻¹ K B) (i : ι) :
    |∫ v in Ioi (0 : ℝ), ((B + v • (1 : Matrix ι ι ℝ))⁻¹) i i - (1 + v)⁻¹| ≤ K := by
  let a := hB.1.eigenvalues
  let V := hB.1.eigenvectorUnitary
  let U : Matrix ι ι ℝ := V
  have hU : U * star U = 1 := Unitary.coe_mul_star_self V
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self V
  have hdiag : B = U * diagonal a * star U := by
    simpa [a, V, U, Unitary.conjStarAlgAut_apply] using hB.1.spectral_theorem
  let w := fun j => U i j * U i j
  have hw : ∑ j, w j = 1 := by
    simpa [w, Matrix.mul_apply, Matrix.star_apply] using congrFun (congrFun hU i) i
  have ha (j : ι) := Bg.InverseSqrtEstimates.eigenvalue_bounds hB j
  have ha' (j : ι) : 0 < a j := (inv_pos.mpr (zero_lt_one.trans_le hK)).trans_le (ha j).1
  have hlog (j : ι) : |Real.log (a j)| ≤ K := by
    have h₁ : Real.log (a j) ≤ K :=
      (Real.log_le_sub_one_of_pos (ha' j)).trans (by linarith [(ha j).2])
    have h₂ : Real.log (a j)⁻¹ ≤ K := by
      have h := (inv_le_inv₀ (ha' j) (inv_pos.mpr (zero_lt_one.trans_le hK))).mpr (ha j).1
      rw [inv_inv] at h
      have h' : (a j)⁻¹ ≤ K := h
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr (ha' j))).trans (by linarith)
    rw [Real.log_inv] at h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩
  have hinv (v : ℝ) (hv : 0 < v) :
      (B + v • (1 : Matrix ι ι ℝ))⁻¹ = U * diagonal (fun j => (a j + v)⁻¹) * star U := by
    have hshift : B + v • (1 : Matrix ι ι ℝ) = U * diagonal (fun j => a j + v) * star U := by
      have hc : diagonal (fun _ : ι => v) = v • (1 : Matrix ι ι ℝ) := by
        rw [← diagonal_one, ← diagonal_smul]
        congr 1
        funext j
        simp
      rw [← diagonal_add a (fun _ => v), Matrix.mul_add, Matrix.add_mul, ← hdiag, hc,
        mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hU]
    have hD : diagonal (fun j => a j + v) * diagonal (fun j => (a j + v)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      exact mul_inv_cancel₀ (add_pos (ha' j) hv).ne'
    apply inv_eq_right_inv
    rw [hshift]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU', Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _) (diagonal _), hD, Matrix.one_mul, hU]
  have hf (j : ι) := scalar_log (a j) (ha' j)
  have he : EqOn (fun v : ℝ => ((B + v • (1 : Matrix ι ι ℝ))⁻¹) i i - (1 + v)⁻¹)
      (fun v => ∑ j, -(w j * ((1 + v)⁻¹ - (a j + v)⁻¹))) (Ioi 0) := by
    intro v hv
    dsimp only
    rw [hinv v hv]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    rw [show (∑ j, -(w j * ((1 + v)⁻¹ - (a j + v)⁻¹))) =
      (∑ j, w j * (a j + v)⁻¹) - (∑ j, w j) * (1 + v)⁻¹ by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring, hw, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by dsimp [w]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_finsetSum]
  · simp_rw [integral_neg, integral_const_mul, (hf _).2]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hw₀ (j : ι) : 0 ≤ w j := mul_self_nonneg _
    simp only [abs_neg, abs_mul, abs_of_nonneg (hw₀ _)]
    calc
      _ ≤ ∑ j, w j * K := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hlog j) (mul_self_nonneg _)
      _ = K := by rw [← Finset.sum_mul, hw, one_mul]
  · exact fun j _ => ((hf j).1.const_mul _).neg

theorem window_log_bound {V : Type} [DecidableEq V] {A d : V → V → ℝ}
    {K r D : ℝ} (hK : 1 ≤ K) (hd : IsSiteDist d D)
    (hA : IsWindowPrecision A d K⁻¹ K K⁻¹ r) {S : Finset V} {x : V}
    (hr : 0 ≤ r) (hx : x ∈ S) :
    |windowLog A d S r x| ≤ K := by
  have hx' := ObsWindow.window_self hd hr hx
  let W := window d S r x
  let B := ObsWindow.precision A W 0
  have hP := ObsWindow.precision_posDef hA (inv_pos.mpr (zero_lt_one.trans_le hK)) W 0 le_rfl
  have hB : Bg.MatrixInSpectralInterval K⁻¹ K B := by
    refine ⟨hP.isHermitian, fun f => ⟨?_, ?_⟩⟩
    · simpa only [B, add_zero, dotProduct] using ObsWindow.precision_coercive hA W 0 f
    · exact (le_abs_self _).trans (ObsWindow.abs_quad_le (precision_budget hd hA W)
        (inv_nonneg.mpr (zero_le_one.trans hK)) (fun i j => hd.nonneg i j) f)
  unfold windowLog
  simp_rw [ObsWindow.windowInv_apply hx' hx']
  have he (v : ℝ) : ObsWindow.precision A W v = B + v • (1 : Matrix W W ℝ) := by
    simp [ObsWindow.precision, B]
  have hfun : (fun v => (ObsWindow.precision A W v)⁻¹ ⟨x, hx'⟩ ⟨x, hx'⟩ - (1 + v)⁻¹) =
      (fun v => (B + v • (1 : Matrix W W ℝ))⁻¹ ⟨x, hx'⟩ ⟨x, hx'⟩ - (1 + v)⁻¹) := by
    funext v
    rw [he]
  rw [hfun]
  exact diagonal_log_bound B hK hB ⟨x, hx'⟩

end SigmaModel.MarkedValue

