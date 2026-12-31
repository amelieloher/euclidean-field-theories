module

public import SigmaModel.Proofs.FieldLimit.KineticWeight.Profiles
public import SigmaModel.Statements.FieldLimit.Observed

/-! Second-moment contraction and evenness of the kinetic kernel, L8062–L8065. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldKineticWeight

/-- The absolute fifth moment controls all lower absolute moments. -/
theorem lower_moment {K : Lattice → ℝ}
    (hK : Summable (fun v => |K v| * (1 + Bg.latticeRadius v)^5))
    (j : ℕ) (hj : j ≤ 5) :
    Summable (fun v => |K v| * Bg.latticeRadius v ^ j) := by
  apply Summable.of_nonneg_of_le (fun v => by unfold Bg.latticeRadius; positivity) _ hK
  intro v
  have hr : 0 ≤ Bg.latticeRadius v := norm_nonneg _
  gcongr
  exact (pow_le_pow_left₀ hr (by linarith) j).trans
    (pow_le_pow_right₀ (by linarith) hj)

theorem summable_abs_kernel {K : Lattice → ℝ}
    (hK : Summable (fun v => |K v| * (1 + Bg.latticeRadius v)^5)) :
    Summable (fun v => |K v|) := by simpa using lower_moment hK 0 (by decide)

private theorem coord_le_radius (v : Lattice) (i : Fin 2) :
    |(v i : ℝ)| ≤ Bg.latticeRadius v := by
  simpa only [Bg.latticeRadius, Real.norm_eq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 (fun j => (v j : ℝ))) i

theorem summable_second {K : Lattice → ℝ}
    (hK : Summable (fun v => |K v| * (1 + Bg.latticeRadius v)^5)) (i j : Fin 2) :
    Summable (fun v => K v * (v i : ℝ) * (v j : ℝ)) := by
  apply (lower_moment hK 2 (by decide)).of_norm_bounded
  intro v
  rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_two, ← mul_assoc]
  gcongr <;> first | exact coord_le_radius v _ | unfold Bg.latticeRadius; positivity

private theorem offset_expansion (s : ℝ) (v : Lattice) :
    offset s v = ∑ i : Fin 2, (s * (v i : ℝ)) • EuclideanSpace.single i 1 := by
  ext i
  fin_cases i <;> simp [offset]

private theorem hessian_expand (f : E2 → ℝ) (x : E2) (s : ℝ) (v : Lattice) :
    iteratedFDeriv ℝ 2 f x (fun _ => offset s v) =
    s^2 * ∑ i : Fin 2, ∑ j : Fin 2, (v i : ℝ) * (v j : ℝ) *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [offset_expansion]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_two]
  ring

/-- The quadratic Taylor term gives exactly the positive Laplacian by the moment identity. -/
theorem quadratic_moment {K : Lattice → ℝ}
    (hK : Summable (fun v => |K v| * (1 + Bg.latticeRadius v)^5))
    (hmom : ∀ i j : Fin 2, (∑' v, K v * (v i : ℝ) * (v j : ℝ)) =
      if i = j then -2 else 0) (f : E2 → ℝ) (x : E2) (s : ℝ) :
    Summable (fun v => K v * iteratedFDeriv ℝ 2 f x (fun _ => offset s v) / 2) ∧
    (∑' v, K v * iteratedFDeriv ℝ 2 f x (fun _ => offset s v) / 2) =
      s^2 * fieldLap f x := by
  let H (i j : Fin 2) := iteratedFDeriv ℝ 2 f x
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have he (v : Lattice) : K v * iteratedFDeriv ℝ 2 f x (fun _ => offset s v) / 2 =
      (s^2/2) * ∑ i : Fin 2, ∑ j : Fin 2, (K v * (v i : ℝ) * (v j : ℝ)) * H i j := by
    rw [hessian_expand]
    simp_rw [← mul_assoc, mul_comm (K v) (s^2), mul_assoc (s^2)]
    simp only [Fin.sum_univ_two]
    dsimp [H]
    ring
  simp_rw [he]
  have hs (i j : Fin 2) : Summable (fun v => (K v * (v i : ℝ) * (v j : ℝ)) * H i j) :=
    (summable_second hK i j).mul_right _
  have hss (i : Fin 2) : Summable (fun v => ∑ j : Fin 2,
      (K v * (v i : ℝ) * (v j : ℝ)) * H i j) :=
    summable_sum (s := Finset.univ) fun j _ => hs i j
  refine ⟨(summable_sum (s := Finset.univ) fun i _ => hss i).mul_left _, ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hss i)]
  simp_rw [Summable.tsum_finsetSum (fun j _ => hs _ j), tsum_mul_right, hmom]
  rw [lap_eq]
  simp [H, Fin.sum_univ_two]
  ring

theorem offset_neg (s : ℝ) (v : Lattice) : offset s (-v) = -offset s v := by
  ext i
  simp [offset]

/-- Evenness allows the convolution to be replaced by its centered symmetrization. -/
theorem even_average {K : Lattice → ℝ} (hK : Function.Even K)
    {F : Lattice → ℝ} (hF : Summable (fun v => K v * F v)) :
    Summable (fun v => K v * ((F v + F (-v)) / 2)) ∧
    (∑' v, K v * ((F v + F (-v)) / 2)) = ∑' v, K v * F v := by
  have heven (v : Lattice) : K (-v) = K v := hK v
  have hFn : Summable (fun v => K v * F (-v)) := by
    have h : Summable (fun v : Lattice => K (-v) * F (-v)) :=
      (Equiv.neg Lattice).summable_iff.mpr hF
    simpa only [heven] using h
  have he (v : Lattice) : K v * ((F v + F (-v)) / 2) =
      (K v * F v + K v * F (-v)) / 2 := by ring
  simp_rw [he]
  refine ⟨(hF.add hFn).div_const _, ?_⟩
  rw [tsum_div_const, hF.tsum_add hFn]
  have hn : (∑' v, K v * F (-v)) = ∑' v, K v * F v := by
    simpa only [Equiv.neg_apply, heven] using
      (Equiv.neg Lattice).tsum_eq (fun v => K v * F v)
  rw [hn]
  ring

end SigmaModel.FieldKineticWeight
