module

public import SigmaModel.Proofs.Bg.Lattice.Cell.PoincareL2
public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry

/-! # Grid cell covariance (L7942, L7964)

Orthogonality of cell averages, followed by the square Poincaré inequality.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg.Cell

private theorem covariance_identity (f g : Amb 2 → ℝ) (hf : Continuous f)
    (hg : Continuous g) (a : Amb 2) {s : ℝ} (hs : 0 < s) :
    let D := planeCell a s
    let u := (∫ x in D, f x) / s ^ 2
    let v := (∫ x in D, g x) / s ^ 2
    (∫ x in D, (f x - u) * (g x - v)) =
      (∫ x in D, f x * g x) - (∫ x in D, f x) * (∫ x in D, g x) / s ^ 2 := by
  intro D u v
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := finiteMeasure_planeCell a hs.le
  have hi : Integrable f μ := integrableOn_planeCell_of_continuous hf a hs.le
  have hj : Integrable g μ := integrableOn_planeCell_of_continuous hg a hs.le
  have hij : Integrable (fun x => f x * g x) μ :=
    integrableOn_planeCell_of_continuous (hf.mul hg) a hs.le
  have hconst : Integrable (fun _ : Amb 2 => u * v) μ := integrable_const _
  have harea : μ.real Set.univ = s ^ 2 := by
    rw [measureReal_restrict_apply_univ, volumeReal_planeCell a hs.le]
  change (∫ x, (f x - u) * (g x - v) ∂μ) =
    (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) / s ^ 2
  have he (x : Amb 2) :
      (f x - u) * (g x - v) = f x * g x - v * f x - u * g x + u * v := by ring
  simp_rw [he]
  have h₁ := integral_add ((hij.sub (hi.const_mul v)).sub (hj.const_mul u)) hconst
  have h₂ := integral_sub (hij.sub (hi.const_mul v)) (hj.const_mul u)
  have h₃ := integral_sub hij (hi.const_mul v)
  simp only [Pi.sub_apply] at h₁ h₂
  rw [h₁, h₂, h₃, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, harea]
  dsimp [u, v, μ]
  field_simp
  ring

private theorem covariance_bound (f g : Amb 2 → ℝ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (a : Amb 2) {s C : ℝ} (hs : 0 < s)
    (hP : ∀ (k : Amb 2 → ℝ), ContDiff ℝ 1 k →
      ∀ (b : Amb 2) (t : ℝ), 0 < t →
        (∫ x in planeCell b t, |k x - (∫ y in planeCell b t, k y) / t ^ 2| ^ 2) ≤
          C * t ^ 2 * ∫ x in planeCell b t, ‖fderiv ℝ k x‖ ^ 2) :
    let D := planeCell a s
    |(∫ x in D, f x * g x) - (∫ x in D, f x) * (∫ x in D, g x) / s ^ 2| ≤
      C * s ^ 2 * ((∫ x in D, ‖fderiv ℝ f x‖ ^ 2) +
        (∫ x in D, ‖fderiv ℝ g x‖ ^ 2)) := by
  intro D
  let u := (∫ x in D, f x) / s ^ 2
  let v := (∫ x in D, g x) / s ^ 2
  let F := fun x => f x - u
  let G := fun x => g x - v
  have hF : Continuous F := hf.continuous.sub continuous_const
  have hG : Continuous G := hg.continuous.sub continuous_const
  have hi : IntegrableOn (fun x => |F x| ^ 2) D :=
    integrableOn_planeCell_of_continuous (hF.abs.pow 2) a hs.le
  have hj : IntegrableOn (fun x => |G x| ^ 2) D :=
    integrableOn_planeCell_of_continuous (hG.abs.pow 2) a hs.le
  have he : (∫ x in D, F x * G x) =
      (∫ x in D, f x * g x) - (∫ x in D, f x) * (∫ x in D, g x) / s ^ 2 :=
    covariance_identity f g hf.continuous hg.continuous a hs
  have hp := hP f hf a s hs
  have hq := hP g hg a s hs
  rw [← he]
  calc
    _ ≤ ∫ x in D, |F x * G x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in D, (|F x| ^ 2 + |G x| ^ 2) := by
      refine integral_mono
        (integrableOn_planeCell_of_continuous (hF.mul hG).abs a hs.le)
        (hi.add hj) fun x => ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|F x| - |G x|), sq_nonneg (|F x|), sq_nonneg (|G x|)]
    _ = (∫ x in D, |F x| ^ 2) + (∫ x in D, |G x| ^ 2) := integral_add hi hj
    _ ≤ _ := (add_le_add hp hq).trans_eq (by ring)

private theorem sum_covariance {I M E : Lattice → ℝ} {i e : ℝ}
    (hI : HasSum I i) (hE : HasSum E e) (hbound : ∀ z, |I z - M z| ≤ E z) :
    Summable M ∧ |(∑' z, M z) - i| ≤ e := by
  have hdiff : Summable (fun z => I z - M z) :=
    hE.summable.of_norm_bounded (by simpa only [Real.norm_eq_abs] using hbound)
  have hM : Summable M := by
    have h := hI.summable.sub hdiff
    simpa only [sub_sub_cancel] using h
  have habs : Summable (fun z => |I z - M z|) :=
    Summable.of_nonneg_of_le (fun z => abs_nonneg (I z - M z)) hbound hE.summable
  have he : (∑' z, |I z - M z|) ≤ e :=
    hE.tsum_eq ▸ habs.tsum_le_tsum hbound hE.summable
  have ht : |∑' z, (I z - M z)| ≤ ∑' z, |I z - M z| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun z => I z - M z) hdiff.norm)
  rw [hI.summable.tsum_sub hM, hI.tsum_eq, abs_sub_comm] at ht
  exact ⟨hM, ht.trans he⟩

/-- The covariance of cell masses approximates the integral of the product
with a quadratic error controlled by the two derivative energies. -/
theorem grid_covariance :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f g : Amb 2 → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      Integrable (fun x => f x * g x) →
      Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) →
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) →
      ∀ (a : Amb 2) (s : ℝ), 0 < s →
        Summable (fun z => cellMass f a s z * cellMass g a s z) ∧
        |(∑' z, cellMass f a s z * cellMass g a s z) / s ^ 2 - ∫ x, f x * g x| ≤
          C * s ^ 2 * ((∫ x, ‖fderiv ℝ f x‖ ^ 2) + ∫ x, ‖fderiv ℝ g x‖ ^ 2) := by
  obtain ⟨C, hC, hP⟩ := CellPoincareL2.proof
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfg hdf hdg a s hs
  let I := fun z => ∫ x in gridCell a s z, f x * g x
  let M := fun z => cellMass f a s z * cellMass g a s z / s ^ 2
  let E := fun z => C * s ^ 2 *
    ((∫ x in gridCell a s z, ‖fderiv ℝ f x‖ ^ 2) +
      (∫ x in gridCell a s z, ‖fderiv ℝ g x‖ ^ 2))
  have hbound (z : Lattice) : |I z - M z| ≤ E z :=
    covariance_bound f g hf hg _ hs hP
  have hI : HasSum I (∫ x, f x * g x) := hasSum_gridIntegral a hs hfg
  have hE : HasSum E (C * s ^ 2 *
      ((∫ x, ‖fderiv ℝ f x‖ ^ 2) + ∫ x, ‖fderiv ℝ g x‖ ^ 2)) :=
    ((hasSum_gridIntegral a hs hdf).add (hasSum_gridIntegral a hs hdg)).mul_left _
  obtain ⟨hM, herror⟩ := sum_covariance hI hE hbound
  have hmass : Summable (fun z => cellMass f a s z * cellMass g a s z) := by
    have h := hM.mul_left (s ^ 2)
    convert h using 1
    funext z
    dsimp [M]
    field_simp
  refine ⟨hmass, ?_⟩
  simpa only [M, div_eq_mul_inv, tsum_mul_right] using herror

/-- Bilinear version of the grid covariance estimate, with separate budgets for
the two derivative energies. The budgets may be chosen independently. -/
theorem grid_covariance_bilinear :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f g : Amb 2 → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      Integrable (fun x => f x * g x) →
      Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) →
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) →
      ∀ (A B K : ℝ), 0 < A → 0 < B → 0 ≤ K →
        (∫ x, ‖fderiv ℝ f x‖ ^ 2) ≤ K * A ^ 2 →
        (∫ x, ‖fderiv ℝ g x‖ ^ 2) ≤ K * B ^ 2 →
      ∀ (a : Amb 2) (s : ℝ), 0 < s →
        |(∑' z, cellMass f a s z * cellMass g a s z) / s ^ 2 - ∫ x, f x * g x| ≤
          C * s ^ 2 * K * A * B := by
  obtain ⟨C, hC, hgrid⟩ := grid_covariance
  refine ⟨2 * C, by positivity, ?_⟩
  intro f g hf hg hfg hdf hdg A B K hA hB hK hdfb hdgb a s hs
  let F := fun x => B * f x
  let G := fun x => A * g x
  have hF : ContDiff ℝ 1 F := contDiff_const.mul hf
  have hG : ContDiff ℝ 1 G := contDiff_const.mul hg
  have hprod : ∀ x, F x * G x = (A * B) * (f x * g x) := by
    intro x
    dsimp [F, G]
    ring
  have hFG : Integrable (fun x => F x * G x) := by
    simp_rw [hprod]
    exact hfg.const_mul _
  have hderiv (k : Amb 2 → ℝ) (hk : ContDiff ℝ 1 k) (b : ℝ) (hb : 0 ≤ b) (x : Amb 2) :
      ‖fderiv ℝ (fun y => b * k y) x‖ ^ 2 = b ^ 2 * ‖fderiv ℝ k x‖ ^ 2 := by
    rw [fderiv_const_mul (hk.differentiable one_ne_zero x), norm_smul,
      Real.norm_of_nonneg hb, mul_pow]
  have hF' : Integrable (fun x => ‖fderiv ℝ F x‖ ^ 2) := by
    simp only [F, hderiv f hf B hB.le]
    exact hdf.const_mul _
  have hG' : Integrable (fun x => ‖fderiv ℝ G x‖ ^ 2) := by
    simp only [G, hderiv g hg A hA.le]
    exact hdg.const_mul _
  have hmass (z : Lattice) :
      cellMass F a s z * cellMass G a s z =
        (A * B) * (cellMass f a s z * cellMass g a s z) := by
    simp only [cellMass, F, G, integral_const_mul]
    ring
  have herr := (hgrid F G hF hG hFG hF' hG' a s hs).2
  simp only [hmass, tsum_mul_left, hprod, integral_const_mul, F, G,
    hderiv f hf B hB.le, hderiv g hg A hA.le] at herr
  have heq : (A * B) * (∑' z, cellMass f a s z * cellMass g a s z) / s ^ 2 -
      (A * B) * (∫ x, f x * g x) =
      (A * B) * ((∑' z, cellMass f a s z * cellMass g a s z) / s ^ 2 -
        ∫ x, f x * g x) := by ring
  rw [heq, abs_mul, abs_of_pos (mul_pos hA hB)] at herr
  apply le_of_mul_le_mul_left ?_ (mul_pos hA hB)
  calc
    _ ≤ _ := herr
    _ ≤ C * s ^ 2 * (B ^ 2 * (K * A ^ 2) + A ^ 2 * (K * B ^ 2)) := by
      gcongr
    _ = _ := by ring

end SigmaModel.Bg.Cell
