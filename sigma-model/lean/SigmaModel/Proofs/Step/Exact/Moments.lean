module

public import SigmaModel.Proofs.Step.FormalContraction.Affine
import SigmaModel.Proofs.Drift.FiniteSide.Moment

/-! The affine normalization of a translation invariant row Gramian (L1964). -/

public section

namespace SigmaModel.ExactMatch

open Classical FormalContraction

private theorem coordinate_sq (x : Lattice) :
    euclNorm x ^ 2 = (x 0 : ℝ)^2 + (x 1 : ℝ)^2 := by
  unfold euclNorm
  rw [Real.sq_sqrt (by positivity)]

private theorem second_moment_sum {f : Lattice → ℝ}
    (hf : RowSummable (latticeWeight 0) f) (i : Fin 2) :
    Summable (fun x => |f x * (x i : ℝ)^2|) := by
  refine hf.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (x i : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ (latticeWeight_pow_le (by norm_num) x 2 (by decide))
  rw [coordinate_sq]
  fin_cases i
  · change (x 0 : ℝ)^2 ≤ (x 0 : ℝ)^2 + (x 1 : ℝ)^2
    exact le_add_of_nonneg_right (sq_nonneg _)
  · change (x 1 : ℝ)^2 ≤ (x 0 : ℝ)^2 + (x 1 : ℝ)^2
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem tsum_product {f g : Lattice → ℝ}
    (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|) :
    Summable (fun p : Lattice × Lattice => f p.1 * g p.2) ∧
      ∑' p : Lattice × Lattice, f p.1 * g p.2 = (∑' x, f x) * ∑' y, g y := by
  have hs : Summable (fun p : Lattice × Lattice => |f p.1 * g p.2|) := by
    simp only [abs_mul]
    exact hf.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  exact ⟨hs.of_abs, by rw [hs.of_abs.tsum_prod]; simp only [tsum_mul_left, tsum_mul_right]⟩

private theorem coord_difference {f : Lattice → ℝ}
    (hf : RowSummable (latticeWeight 0) f) (hm : ∑' x, f x = 0) (i : Fin 2) :
    Summable (fun p : Lattice × Lattice => f p.1 * f p.2 * ((p.2 i : ℝ) - p.1 i)^2) ∧
      (∑' p : Lattice × Lattice, f p.1 * f p.2 * ((p.2 i : ℝ) - p.1 i)^2) =
        -2 * (moment f i)^2 := by
  let f₁ := fun x => f x * (x i : ℝ)
  let f₂ := fun x => f x * (x i : ℝ)^2
  have h0 := row_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) hf
  have h1 := moment_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) hf i
  have h2 := second_moment_sum hf i
  obtain ⟨hs₁, he₁⟩ := tsum_product h2 h0
  obtain ⟨hs₂, he₂⟩ := tsum_product h0 h2
  obtain ⟨hs₃, he₃⟩ := tsum_product h1 h1
  have he (p : Lattice × Lattice) :
      f p.1 * f p.2 * ((p.2 i : ℝ) - p.1 i)^2 =
        f₂ p.1 * f p.2 + f p.1 * f₂ p.2 - 2 * (f₁ p.1 * f₁ p.2) := by
    dsimp [f₁, f₂]
    ring
  simp only [he]
  refine ⟨(hs₁.add hs₂).sub (hs₃.mul_left 2), ?_⟩
  rw [(hs₁.add hs₂).tsum_sub (hs₃.mul_left 2), hs₁.tsum_add hs₂, tsum_mul_left,
    he₁, he₂, he₃, hm]
  simp [moment, pow_two]

/-- Twice the negative squared first moment is the second moment of an autocorrelation
of a row of mass zero. -/
theorem autocorrelation_trace {f : Lattice → ℝ}
    (hf : RowSummable (latticeWeight 0) f) (hm : ∑' x, f x = 0) :
    let A (z : Lattice) := ∑' y, f y * f (y + z)
    Summable (fun z => euclNorm z ^ 2 * A z) ∧
      ∑' z, euclNorm z ^ 2 * A z = -2 * ((moment f 0)^2 + (moment f 1)^2) := by
  let F (p : Lattice × Lattice) := f p.1 * f p.2 * euclNorm (p.2 - p.1)^2
  obtain ⟨h0, he0⟩ := coord_difference hf hm 0
  obtain ⟨h1, he1⟩ := coord_difference hf hm 1
  have he (p : Lattice × Lattice) : F p =
      f p.1 * f p.2 * ((p.2 0 : ℝ) - p.1 0)^2 +
      f p.1 * f p.2 * ((p.2 1 : ℝ) - p.1 1)^2 := by
    simp only [F, coordinate_sq, Pi.sub_apply, Int.cast_sub, mul_add]
  have hs : Summable F := (h0.add h1).congr fun p => (he p).symm
  have hsum : ∑' p, F p = -2 * ((moment f 0)^2 + (moment f 1)^2) := by
    rw [tsum_congr he, h0.tsum_add h1, he0, he1]
    ring
  let e : Lattice × Lattice ≃ Lattice × Lattice :=
    ⟨fun p => (p.2, p.2 + p.1), fun p => (p.2 - p.1, p.1),
      fun p => by simp, fun p => by simp⟩
  have hs' : Summable (F ∘ e) := e.summable_iff.mpr hs
  have he' (z y : Lattice) : F (e (z,y)) = euclNorm z ^ 2 * (f y * f (y + z)) := by
    simp [e, F, mul_comm]
  dsimp only
  have hfun (z : Lattice) :
      (∑' y, (F ∘ e) (z,y)) = euclNorm z ^ 2 * ∑' y, f y * f (y + z) := by
    simp only [Function.comp_apply, he', tsum_mul_left]
  refine ⟨hs'.prod.congr hfun, ?_⟩
  rw [← tsum_congr hfun, ← hs'.tsum_prod]
  exact (e.tsum_eq F).trans hsum

end SigmaModel.ExactMatch
