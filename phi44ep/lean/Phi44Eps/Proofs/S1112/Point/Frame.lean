module

public import Phi44Eps.Proofs.S1112.Point.Weight
import Phi44Eps.Proofs.S10.LocalLimit.Cells
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The basis `e₁, e₁+e₂, e₁+e₃` and the test function

Paper `paper/phi44eps.tex`, lines 4165–4170. `combine k = k₀v₁ + k₁v₂ + k₂v₃` on `ℤ³` and `blend t` on `ℝ³`; the coordinate functionals are `coord i`; the test function is
`test n y = ∏ᵢ weight n (coord i y)`. It is of class `C²`, vanishes outside a small cube, and its derivatives of order at most two are at most `C (1+n)⁵` (`norm_iteratedFDeriv_test_le`).
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.PointRate

/-- The vectors `v₁, v₂, v₃` (line 4165). -/
@[expose] def dir : Fin 3 → Site := ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]

/-- `∑ᵢ kᵢ vᵢ` for integers `kᵢ`. -/
@[expose] def combine (k : Fin 3 → ℤ) : Site := ![k 0 + k 1 + k 2, k 1, k 2]

/-- `∑ᵢ tᵢ vᵢ` for real numbers `tᵢ`. -/
@[expose] def blend (t : Fin 3 → ℝ) : Space := WithLp.toLp 2 ![t 0 + t 1 + t 2, t 1, t 2]

/-- The coordinates in the basis `v₁, v₂, v₃`. -/
@[expose] noncomputable def coord : Fin 3 → Space →L[ℝ] ℝ :=
  ![EuclideanSpace.proj 0 - EuclideanSpace.proj 1 - EuclideanSpace.proj 2, EuclideanSpace.proj 1, EuclideanSpace.proj 2]

/-- The function `q` of line 4168. -/
@[expose] noncomputable def test (n : ℕ) (y : Space) : ℝ := ∏ i, weight n (coord i y)

theorem dir_mem (i : Fin 3) : dir i ∈ ({![1, 0, 0], ![1, 1, 0], ![1, 0, 1]} : Set Site) := by
  fin_cases i <;> simp [dir]

theorem combine_update (k : Fin 3 → ℤ) (i : Fin 3) (j : ℤ) : combine (Function.update k i j) = combine (Function.update k i 0) + j • dir i := by
  funext a
  fin_cases i <;> fin_cases a <;> simp [combine, dir, Function.update] <;> ring

theorem blend_update (t : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : blend (Function.update t i s) = blend (Function.update t i 0) + s • siteToSpace (dir i) := by
  ext a
  fin_cases i <;> fin_cases a <;> simp [blend, dir, siteToSpace, Function.update] <;> ring

theorem combine_zero : combine (fun _ => 0) = 0 := by
  funext a
  fin_cases a <;> simp [combine]

theorem blend_zero : blend (fun _ => 0) = 0 := by
  ext a
  fin_cases a <;> simp [blend]

theorem coord_blend (t : Fin 3 → ℝ) (i : Fin 3) : coord i (blend t) = t i := by
  fin_cases i <;> simp [coord, blend]
  ring

theorem test_blend (n : ℕ) (t : Fin 3 → ℝ) : test n (blend t) = ∏ i, weight n (t i) := by simp only [test, coord_blend]

theorem scaledSite_combine (R : ℝ) (k : Fin 3 → ℤ) : scaledSite R (combine k) = blend fun i => (k i : ℝ) / R := by
  ext a
  rw [LocalLimit.scaledSite_apply]
  fin_cases a <;> simp [combine, blend]
  ring

/-- The basis of the lattice `ℤ³`. -/
@[expose] def combineEquiv : (Fin 3 → ℤ) ≃ Site where
  toFun := combine
  invFun x := ![x 0 - x 1 - x 2, x 1, x 2]
  left_inv k := by
    funext a
    fin_cases a <;> simp [combine]
    ring
  right_inv x := by
    funext a
    fin_cases a <;> simp [combine]
    ring

theorem continuous_blend : Continuous blend := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  fin_cases a <;> simp <;> fun_prop

/-- The change of variables of determinant one. -/
theorem measurePreserving_blend : MeasurePreserving blend := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 0, 1, 0; 0, 0, 1]
  have hA : A.det = 1 := by simp [A, Matrix.det_fin_three]
  have h1 : MeasurePreserving (Matrix.toLin' A) := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hA]; exact one_ne_zero), hA]
    simp
  have h2 : blend = WithLp.toLp 2 ∘ Matrix.toLin' A := by
    funext t
    ext a
    fin_cases a <;> simp [blend, A, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
  rw [h2]
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp h1

theorem integral_blend (f : Space → ℝ) : ∫ y, f y = ∫ t : Fin 3 → ℝ, f (blend t) := by
  have hinj : Function.Injective blend := fun s t h => funext fun i => by rw [← coord_blend s i, h, coord_blend]
  exact (measurePreserving_blend.integral_comp (continuous_blend.measurableEmbedding hinj) f).symm

/-! ### The size of the coordinates -/

theorem abs_blend_le {t : Fin 3 → ℝ} {δ : ℝ} (h : ∀ i, |t i| ≤ δ) (a : Fin 3) : |blend t a| ≤ 3 * δ := by
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  rw [abs_le]
  fin_cases a <;> simp [blend] <;> constructor <;> linarith

private theorem abs_apply_le (y : Space) (k : Fin 3) : |y k| ≤ ‖y‖ := PiLp.norm_apply_le y k

private theorem norm_coord_le (i : Fin 3) : ‖coord i‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  have h0 := abs_le.1 (abs_apply_le y 0)
  have h1 := abs_le.1 (abs_apply_le y 1)
  have h2 := abs_le.1 (abs_apply_le y 2)
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp [coord] <;> constructor <;> linarith

/-! ### The test function -/

variable {C : ℝ} {n : ℕ}

theorem test_eq_zero (hw : IsWeight C n) {y : Space} (hy : ∃ k, 3 / 200 < |y k|) : test n y = 0 := by
  by_contra h
  have h1 (i : Fin 3) : |coord i y| ≤ 1 / 200 := by
    by_contra hc
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (hw.zero _ (not_le.1 hc).le))
  obtain ⟨k, hk⟩ := hy
  have h2 : blend (fun i => coord i y) = y := by
    ext a
    fin_cases a <;> simp [blend, coord]
    ring
  have h3 := abs_blend_le h1 k
  rw [h2] at h3
  linarith

theorem contDiff_test (hw : IsWeight C n) : ContDiff ℝ 2 (test n) := contDiff_prod fun i _ => hw.contDiff.comp (coord i).contDiff

/-- The derivatives of order `i ≤ 2` of `f` are at most `K N^{a+i}`. -/
private def Grows (K N : ℝ) (a : ℕ) (f : Space → ℝ) : Prop := ContDiff ℝ 2 f ∧ ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K * N ^ (a + i)

private theorem Grows.mul {K K' N : ℝ} {a b : ℕ} {f g : Space → ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') (hN : 0 ≤ N) (hf : Grows K N a f) (hg : Grows K' N b g) :
    Grows (4 * (K * K')) N (a + b) fun x => f x * g x := by
  refine ⟨hf.1.mul hg.1, fun i hi x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by exact_mod_cast hi)).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (K * K' * N ^ (a + b + i)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (mul_le_mul (hf.2 j (hj'.trans hi) x) (hg.2 (i - j) ((Nat.sub_le _ _).trans hi) x) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [show a + b + i = a + j + (b + (i - j)) by omega, pow_add N (a + j)]
        ring
    _ = 2 ^ i * (K * K' * N ^ (a + b + i)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ 2 * (K * K' * N ^ (a + b + i)) := by gcongr; norm_num
    _ = _ := by ring

private theorem grows_factor (hw : IsWeight C n) (k : Fin 3) : Grows (9 * C) (1 + n) 1 fun y => weight n (coord k y) := by
  have hC := hw.one_le
  refine ⟨hw.contDiff.comp (coord k).contDiff, fun i hi x => ?_⟩
  have h := (coord k).iteratedFDeriv_comp_right hw.contDiff x (i := i) (by exact_mod_cast hi)
  rw [show (fun y => weight n (coord k y)) = weight n ∘ coord k from rfl, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_fin, Real.norm_eq_abs]
  calc _ ≤ C * (1 + n) ^ (1 + i) * 3 ^ i := mul_le_mul (hw.bound i hi _) (pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le k) i) (by positivity) (by positivity)
    _ ≤ C * (1 + n) ^ (1 + i) * 3 ^ 2 := by gcongr; norm_num
    _ = _ := by ring

/-- "Their `C²` norms are at most `C(1+n)⁵`" (line 4170). -/
theorem norm_iteratedFDeriv_test_le (hw : IsWeight C n) (i : ℕ) (hi : i ≤ 2) (x : Space) : ‖iteratedFDeriv ℝ i (test n) x‖ ≤ 11664 * C ^ 3 * (1 + n) ^ 5 := by
  have hC := hw.one_le
  have h := Grows.mul (by positivity) (by positivity) (by positivity) (Grows.mul (by positivity) (by positivity) (by positivity) (grows_factor hw 0) (grows_factor hw 1)) (grows_factor hw 2)
  have e : test n = fun y => weight n (coord 0 y) * weight n (coord 1 y) * weight n (coord 2 y) := funext fun y => Fin.prod_univ_three _
  rw [e]
  refine (h.2 i hi x).trans ?_
  have h1 : (1 + n : ℝ) ^ (1 + 1 + 1 + i) ≤ (1 + n) ^ 5 := pow_le_pow_right₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by omega)
  calc _ ≤ 4 * (4 * (9 * C * (9 * C)) * (9 * C)) * (1 + n : ℝ) ^ 5 := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.PointRate
