module

public import SigmaModel.Statements.Obs.Window
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite precision matrices for windows
Shared finite-matrix facts for `WindowBounds` and `WindowLogDet`, paper L1179–L1199.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix

namespace SigmaModel.ObsWindow

variable {V : Type} [DecidableEq V]

noncomputable def precision (A : V → V → ℝ) (S : Finset V) (v : ℝ) : Matrix S S ℝ :=
  Matrix.of (fun x y : S => A x y) + v • (1 : Matrix S S ℝ)

theorem precision_apply (A : V → V → ℝ) (S : Finset V) (v : ℝ) (x y : S) :
    precision A S v x y = A x y + if (x : V) = y then v else 0 := by
  by_cases h : x = y
  · subst y
    simp [precision, Matrix.smul_apply]
  · have h' : (x : V) ≠ y := fun e => h (Subtype.ext e)
    simp [precision, Matrix.smul_apply, h, h']

omit [DecidableEq V] in
theorem sum_sites (S : Finset V) (f : V → ℝ) : ∑ x : S, f x = ∑ x ∈ S, f x :=
  (Finset.sum_subtype _ (fun _ => Iff.rfl) _).symm

omit [DecidableEq V] in
private theorem extend_eq (S : Finset V) (f : S → ℝ) :
    ∃ g : V → ℝ, ∀ x : S, g x = f x := by
  classical
  exact ⟨fun x => if h : x ∈ S then f ⟨x, h⟩ else 0, fun x => dite_eq_left x.property⟩

theorem precision_coercive {A d : V → V → ℝ} {cs Cs a₀ r : ℝ}
    (hA : IsWindowPrecision A d cs Cs a₀ r) (S : Finset V) (v : ℝ) (f : S → ℝ) :
    (cs + v) * ∑ x, f x ^ 2 ≤ f ⬝ᵥ (precision A S v *ᵥ f) := by
  obtain ⟨g, hg⟩ := extend_eq S f
  have hc := hA.coercive S g
  simp only [← sum_sites S, hg] at hc
  have he : ∑ x : S, f x * ∑ y : S, A x y * f y =
      ∑ x : S, ∑ y : S, f x * A x y * f y := by
    simp only [Finset.mul_sum, mul_assoc]
  have hv : ∑ x : S, f x * (v * f x) = v * ∑ x : S, f x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [precision, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  change _ ≤ (∑ x : S, f x * ∑ y : S, A x y * f y) + _
  rw [he, hv]
  linarith

theorem precision_transpose {A d : V → V → ℝ} {cs Cs a₀ r : ℝ}
    (hA : IsWindowPrecision A d cs Cs a₀ r) (S : Finset V) (v : ℝ) :
    (precision A S v)ᵀ = precision A S v := by
  ext x y
  simp only [Matrix.transpose_apply, precision_apply, hA.symm y x, eq_comm]

theorem posDef_of_coercive {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (c : ℝ)
    (hc : 0 < c) (hB : Bᵀ = B) (h : ∀ f, c * ∑ x, f x ^ 2 ≤ f ⬝ᵥ (B *ᵥ f)) :
    B.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun f hf => ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  · simp only [star_trivial]
    refine lt_of_lt_of_le (mul_pos hc ?_) (h f)
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
      by_contra! hn
      exact hf (funext hn)
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i))

theorem precision_posDef {A d : V → V → ℝ} {cs Cs a₀ r : ℝ}
    (hA : IsWindowPrecision A d cs Cs a₀ r) (hcs : 0 < cs) (S : Finset V)
    (v : ℝ) (hv : 0 ≤ v) : (precision A S v).PosDef :=
  posDef_of_coercive _ _ (by linarith) (precision_transpose hA S v)
    (precision_coercive hA S v)

theorem windowInv_apply {A d : V → V → ℝ} {E : Finset V} {r v : ℝ} {y x : V}
    (hy : y ∈ window d E r x) (hx : x ∈ window d E r x) :
    windowInv A d E r v y x = (precision A (window d E r x) v)⁻¹ ⟨y, hy⟩ ⟨x, hx⟩ := by
  have he : (Matrix.of fun a b : window d E r x => A a b + if a = b then v else 0) =
      precision A (window d E r x) v := by
    ext a b
    rw [precision_apply]
    simp only [Matrix.of_apply, Subtype.ext_iff]
  rw [windowInv, dite_eq_left ⟨hy, hx⟩, he]

theorem windowInv_zero {A d : V → V → ℝ} {E : Finset V} {r v : ℝ} {y x : V}
    (h : ¬ (y ∈ window d E r x ∧ x ∈ window d E r x)) :
    windowInv A d E r v y x = 0 := by
  rw [windowInv, dite_eq_right h]

omit [DecidableEq V] in
theorem window_self {d : V → V → ℝ} {E : Finset V} {r K : ℝ} {x : V}
    (hd : IsSiteDist d K) (hr : 0 ≤ r) (hx : x ∈ E) :
    x ∈ window d E r x := by
  classical
  exact Finset.mem_filter.mpr ⟨hx, (hd.self x).trans_le hr⟩

noncomputable def covMatrix (A d : V → V → ℝ) (E : Finset V) (r v : ℝ) : Matrix E E ℝ :=
  Matrix.of fun y x => windowCov A d E r v y x

noncomputable def defectMatrix (A d : V → V → ℝ) (E : Finset V) (r v : ℝ) : Matrix E E ℝ :=
  Matrix.of fun y x => windowDefect A d E r v y x

theorem defectMatrix_eq (A d : V → V → ℝ) (E : Finset V) (r v : ℝ) :
    defectMatrix A d E r v = precision A E v * covMatrix A d E r v - 1 := by
  ext y x
  simp only [defectMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, precision_apply,
    covMatrix, Matrix.one_apply, windowDefect, y.property, x.property, and_self, ite_true]
  rw [sum_sites E (fun z => (A y z + if (y : V) = z then v else 0) *
    windowCov A d E r v z x)]
  simp only [Subtype.ext_iff]

end SigmaModel.ObsWindow
