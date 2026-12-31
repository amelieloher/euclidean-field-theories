module

public import SigmaModel.Proofs.Exp.WeightLaw.Windows
public import SigmaModel.Proofs.Obs.Window.Finite

/-! # Uniform comparison of covariances from nearby coercive precisions (L7073). -/

public section

namespace SigmaModel.WeightLaw

open Matrix
open scoped Matrix Matrix.Norms.Elementwise

variable {V : Type} [DecidableEq V]

/-- The finite precision has the closed spectral lower bound supplied by IsWindowPrecision. -/
theorem precision_lower {A d : V → V → ℝ} {γ B a r : ℝ}
    (h : IsWindowPrecision A d γ B a r) (E : Finset V) :
    (Matrix.of (fun x y : E => A x y) - γ • (1 : Matrix E E ℝ)).PosSemidef := by
  classical
  let M : Matrix E E ℝ := fun x y => A x y
  have he : ObsWindow.precision A E 0 = M := by
    ext i j
    simp [ObsWindow.precision, M]
  change (M - γ • (1 : Matrix E E ℝ)).PosSemidef
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun f => ?_⟩
  · have hs := ObsWindow.precision_transpose h E 0
    rw [he] at hs
    change (M - γ • 1).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hs]
  · have hj := ObsWindow.precision_coercive h E 0 f
    rw [he, add_zero] at hj
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    simpa only [dotProduct, pow_two] using hj

omit [DecidableEq V] in
private theorem precision_entry_bound {A d : V → V → ℝ} {γ B a r : ℝ}
    (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (h : IsWindowPrecision A d γ B a r)
    (x y : V) : ‖A x y‖ ≤ B := by
  have hp := h.bound.1 x
  calc
    ‖A x y‖ ≤ Real.exp (a * d x y) * ‖A x y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd x y)))
    _ ≤ ∑' z, Real.exp (a * d x z) * ‖A x z‖ :=
      hp.1.le_tsum y (fun _ _ => by positivity)
    _ ≤ B := hp.2

/-- The covariance window uses the precision only at pairs of free sites. -/
theorem windowCov_congr {A B d : V → V → ℝ} (E : Finset V) (r v : ℝ)
    (h : ∀ x ∈ E, ∀ y ∈ E, A x y = B x y) :
    windowCov A d E r v = windowCov B d E r v := by
  classical
  have hinv : windowInv A d E r v = windowInv B d E r v := by
    funext y x
    by_cases hxy : y ∈ window d E r x ∧ x ∈ window d E r x
    · rw [ObsWindow.windowInv_apply hxy.1 hxy.2, ObsWindow.windowInv_apply hxy.1 hxy.2]
      have he : ObsWindow.precision A (window d E r x) v =
          ObsWindow.precision B (window d E r x) v := by
        ext i j
        rw [ObsWindow.precision_apply, ObsWindow.precision_apply]
        rw [h i (Finset.mem_filter.mp i.property).1 j (Finset.mem_filter.mp j.property).1]
      rw [he]
    · rw [ObsWindow.windowInv_zero hxy, ObsWindow.windowInv_zero hxy]
  funext x y
  simp only [windowCov, hinv]

/-- The covariance entries are uniformly continuous in the precision entries on a common
finite free set, with fixed positive coercivity and a common absolute bound. -/
theorem covariance_uniform (E : Finset V) (d : V → V → ℝ) (r γ B a : ℝ)
    (hγ : 0 < γ) (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) :
    ∀ ε > 0, ∃ t > 0, ∀ A A' : V → V → ℝ, IsWindowPrecision A d γ B a r →
      IsWindowPrecision A' d γ B a r →
      (∀ x ∈ E, ∀ y ∈ E, ‖A x y - A' x y‖ ≤ t) →
      ‖(fun x y : E => windowCov A d E r 0 x y : Matrix E E ℝ) -
        (fun x y : E => windowCov A' d E r 0 x y : Matrix E E ℝ)‖ < ε := by
  classical
  intro ε hε
  obtain ⟨t, ht, h⟩ := windowCov_uniform E d r γ (max B 0) hγ ε hε
  refine ⟨t/2, half_pos ht, fun A A' hA hA' hnear => ?_⟩
  let M : Matrix E E ℝ := fun x y => A x y
  let M' : Matrix E E ℝ := fun x y => A' x y
  have hM : ‖M‖ ≤ max B 0 := (Matrix.norm_le_iff (le_max_right _ _)).mpr
    (fun x y => (precision_entry_bound ha hd hA x y).trans (le_max_left _ _))
  have hM' : ‖M'‖ ≤ max B 0 := (Matrix.norm_le_iff (le_max_right _ _)).mpr
    (fun x y => (precision_entry_bound ha hd hA' x y).trans (le_max_left _ _))
  have hnorm : ‖M-M'‖ ≤ t/2 :=
    (Matrix.norm_le_iff (A := M-M') (half_pos ht).le).mpr
      fun x y => hnear x x.property y y.property
  have hnear' : ‖M-M'‖ < t := hnorm.trans_lt (by linarith)
  have hh := h M M' hM hM' (precision_lower hA E) (precision_lower hA' E) hnear'
  have he : windowCov A d E r 0 =
      windowCov (fun x y => if hx : x ∈ E then if hy : y ∈ E then M ⟨x,hx⟩ ⟨y,hy⟩
        else 0 else 0) d E r 0 :=
    windowCov_congr E r 0 fun x hx y hy => by simp [hx,hy,M]
  have he' : windowCov A' d E r 0 =
      windowCov (fun x y => if hx : x ∈ E then if hy : y ∈ E then M' ⟨x,hx⟩ ⟨y,hy⟩
        else 0 else 0) d E r 0 :=
    windowCov_congr E r 0 fun x hx y hy => by simp [hx,hy,M']
  rw [he,he']
  exact hh

end SigmaModel.WeightLaw
