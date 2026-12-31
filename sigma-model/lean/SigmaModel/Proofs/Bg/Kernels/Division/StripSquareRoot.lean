module

public import SigmaModel.Statements.Bg.Kernels.StripSquareRoot
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import SigmaModel.Proofs.Bg.Kernels.Division.CauchyBounds

/-!
# Square roots of positive two-by-two strip symbols

The square-root construction supports L933–L937, L996–L1009 and L6742–L6746.
The uniform comparison implements L6816–L6821 using the explicit two-by-two formula.
-/

public section

open Set Metric Filter
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise Topology

namespace SigmaModel.Bg

private abbrev MatrixTwo := Matrix (Fin 2) (Fin 2) ℂ

private lemma re_quadratic_one (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma coercive_iff_shift_posSemidef {M : MatrixTwo} (hM : M.IsHermitian) (γ : ℝ) :
    IsKernelCoercive M γ ↔ (M - (γ : ℂ) • (1 : MatrixTwo)).PosSemidef := by
  have hγ : ((γ : ℂ) • (1 : MatrixTwo)).IsHermitian := by
    change star ((γ : ℂ) • (1 : MatrixTwo)) = _
    simp [star_smul]
  have hH := hM.sub hγ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have him (v : Fin 2 → ℂ) : (star v ⬝ᵥ (M - (γ : ℂ) • 1) *ᵥ v).im = 0 :=
    hH.im_star_dotProduct_mulVec_self v
  simp only [hH, true_and, Complex.nonneg_iff, him, and_true]
  change (∀ v, γ * (∑ i, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ M *ᵥ v).re) ↔ _
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, re_quadratic_one,
    sub_nonneg]

private lemma coercive_iff_eigenvalues {M : MatrixTwo} (hM : M.IsHermitian) (γ : ℝ) :
    IsKernelCoercive M γ ↔ ∀ i, γ ≤ hM.eigenvalues i := by
  let U := hM.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((hM.eigenvalues i - γ : ℝ) : ℂ))
  have hdiag :
      M - (γ : ℂ) • (1 : MatrixTwo) = Unitary.conjStarAlgAut ℂ _ U D := by
    have hD : D = Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) -
        (γ : ℂ) • (1 : MatrixTwo) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [D, Complex.ofReal_sub]
      · simp [D, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    rw [hD, map_sub, map_smul, map_one]
    rw [← hM.spectral_theorem]
  have hU : IsUnit (↑U : MatrixTwo) := Unitary.isUnit_coe
  rw [coercive_iff_shift_posSemidef hM, hdiag, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, Matrix.posSemidef_diagonal_iff]
  simp [sub_nonneg]

private lemma complex_sqrt_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  simp [Complex.sqrt]

private lemma complex_sqrt_ofReal {r : ℝ} (hr : 0 ≤ r) : Complex.sqrt (r : ℂ) = ↑(√r) := by
  simpa using Complex.sqrt_of_nonneg (a := (r : ℂ)) (by simpa using hr)

private lemma sqrtMatrixTwo_eq (M : MatrixTwo) :
    sqrtMatrixTwo M =
      (M.trace + 2 * M.det.sqrt).sqrt⁻¹ • (M + M.det.sqrt • (1 : MatrixTwo)) := by
  simp [sqrtMatrixTwo, Complex.sqrt, one_div]

private lemma shifted_det_two (M : MatrixTwo) (z : ℂ) :
    (M + z • (1 : MatrixTwo)).det = M.det + z * M.trace + z ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, smul_eq_mul]
  ring

private lemma cayley_hamilton_two (M : MatrixTwo) :
    M * M + M.det • (1 : MatrixTwo) = M.trace • M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two,
      Fin.sum_univ_two, smul_eq_mul] <;> ring


private noncomputable def rootTrace (M : MatrixTwo) : ℂ := M.trace + 2 * M.det.sqrt

private def rootDomain : Set MatrixTwo := {M | 0 < M.det.re ∧ 0 < M.trace.re}

private lemma sqrt_re_nonneg (z : ℂ) : 0 ≤ z.sqrt.re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private lemma rootTrace_re_pos {M : MatrixTwo} (hM : M ∈ rootDomain) : 0 < (rootTrace M).re := by
  have h := hM.2
  simp only [rootTrace, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  linarith [sqrt_re_nonneg M.det]

private lemma sqrt_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z.sqrt ≠ 0 := by
  intro hzero
  have he := complex_sqrt_sq z
  rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  simp [← he] at hz

private lemma sqrtMatrixTwo_square {M : MatrixTwo} (hM : M ∈ rootDomain) :
    sqrtMatrixTwo M * sqrtMatrixTwo M = M := by
  let δ := M.det.sqrt
  let τ := (rootTrace M).sqrt
  have hδ : δ ^ 2 = M.det := complex_sqrt_sq _
  have hτ : τ ^ 2 = M.trace + 2 * δ := complex_sqrt_sq _
  have hτ0 : τ ≠ 0 := sqrt_ne_zero_of_re_pos (rootTrace_re_pos hM)
  have hprod : (M + δ • (1 : MatrixTwo)) * (M + δ • (1 : MatrixTwo)) = τ ^ 2 • M := by
    rw [hτ, add_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, ← mul_smul,
      show δ * δ = M.det by simpa [pow_two] using hδ, two_mul, add_smul]
    rw [← cayley_hamilton_two M]
    abel
  rw [sqrtMatrixTwo_eq]
  change (τ⁻¹ • (M + δ • 1)) * (τ⁻¹ • (M + δ • 1)) = M
  rw [Matrix.smul_mul, Matrix.mul_smul, hprod, smul_smul, smul_smul,
    show τ⁻¹ * τ⁻¹ * τ ^ 2 = 1 by field_simp, one_smul]

private lemma det_sqrtMatrixTwo {M : MatrixTwo} (hM : M ∈ rootDomain) :
    (sqrtMatrixTwo M).det = M.det.sqrt := by
  let δ := M.det.sqrt
  let τ := (rootTrace M).sqrt
  have hδ : δ ^ 2 = M.det := complex_sqrt_sq _
  have hτ : τ ^ 2 = M.trace + 2 * δ := complex_sqrt_sq _
  have hτ0 : τ ≠ 0 := sqrt_ne_zero_of_re_pos (rootTrace_re_pos hM)
  rw [sqrtMatrixTwo_eq]
  change (τ⁻¹ • (M + δ • 1)).det = δ
  rw [Matrix.det_smul, Fintype.card_fin, shifted_det_two, ← hδ, show
    δ ^ 2 + δ * M.trace + δ ^ 2 = δ * (M.trace + 2 * δ) by ring,
    ← hτ, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hτ0]
  simp

private lemma sqrtMatrixTwo_isUnit {M : MatrixTwo} (hM : M ∈ rootDomain) :
    IsUnit (sqrtMatrixTwo M) :=
  (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (det_sqrtMatrixTwo hM ▸ sqrt_ne_zero_of_re_pos hM.1))


private lemma det_trace_of_coercive {M : MatrixTwo} (hM : M.IsHermitian) {γ : ℝ}
    (hγ : 0 < γ) (hc : IsKernelCoercive M γ) :
    ∃ d t : ℝ, γ ^ 2 ≤ d ∧ 2 * γ ≤ t ∧ M.det = (d : ℂ) ∧ M.trace = (t : ℂ) := by
  have hlower := (coercive_iff_eigenvalues hM γ).mp hc
  let x := hM.eigenvalues 0
  let y := hM.eigenvalues 1
  refine ⟨x * y, x + y, ?_, ?_, ?_, ?_⟩
  · simpa [pow_two] using mul_le_mul (hlower 0) (hlower 1) hγ.le (hγ.le.trans (hlower 0))
  · linarith [hlower 0, hlower 1]
  · rw [hM.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    exact (Complex.ofReal_mul x y).symm
  · rw [hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    exact (Complex.ofReal_add x y).symm

private lemma sqrtMatrixTwo_real_coercive {M : MatrixTwo} (hM : M.IsHermitian) {γ : ℝ}
    (hγ : 0 < γ) (hc : IsKernelCoercive M γ) :
    (sqrtMatrixTwo M).IsHermitian ∧ IsKernelCoercive (sqrtMatrixTwo M) (√γ) := by
  obtain ⟨d, t, hd, ht, he₁, he₂⟩ := det_trace_of_coercive hM hγ hc
  have hd₀ : 0 < d := (sq_pos_of_pos hγ).trans_le hd
  have ht₀ : 0 < t := (by positivity : 0 < 2 * γ).trans_le ht
  have hdom : M ∈ rootDomain := by
    exact ⟨by simpa [he₁] using hd₀, by simpa [he₂] using ht₀⟩
  let δ := √d
  let τ := √(t + 2 * δ)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hτ : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hEq : sqrtMatrixTwo M = τ⁻¹ • (M + δ • (1 : MatrixTwo)) := by
    rw [sqrtMatrixTwo_eq, he₁, he₂, complex_sqrt_ofReal hd₀.le]
    change ((t : ℂ) + 2 * (δ : ℂ)).sqrt⁻¹ • (M + (δ : ℂ) • 1) = _
    have he : (t : ℂ) + 2 * (δ : ℂ) = ((t + 2 * δ : ℝ) : ℂ) := by push_cast; rfl
    rw [he, complex_sqrt_ofReal (by positivity)]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, RCLike.real_smul_eq_coe_mul (K := ℂ),
      smul_eq_mul]
    change (τ : ℂ)⁻¹ * (M i j + (δ : ℂ) * (1 : MatrixTwo) i j) =
      ((τ⁻¹ : ℝ) : ℂ) * (M i j + (δ : ℂ) * (1 : MatrixTwo) i j)
    rw [Complex.ofReal_inv]
  have hMps : M.PosSemidef := by
    have hz := (coercive_iff_eigenvalues hM 0).mpr fun i =>
      hγ.le.trans ((coercive_iff_eigenvalues hM γ).mp hc i)
    simpa using (coercive_iff_shift_posSemidef hM 0).mp hz
  have hSps : (sqrtMatrixTwo M).PosSemidef := by
    rw [hEq]
    exact (hMps.add (Matrix.PosSemidef.one.smul hδ)).smul (inv_nonneg.mpr hτ.le)
  let hS := hSps.isHermitian
  refine ⟨hS, (coercive_iff_eigenvalues hS _).2 fun i => ?_⟩
  let v := hS.eigenvectorBasis i
  let eigenvalue := hS.eigenvalues i
  have hlower : 0 ≤ eigenvalue := (hS.posSemidef_iff_eigenvalues_nonneg.mp hSps) i
  have hnorm : (∑ j, ‖v.ofLp j‖ ^ 2) = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hMv : M *ᵥ v.ofLp = eigenvalue ^ 2 • v.ofLp := by
    rw [← sqrtMatrixTwo_square hdom, ← Matrix.mulVec_mulVec]
    change sqrtMatrixTwo M *ᵥ (sqrtMatrixTwo M *ᵥ v.ofLp) = _
    rw [hS.mulVec_eigenvectorBasis i, Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis i,
      smul_smul, pow_two]
  have hq := hc v.ofLp
  change γ * (∑ j, ‖v.ofLp j‖ ^ 2) ≤ (star v.ofLp ⬝ᵥ M *ᵥ v.ofLp).re at hq
  rw [hnorm, mul_one, hMv, dotProduct_smul] at hq
  change γ ≤ (((eigenvalue ^ 2 : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ v.ofLp)).re at hq
  rw [Complex.re_ofReal_mul, re_quadratic_one, hnorm, mul_one] at hq
  exact Real.sqrt_le_iff.mpr ⟨hlower, hq⟩

private lemma analyticAt_complexSqrt {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.sqrt z :=
  Complex.differentiableOn_sqrt.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds (Or.inl hz))

private lemma analyticAt_matrixEntry (M : MatrixTwo) (i j : Fin 2) :
    AnalyticAt ℂ (fun N : MatrixTwo => N i j) M :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).analyticAt M

private lemma analyticAt_det (M : MatrixTwo) : AnalyticAt ℂ Matrix.det M := by
  have h := ((analyticAt_matrixEntry M 0 0).mul (analyticAt_matrixEntry M 1 1)).sub
    ((analyticAt_matrixEntry M 0 1).mul (analyticAt_matrixEntry M 1 0))
  convert h using 1
  ext N
  exact Matrix.det_fin_two N

private lemma analyticAt_trace (M : MatrixTwo) : AnalyticAt ℂ Matrix.trace M := by
  have h := (analyticAt_matrixEntry M 0 0).add (analyticAt_matrixEntry M 1 1)
  convert h using 1
  ext N
  exact Matrix.trace_fin_two N

private lemma analyticAt_sqrtMatrixTwo_entry {M : MatrixTwo} (hM : M ∈ rootDomain)
    (i j : Fin 2) : AnalyticAt ℂ (fun N => sqrtMatrixTwo N i j) M := by
  have hd := (analyticAt_complexSqrt hM.1).comp (analyticAt_det M)
  have ht : AnalyticAt ℂ rootTrace M :=
    (analyticAt_trace M).add ((analyticAt_const (v := (2 : ℂ))).mul hd)
  have hs := ((analyticAt_complexSqrt (rootTrace_re_pos hM)).comp ht).inv
    (sqrt_ne_zero_of_re_pos (rootTrace_re_pos hM))
  have h := hs.mul ((analyticAt_matrixEntry M i j).add
    (hd.mul (analyticAt_const (v := (1 : MatrixTwo) i j))))
  convert h using 1
  ext N
  simp [sqrtMatrixTwo_eq, rootTrace, smul_eq_mul]

private lemma analyticAt_inverseSqrt_entry {M : MatrixTwo} (hM : M ∈ rootDomain)
    (i j : Fin 2) : AnalyticAt ℂ (fun N => (sqrtMatrixTwo N)⁻¹ i j) M := by
  have hd := ((analyticAt_complexSqrt hM.1).comp (analyticAt_det M)).inv
    (sqrt_ne_zero_of_re_pos hM.1)
  have ha : AnalyticAt ℂ (fun N => (sqrtMatrixTwo N).adjugate i j) M := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two] <;>
      first | exact analyticAt_sqrtMatrixTwo_entry hM _ _
            | exact (analyticAt_sqrtMatrixTwo_entry hM _ _).neg
  refine (hd.mul ha).congr ?_
  have hc : ContinuousAt (fun N : MatrixTwo => (N.det.re, N.trace.re)) M :=
    ((Complex.continuous_re.continuousAt).comp (analyticAt_det M).continuousAt).prodMk
      ((Complex.continuous_re.continuousAt).comp (analyticAt_trace M).continuousAt)
  filter_upwards [hc (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_Ioi)
    (show (M.det.re, M.trace.re) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 from hM))] with N hN
  have hN' : N ∈ rootDomain := hN
  simp [Matrix.inv_def, smul_eq_mul, det_sqrtMatrixTwo hN', Ring.inverse_eq_inv]


private lemma analyticAt_sqrtMatrixTwo {M : MatrixTwo} (hM : M ∈ rootDomain) :
    AnalyticAt ℂ sqrtMatrixTwo M :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => analyticAt_sqrtMatrixTwo_entry hM i j

private lemma analyticAt_inverseSqrt {M : MatrixTwo} (hM : M ∈ rootDomain) :
    AnalyticAt ℂ (fun N => (sqrtMatrixTwo N)⁻¹) M :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => analyticAt_inverseSqrt_entry hM i j

private lemma isOpen_rootDomain : IsOpen rootDomain :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_iff_continuousAt.mpr fun M => (analyticAt_det M).continuousAt))).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_iff_continuousAt.mpr fun M => (analyticAt_trace M).continuousAt)))

private lemma convex_momentumStrip (a : ℝ) : Convex ℝ (momentumStrip a) := by
  intro x hx y hy u v hu hv huv j
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im]
  calc |u * (x j).im + v * (y j).im| ≤ u * |(x j).im| + v * |(y j).im| := by
        simpa only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using
          abs_add_le (u * (x j).im) (v * (y j).im)
    _ ≤ u * max |(x j).im| |(y j).im| + v * max |(x j).im| |(y j).im| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
    _ < a := by rw [← add_mul, huv, one_mul]; exact max_lt (hx j) (hy j)

private lemma ball_subset_momentumStrip {a : ℝ} {p : Fin 2 → ℂ}
    (hp : p ∈ momentumStrip (a / 2)) : closedBall p (a / 2) ⊆ momentumStrip a := by
  intro q hq j
  have hnorm : ‖q - p‖ ≤ a / 2 := by simpa [dist_eq_norm] using hq
  have hj : |(q j).im - (p j).im| ≤ a / 2 := by
    have h := (Complex.abs_im_le_norm ((q - p) j)).trans ((norm_le_pi_norm _ j).trans hnorm)
    simpa [Complex.sub_im] using h
  have habs := abs_sub_abs_le_abs_sub (q j).im (p j).im
  linarith [hp j]

private lemma strip_entry_variation {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {f : (Fin 2 → ℂ) → ℂ} (hf : StripSymbol a B f) {p q : Fin 2 → ℂ}
    (hp : p ∈ momentumStrip (a / 2)) (hq : q ∈ momentumStrip (a / 2)) :
    ‖f p - f q‖ ≤ B / (a / 2) * ‖p - q‖ := by
  have h₀ : 0 < a / 2 := by positivity
  have hd (x : Fin 2 → ℂ) (hx : x ∈ momentumStrip (a / 2)) : DifferentiableAt ℂ f x :=
    hf.2.1.differentiableAt ((KernelDivision.isOpen_momentumStrip a).mem_nhds
      (fun j => (hx j).trans (by linarith)))
  have hder (x : Fin 2 → ℂ) (hx : x ∈ momentumStrip (a / 2)) : ‖fderiv ℂ f x‖ ≤ B / (a / 2) :=
    (fderiv ℂ f x).opNorm_le_bound (by positivity) fun v =>
      KernelDivision.norm_fderiv_apply_le_of_ball (KernelDivision.isOpen_momentumStrip a)
        hf.2.1 h₀ (ball_subset_momentumStrip hx) hf.2.2
  exact (convex_momentumStrip (a / 2)).norm_image_sub_le_of_norm_fderiv_le hd hder hq hp

private lemma uniform_root_strip {a B γ : ℝ} (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) :
    ∃ a' : ℝ, 0 < a' ∧ a' < a ∧ ∃ K : Set MatrixTwo,
      IsCompact K ∧ K ⊆ rootDomain ∧
      ∀ A : (Fin 2 → ℂ) → MatrixTwo, IsPositiveStripTwo a B γ A →
        ∀ p ∈ momentumStrip a', A p ∈ K := by
  let K₀ : Set MatrixTwo :=
    closedBall 0 B ∩ {M | γ ^ 2 ≤ M.det.re ∧ 2 * γ ≤ M.trace.re}
  have hK₀ : IsCompact K₀ :=
    (isCompact_closedBall _ _).inter_right <|
      (isClosed_le continuous_const (Complex.continuous_re.comp
        (continuous_iff_continuousAt.mpr fun M => (analyticAt_det M).continuousAt))).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp
        (continuous_iff_continuousAt.mpr fun M => (analyticAt_trace M).continuousAt)))
  have hKdom : K₀ ⊆ rootDomain := fun M hM =>
    ⟨(sq_pos_of_pos hγ).trans_le hM.2.1, (by positivity : 0 < 2 * γ).trans_le hM.2.2⟩
  obtain ⟨δ, hδ, hK⟩ := hK₀.exists_cthickening_subset_open isOpen_rootDomain hKdom
  let a' := min (a / 2) (δ * (a / 2) / B)
  have ha' : 0 < a' := lt_min (by positivity) (by positivity)
  have hhalf : a' ≤ a / 2 := min_le_left _ _
  refine ⟨a', ha', by linarith, cthickening δ K₀, hK₀.cthickening, hK, ?_⟩
  intro A hA p hp
  let q : Fin 2 → ℂ := fun j => ((p j).re : ℂ)
  have hq₀ (c : ℝ) (hc : 0 < c) : q ∈ momentumStrip c := by
    intro j
    simpa [q] using hc
  have hq : A q ∈ K₀ := by
    obtain ⟨d, t, hd, ht, he₁, he₂⟩ := det_trace_of_coercive
      (hA.2 fun j => (p j).re).1 hγ (hA.2 fun j => (p j).re).2
    refine ⟨mem_closedBall_zero_iff.mpr ((Matrix.norm_le_iff hB.le).mpr
      (fun i j => (hA.1 i j).2.2 q (hq₀ a ha))), ?_⟩
    change (A q).det = (d : ℂ) at he₁
    change (A q).trace = (t : ℂ) at he₂
    exact ⟨by simpa [he₁] using hd, by simpa [he₂] using ht⟩
  have hdist : ‖p - q‖ ≤ a' := (pi_norm_le_iff_of_nonneg ha'.le).mpr fun j => by
    have he : p j - q j = ((p j).im : ℂ) * Complex.I := by
      dsimp [q]
      apply sub_eq_iff_eq_add.mpr
      simpa only [add_comm] using (Complex.re_add_im (p j)).symm
    rw [Pi.sub_apply, he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (hp j).le
  apply mem_cthickening_of_dist_le _ _ _ _ hq
  rw [dist_eq_norm]
  refine (Matrix.norm_le_iff hδ.le).mpr fun i j => ?_
  change ‖A p i j - A q i j‖ ≤ δ
  calc ‖A p i j - A q i j‖ ≤ B / (a / 2) * ‖p - q‖ :=
        strip_entry_variation ha hB.le (hA.1 i j) (fun k => (hp k).trans_le hhalf)
          (hq₀ _ (by positivity))
    _ ≤ B / (a / 2) * (δ * (a / 2) / B) := by
        gcongr
        exact hdist.trans (min_le_right _ _)
    _ = δ := by field_simp

private lemma positiveSymbol_diff {a B γ : ℝ} {A : (Fin 2 → ℂ) → MatrixTwo}
    (hA : IsPositiveStripTwo a B γ A) : DifferentiableOn ℂ A (momentumStrip a) :=
  differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr fun j => (hA.1 i j).2.1

private lemma positiveSymbol_periodic {a B γ : ℝ} {A : (Fin 2 → ℂ) → MatrixTwo}
    (hA : IsPositiveStripTwo a B γ A) (μ : Fin 2) (p : Fin 2 → ℂ) :
    A (Function.update p μ (p μ + (2 * Real.pi : ℝ))) = A p := by
  ext i j
  exact (hA.1 i j).1 μ p

theorem StripSquareRoot.proof : StripSquareRoot.Stmt := by
  intro a B γ ha hB hγ
  obtain ⟨a', ha', hlt, K, hK, hdom, hmem⟩ := uniform_root_strip ha hB hγ
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (fun M hM => (analyticAt_sqrtMatrixTwo (hdom hM)).continuousAt.continuousWithinAt)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    (fun M hM => (analyticAt_inverseSqrt (hdom hM)).continuousAt.continuousWithinAt)
  let C := max 1 (max C₁ C₂)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨a', C, ha', hlt, hc, fun A hA => ?_⟩
  have hAd : DifferentiableOn ℂ A (momentumStrip a') :=
    (positiveSymbol_diff hA).mono fun p hp j => (hp j).trans hlt
  have hAp := positiveSymbol_periodic hA
  refine ⟨fun p hp => ⟨sqrtMatrixTwo_isUnit (hdom (hmem A hA p hp)),
    sqrtMatrixTwo_square (hdom (hmem A hA p hp))⟩, fun i j => ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun μ p => congrArg (fun M => sqrtMatrixTwo M i j) (hAp μ p),
      fun p hp => ?_, fun p hp => ?_⟩
    · have hd := (analyticAt_sqrtMatrixTwo_entry (hdom (hmem A hA p hp)) i j).differentiableAt
      exact hd.comp_differentiableWithinAt p (hAd p hp)
    · exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
        ((hC₁ _ (hmem A hA p hp)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · refine ⟨fun μ p => congrArg (fun M => (sqrtMatrixTwo M)⁻¹ i j) (hAp μ p),
      fun p hp => ?_, fun p hp => ?_⟩
    · have hd := (analyticAt_inverseSqrt_entry (hdom (hmem A hA p hp)) i j).differentiableAt
      exact hd.comp_differentiableWithinAt p (hAd p hp)
    · exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
        ((hC₂ _ (hmem A hA p hp)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro p
    exact sqrtMatrixTwo_real_coercive (hA.2 p).1 hγ (hA.2 p).2

theorem StripSquareRootDifference.proof : StripSquareRootDifference.Stmt := by
  intro a B γ ha hB hγ
  obtain ⟨a', ha', hlt, K, hK, hdom, hmem⟩ := uniform_root_strip ha hB hγ
  have hloc : LocallyLipschitzOn K sqrtMatrixTwo := by
    intro M hM
    obtain ⟨L, s, hs, hL⟩ :=
      (analyticAt_sqrtMatrixTwo (hdom hM)).hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨L, s, nhdsWithin_le_nhds hs, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨a', (L : ℝ) + 1, ha', hlt, by positivity, fun A F hA hF ε hε hef i j => ?_⟩
  have hd {S : (Fin 2 → ℂ) → MatrixTwo} (hS : IsPositiveStripTwo a B γ S) :
      DifferentiableOn ℂ (fun p => sqrtMatrixTwo (S p) i j) (momentumStrip a') := by
    intro p hp
    have hs := (analyticAt_sqrtMatrixTwo_entry (hdom (hmem S hS p hp)) i j).differentiableAt
    exact hs.comp_differentiableWithinAt p
      (((positiveSymbol_diff hS).mono (fun q hq j => (hq j).trans hlt)) p hp)
  refine ⟨fun μ p => congrArg₂ (fun M N => sqrtMatrixTwo M i j - sqrtMatrixTwo N i j)
      (positiveSymbol_periodic hA μ p) (positiveSymbol_periodic hF μ p),
    (hd hA).sub (hd hF), ?_⟩
  intro p hp
  have hnorm : ‖A p - F p‖ ≤ ε :=
    (Matrix.norm_le_iff hε).mpr (hef p (fun j => (hp j).trans hlt))
  calc ‖sqrtMatrixTwo (A p) i j - sqrtMatrixTwo (F p) i j‖
      ≤ ‖sqrtMatrixTwo (A p) - sqrtMatrixTwo (F p)‖ :=
        Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j)
          (sqrtMatrixTwo (A p) - sqrtMatrixTwo (F p))
    _ ≤ (L : ℝ) * ‖A p - F p‖ := by
        simpa only [dist_eq_norm] using hL.dist_le_mul (A p) (hmem A hA p hp) (F p) (hmem F hF p hp)
    _ ≤ ((L : ℝ) + 1) * ε := by gcongr; linarith

end SigmaModel.Bg

