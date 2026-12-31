module

public import YMFlow.Paper.Defs.S11Crit
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import YMFlow.Lib.Misc.Misc17

/-!
# l.fixedfield (i), helper: the holomorphic calculus of a positive symmetric matrix

`matHoloC f` (the contour through `lo/2` and `2hi`, `lo = 1/|M⁻¹|`, `hi = |M|` in the Frobenius norm) commutes
with the conjugation by an orthogonal matrix when the eigenvalues lie inside the contour; for a positive
definite symmetric `M` (spectral theorem) `matHoloC f M = U diag(f(λ)) Uᵀ` (Cauchy's formula), so that
`matHoloC f (RMRᵀ) = R matHoloC f M Rᵀ` for orthogonal `R` (`matHoloC_orth`) and
`Re Tr matHoloC log M = log det M` (`trace_matHoloC_log`).
-/

@[expose] public section

noncomputable section

open Matrix Complex Metric

namespace YMFlow.M2.Proofs.FixedField.P1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The complexification of a real matrix. -/
abbrev cx (M : Matrix ι ι ℝ) : Matrix ι ι ℂ := M.map (↑)

omit [DecidableEq ι] in
theorem cx_mul (A B : Matrix ι ι ℝ) : cx (A * B) = cx A * cx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype ι] in
theorem cx_one : cx (1 : Matrix ι ι ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

omit [Fintype ι] [DecidableEq ι] in
theorem cx_transpose (A : Matrix ι ι ℝ) : cx Aᵀ = (cx A)ᵀ := transpose_map

omit [Fintype ι] [DecidableEq ι] in
theorem cx_conjTranspose (A : Matrix ι ι ℝ) : (cx A)ᴴ = (cx A)ᵀ := by
  ext i j; simp [conjTranspose_apply]

omit [DecidableEq ι] in
theorem sum_norm_sq_eq (Y : Matrix ι ι ℂ) : ∑ i, ∑ j, ‖Y i j‖ ^ 2 = (trace (Y * Yᴴ)).re := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

section Orth

variable {Q : Matrix ι ι ℝ}

theorem cx_orth (hQ : Qᵀ * Q = 1) : (cx Q)ᵀ * cx Q = 1 := by
  rw [← cx_transpose, ← cx_mul, hQ, cx_one]

theorem frobC_conj (hQ : Qᵀ * Q = 1) (X : Matrix ι ι ℂ) : frobC (cx Q * X * (cx Q)ᵀ) = frobC X := by
  unfold frobC
  congr 1
  rw [sum_norm_sq_eq, sum_norm_sq_eq]
  have h1 : (cx Q * X * (cx Q)ᵀ)ᴴ = cx Q * Xᴴ * (cx Q)ᵀ := by
    rw [conjTranspose_mul, conjTranspose_mul, ← cx_transpose, cx_conjTranspose, cx_conjTranspose,
      cx_transpose, transpose_transpose, Matrix.mul_assoc]
  rw [h1]
  have h2 : cx Q * X * (cx Q)ᵀ * (cx Q * Xᴴ * (cx Q)ᵀ) = cx Q * (X * Xᴴ) * (cx Q)ᵀ := by
    have := cx_orth hQ
    calc cx Q * X * (cx Q)ᵀ * (cx Q * Xᴴ * (cx Q)ᵀ) = cx Q * X * ((cx Q)ᵀ * cx Q) * Xᴴ * (cx Q)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = cx Q * (X * Xᴴ) * (cx Q)ᵀ := by rw [this, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h2, trace_mul_comm, ← Matrix.mul_assoc, cx_orth hQ, Matrix.one_mul]

theorem inv_conj (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) (Y : Matrix ι ι ℂ) :
    (cx Q * Y * (cx Q)ᵀ)⁻¹ = cx Q * Y⁻¹ * (cx Q)ᵀ := by
  have h1 : (cx Q)⁻¹ = (cx Q)ᵀ := inv_eq_left_inv (cx_orth hQ)
  have h2 : ((cx Q)ᵀ)⁻¹ = cx Q := inv_eq_left_inv (by rw [← cx_transpose, ← cx_mul, hQ', cx_one])
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, h1, h2, Matrix.mul_assoc]

theorem sub_conj (hQ' : Q * Qᵀ = 1) (z : ℂ) (Y : Matrix ι ι ℂ) :
    z • (1 : Matrix ι ι ℂ) - cx Q * Y * (cx Q)ᵀ = cx Q * (z • (1 : Matrix ι ι ℂ) - Y) * (cx Q)ᵀ := by
  have h : cx Q * (cx Q)ᵀ = 1 := by rw [← cx_transpose, ← cx_mul, hQ', cx_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h]

omit [DecidableEq ι] in
theorem conj_apply (Z : Matrix ι ι ℂ) (i j : ι) :
    (cx Q * Z * (cx Q)ᵀ) i j = ∑ k, ∑ l, ((Q i k * Q j l : ℝ) : ℂ) * Z k l := by
  simp only [mul_apply, transpose_apply, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast; ring

end Orth

theorem circInt_const_mul {F : ℂ → ℂ} {c : ℂ} {R : ℝ} (h : CircleIntegrable F c R) (a : ℂ) :
    CircleIntegrable (fun z => a * F z) c R :=
  IntervalIntegrable.const_mul h a

theorem circInt_sum {α : Type} (s : Finset α) (F : α → ℂ → ℂ) {c : ℂ} {R : ℝ}
    (h : ∀ a ∈ s, CircleIntegrable (F a) c R) : CircleIntegrable (fun z => ∑ a ∈ s, F a z) c R := by
  have e : (fun θ => ∑ a ∈ s, F a (circleMap c R θ)) = ∑ a ∈ s, fun θ => F a (circleMap c R θ) := by
    funext θ; simp
  show IntervalIntegrable (fun θ => ∑ a ∈ s, F a (circleMap c R θ)) _ _ _
  rw [e]
  exact IntervalIntegrable.sum s h

/-- The contour of `matHoloC` for a complex matrix. -/
def ctrC (Mc : Matrix ι ι ℂ) : ℂ := holoCentre (frobC Mc⁻¹)⁻¹ (frobC Mc)

def radC (Mc : Matrix ι ι ℂ) : ℝ := holoRadius (frobC Mc⁻¹)⁻¹ (frobC Mc)

theorem matHoloC_apply (f : ℂ → ℂ) (M : Matrix ι ι ℝ) (i j : ι) :
    matHoloC f M i j = (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(ctrC (cx M), radC (cx M)), f z * (z • (1 : Matrix ι ι ℂ) - cx M)⁻¹ i j := rfl

/-- **Conjugation by an orthogonal matrix**, when the resolvent of `D` is integrable on its contour. -/
theorem matHoloC_conj (f : ℂ → ℂ) {Q : Matrix ι ι ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (D : Matrix ι ι ℝ)
    (hint : ∀ k l, CircleIntegrable (fun z => f z * (z • (1 : Matrix ι ι ℂ) - cx D)⁻¹ k l)
      (ctrC (cx D)) (radC (cx D))) :
    matHoloC f (Q * D * Qᵀ) = cx Q * matHoloC f D * (cx Q)ᵀ := by
  have hM : cx (Q * D * Qᵀ) = cx Q * cx D * (cx Q)ᵀ := by rw [cx_mul, cx_mul, cx_transpose]
  have hc : ctrC (cx (Q * D * Qᵀ)) = ctrC (cx D) := by
    rw [ctrC, ctrC, hM, inv_conj hQ hQ', frobC_conj hQ, frobC_conj hQ]
  have hr : radC (cx (Q * D * Qᵀ)) = radC (cx D) := by
    rw [radC, radC, hM, inv_conj hQ hQ', frobC_conj hQ, frobC_conj hQ]
  ext i j
  rw [matHoloC_apply, hc, hr, conj_apply]
  have he : (fun z => f z * (z • (1 : Matrix ι ι ℂ) - cx (Q * D * Qᵀ))⁻¹ i j) =
      fun z => ∑ k, ∑ l, ((Q i k * Q j l : ℝ) : ℂ) * (f z * (z • (1 : Matrix ι ι ℂ) - cx D)⁻¹ k l) := by
    funext z
    rw [hM, sub_conj hQ', inv_conj hQ hQ', conj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [he, YMFlow.Lib.Misc.circ_finset_sum _ fun k _ => ?_]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [YMFlow.Lib.Misc.circ_finset_sum _ fun l _ => circInt_const_mul (hint k l) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [circleIntegral.integral_const_mul, matHoloC_apply]
    ring
  · exact circInt_sum _ _ fun l _ => circInt_const_mul (hint k l) _

/-! ## Diagonal matrices -/

theorem frobC_ge_diag (w : ι → ℂ) (k : ι) : ‖w k‖ ≤ frobC (diagonal w) := by
  unfold frobC
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖w k‖ ^ 2 = ‖diagonal w k k‖ ^ 2 := by simp
    _ ≤ ∑ j, ‖diagonal w k j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖diagonal w k j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k)
    _ ≤ ∑ i, ∑ j, ‖diagonal w i j‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, ‖diagonal w i j‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ k)

omit [Fintype ι] in
theorem cx_diagonal (d : ι → ℝ) : cx (diagonal d) = diagonal fun k => (d k : ℂ) := by
  ext i j; by_cases h : i = j <;> simp [diagonal, h]

theorem inv_diag_of_ne {w : ι → ℂ} (hw : ∀ k, w k ≠ 0) : (diagonal w)⁻¹ = diagonal fun k => (w k)⁻¹ :=
  inv_eq_left_inv (by rw [diagonal_mul_diagonal]; simp [inv_mul_cancel₀ (hw _)])

omit [Fintype ι] in
theorem smul_one_sub_diag (z : ℂ) (w : ι → ℂ) :
    z • (1 : Matrix ι ι ℂ) - diagonal w = diagonal fun k => z - w k := by
  ext i j; by_cases h : i = j <;> simp [diagonal, one_apply, h]

/-- The eigenvalues `d k > 0` lie inside the contour of `diag(d)`. -/
theorem mem_ball_diag {d : ι → ℝ} (hd : ∀ k, 0 < d k) (k : ι) :
    (d k : ℂ) ∈ ball (ctrC (cx (diagonal d))) (radC (cx (diagonal d))) := by
  set hi := frobC (cx (diagonal d))
  set lo := (frobC (cx (diagonal d))⁻¹)⁻¹
  have hhi : d k ≤ hi := by
    have h1 : ‖((d k : ℝ) : ℂ)‖ ≤ hi := by
      have := frobC_ge_diag (fun k => (d k : ℂ)) k
      rwa [← cx_diagonal] at this
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd k)] at h1
  have hinv : (cx (diagonal d))⁻¹ = diagonal fun k => ((d k : ℂ))⁻¹ := by
    rw [cx_diagonal, inv_diag_of_ne fun k => by exact_mod_cast (hd k).ne']
  have hlo1 : (d k)⁻¹ ≤ frobC (cx (diagonal d))⁻¹ := by
    have h1 : ‖((d k : ℝ) : ℂ)⁻¹‖ ≤ frobC (cx (diagonal d))⁻¹ := by
      have := frobC_ge_diag (fun k => ((d k : ℂ))⁻¹) k
      rwa [← hinv] at this
    rwa [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd k)] at h1
  have hpos : 0 < frobC (cx (diagonal d))⁻¹ := lt_of_lt_of_le (inv_pos.2 (hd k)) hlo1
  have hlo : lo ≤ d k := by
    have := inv_anti₀ (inv_pos.2 (hd k)) hlo1
    rwa [inv_inv] at this
  have hlo0 : 0 < lo := inv_pos.2 hpos
  rw [mem_ball, Complex.dist_eq, ctrC, radC, holoCentre, holoRadius, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

theorem closedBall_re_pos {d : ι → ℝ} (hd : ∀ k, 0 < d k) [Nonempty ι] {z : ℂ}
    (hz : z ∈ closedBall (ctrC (cx (diagonal d))) (radC (cx (diagonal d)))) : 0 < z.re := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  have hb := mem_ball_diag hd k
  set hi := frobC (cx (diagonal d))
  set lo := (frobC (cx (diagonal d))⁻¹)⁻¹
  have hinv : (cx (diagonal d))⁻¹ = diagonal fun k => ((d k : ℂ))⁻¹ := by
    rw [cx_diagonal, inv_diag_of_ne fun k => by exact_mod_cast (hd k).ne']
  have hlo1 : (d k)⁻¹ ≤ frobC (cx (diagonal d))⁻¹ := by
    have h1 : ‖((d k : ℝ) : ℂ)⁻¹‖ ≤ frobC (cx (diagonal d))⁻¹ := by
      have := frobC_ge_diag (fun k => ((d k : ℂ))⁻¹) k
      rwa [← hinv] at this
    rwa [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd k)] at h1
  have hlo0 : 0 < lo := inv_pos.2 (lt_of_lt_of_le (inv_pos.2 (hd k)) hlo1)
  rw [mem_closedBall, Complex.dist_eq, ctrC, radC, holoCentre, holoRadius] at hz
  have h1 : |(z - (((lo / 2 + 2 * hi) / 2 : ℝ) : ℂ)).re| ≤ (2 * hi - lo / 2) / 2 :=
    (Complex.abs_re_le_norm _).trans hz
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h1
  linarith

/-- The resolvent of `diag(d)` on its contour. -/
theorem inv_sub_diag_on_sphere {d : ι → ℝ} (hd : ∀ k, 0 < d k) {z : ℂ}
    (hz : z ∈ sphere (ctrC (cx (diagonal d))) (radC (cx (diagonal d)))) :
    (z • (1 : Matrix ι ι ℂ) - cx (diagonal d))⁻¹ = diagonal fun k => (z - d k)⁻¹ := by
  rw [cx_diagonal, smul_one_sub_diag, inv_diag_of_ne fun k => sub_ne_zero.2 fun h => ?_]
  have hb := mem_ball_diag hd k
  rw [← h] at hb
  rw [mem_sphere] at hz
  rw [mem_ball] at hb
  linarith

theorem radC_nonneg_diag {d : ι → ℝ} (hd : ∀ k, 0 < d k) [Nonempty ι] :
    0 ≤ radC (cx (diagonal d)) := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  have hb := mem_ball_diag hd k
  rw [mem_ball] at hb
  linarith [dist_nonneg (x := (d k : ℂ)) (y := ctrC (cx (diagonal d)))]

/-- The holomorphic calculus of a positive diagonal matrix (Cauchy's formula). -/
theorem matHoloC_diagonal {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) {d : ι → ℝ}
    (hd : ∀ k, 0 < d k) : matHoloC f (diagonal d) = diagonal fun k => f (d k) := by
  ext i j
  by_cases hne : Nonempty ι
  swap; · exact absurd ⟨i⟩ hne
  have hR := radC_nonneg_diag hd
  rw [matHoloC_apply]
  have hcl : DiffContOnCl ℂ f (ball (ctrC (cx (diagonal d))) (radC (cx (diagonal d)))) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ ?_]
    · exact fun z hz => (hf z (closedBall_re_pos hd hz)).differentiableWithinAt
    · obtain ⟨k⟩ := hne
      have hb := mem_ball_diag hd k
      rw [mem_ball] at hb
      exact (lt_of_le_of_lt dist_nonneg hb).ne'
  by_cases hij : i = j
  · subst hij
    rw [circleIntegral.integral_congr hR (g := fun z => (z - d i)⁻¹ • f z) fun z hz => by
      simp only [inv_sub_diag_on_sphere hd hz, diagonal_apply_eq, smul_eq_mul]; ring]
    rw [← smul_eq_mul, hcl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_diag hd i)]
    simp
  · rw [circleIntegral.integral_congr hR (g := fun _ => 0) fun z hz => by
      simp only [inv_sub_diag_on_sphere hd hz, diagonal_apply_ne _ hij, mul_zero]]
    simp [diagonal_apply_ne _ hij, circleIntegral]

theorem circleIntegrable_diag {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) {d : ι → ℝ}
    (hd : ∀ k, 0 < d k) (k l : ι) :
    CircleIntegrable (fun z => f z * (z • (1 : Matrix ι ι ℂ) - cx (diagonal d))⁻¹ k l)
      (ctrC (cx (diagonal d))) (radC (cx (diagonal d))) := by
  have hne : Nonempty ι := ⟨k⟩
  have hR := radC_nonneg_diag hd
  have hsub : sphere (ctrC (cx (diagonal d))) (radC (cx (diagonal d))) ⊆
      closedBall (ctrC (cx (diagonal d))) (radC (cx (diagonal d))) := sphere_subset_closedBall
  refine ContinuousOn.circleIntegrable hR ?_
  have hc : ContinuousOn (fun z => f z * (diagonal fun k => (z - d k)⁻¹ : Matrix ι ι ℂ) k l)
      (sphere (ctrC (cx (diagonal d))) (radC (cx (diagonal d)))) := by
    refine ContinuousOn.mul (fun z hz => (hf z (closedBall_re_pos hd (hsub hz))).continuousAt.continuousWithinAt) ?_
    by_cases hkl : k = l
    · subst hkl
      simp only [diagonal_apply_eq]
      refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h => ?_
      have hb := mem_ball_diag hd k
      rw [sub_eq_zero.1 h] at hz
      rw [mem_sphere] at hz; rw [mem_ball] at hb; linarith
    · simp only [diagonal_apply_ne _ hkl]; exact continuousOn_const
  exact hc.congr fun z hz => by simp only [inv_sub_diag_on_sphere hd hz]

/-! ## Positive definite symmetric matrices -/

theorem spectral_real {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  conv_lhs => rw [hM.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

theorem eigU_orth {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hM.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

theorem eigU_orth' {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix ι ι ℝ) * (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- `matHoloC f M = U diag(f(d)) Uᵀ` for `M = U diag(d) Uᵀ`, `U` orthogonal, `d > 0`. -/
theorem matHoloC_of_spec {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) {M U : Matrix ι ι ℝ}
    {d : ι → ℝ} (hd : ∀ k, 0 < d k) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hM : M = U * diagonal d * Uᵀ) :
    matHoloC f M = cx U * (diagonal fun k => f (d k)) * (cx U)ᵀ := by
  subst hM
  rw [matHoloC_conj f hU hU' _ (circleIntegrable_diag hf hd), matHoloC_diagonal hf hd]

theorem orth_mul {A B : Matrix ι ι ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) : (A * B)ᵀ * (A * B) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul, hB]

theorem orth_mul' {A B : Matrix ι ι ℝ} (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) : (A * B) * (A * B)ᵀ = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

/-- **`matHoloC f (RMRᵀ) = R matHoloC f M Rᵀ`** for orthogonal `R` and positive definite symmetric `M`. -/
theorem matHoloC_orth {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {R : Matrix ι ι ℝ} (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    matHoloC f (R * M * Rᵀ) = cx R * matHoloC f M * (cx R)ᵀ := by
  have hsp := spectral_real hM.1
  have hU := eigU_orth hM.1
  have hU' := eigU_orth' hM.1
  have hd := hM.eigenvalues_pos
  generalize (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) = U at hsp hU hU'
  generalize hM.1.eigenvalues = d at hsp hd
  have e : R * M * Rᵀ = (R * U) * diagonal d * (R * U)ᵀ := by
    rw [hsp, transpose_mul]; simp only [Matrix.mul_assoc]
  rw [matHoloC_of_spec hf hd (orth_mul hR hU) (orth_mul' hR' hU') e, matHoloC_of_spec hf hd hU hU' hsp,
    cx_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem log_differentiableAt (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ Complex.log z :=
  differentiableAt_log (mem_slitPlane_iff.2 (Or.inl hz))

/-- **`Re Tr log M = log det M`** for a positive definite symmetric `M`. -/
theorem trace_matHoloC_log {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∑ i, (matHoloC Complex.log M i i).re = Real.log M.det := by
  have hsp := spectral_real hM.1
  have hU := eigU_orth hM.1
  have hU' := eigU_orth' hM.1
  have hd := hM.eigenvalues_pos
  have hdet := hM.1.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hdet
  rw [hdet]
  generalize (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) = U at hsp hU hU'
  generalize hM.1.eigenvalues = d at hsp hd
  rw [matHoloC_of_spec log_differentiableAt hd hU hU' hsp]
  have ht : ∑ i, (cx U * (diagonal fun k => Complex.log (d k)) * (cx U)ᵀ) i i =
      trace (diagonal fun k => Complex.log (d k)) := by
    show trace _ = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, cx_orth hU, Matrix.one_mul]
  rw [← Complex.re_sum, ht, trace_diagonal, Complex.re_sum, Real.log_prod fun k _ => (hd k).ne']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_log (hd k).le, Complex.ofReal_re]

end YMFlow.M2.Proofs.FixedField.P1
