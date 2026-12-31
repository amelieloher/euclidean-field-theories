module

public import YMFlow.M3.Proofs.Kernels.RayPG

/-!
# l.kernels, helper: the kernels of the continuum as polynomials in `t`

The entries of `G̊_R(x)`, `S̊_R(x)`, `N̊_R(x)` are polynomials in `t` with the coefficients `EX`; the polynomials `𝒢̇`, `𝒮̇` are
the coefficients of `log R` in `PL`.
-/

@[expose] public section

noncomputable section

open Set Complex Filter Topology

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ}

/-- The coefficients of a polynomial. -/
lemma taylorCoeff_poly (M : ℕ) (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ 2) (hM : j < M) :
    taylorCoeff j (fun t => ∑ n ∈ Finset.range M, t ^ n * a n) = a j := by
  rw [Lib.Taylor.taylorCoeff_sum (Finset.range M) (f := fun n t => t ^ n * a n) (fun n => (contDiff_id.pow n).mul contDiff_const) hj]
  simp only [Lib.Taylor.taylorCoeff_pow_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hM)]

lemma vs_eq {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) : vs R x = (varsig R x : ℂ) := by
  have h1 : 0 < esq x := lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hx) 2) (Lib.Resolvent.sq_norm_le_esq x)
  have h2 : varsig R x = 1 / 2 * Real.log (esq x) - Real.log R := by
    unfold varsig enorm4
    rw [Real.log_div (Real.sqrt_pos.2 h1).ne' hR.ne', Real.log_sqrt h1.le]; ring
  rw [h2]; unfold vs lgC; push_cast; ring

lemma qfC_eq (x : Dir → ℝ) : qfC x = (qfrak x : ℂ) := by
  unfold qfC esqC qfrak esq
  rw [Fin.sum_univ_four]; push_cast; ring

lemma prp_some (i : Dir) (x : Dir → ℝ) : prp (some i) x = (perpV x i : ℂ) := by
  unfold prp perpV Matrix.mulVec dotProduct
  rw [ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => (ofReal_mul _ _).symm

lemma prp_none (x : Dir → ℝ) : prp none x = 0 :=
  Finset.sum_eq_zero fun a _ => by rw [show OmU none (some a) = 0 from rfl, ofReal_zero, zero_mul]

lemma Om2_some (i j : Dir) : Om2 (some i) (some j) = ((OmegaM * OmegaM) i j : ℂ) := by
  unfold Om2
  rw [Fintype.sum_option, show OmU (some i) none = 0 from rfl, ofReal_zero, zero_mul, zero_add, Matrix.mul_apply, ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => (ofReal_mul _ _).symm

lemma Om2_none : Om2 none none = 0 :=
  Finset.sum_eq_zero fun a _ => by rw [show OmU none a = 0 from rfl, ofReal_zero, zero_mul]

lemma one_apply_ite (o o' : Option Dir) (α β : LieIdx N) :
    (1 : Matrix (Ui N) (Ui N) ℂ) (o, α) (o', β) = (if o = o' then 1 else 0) * ((1 : LieEnd N) α β : ℂ) := by
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : o = o' <;> by_cases h2 : α = β <;> simp [h1, h2]

lemma zfrak_sq (X : Lie N) (t : ℝ) : zfrak X t * zfrak X t = t ^ 2 • (adMat X * adMat X) := by
  unfold zfrak; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

/-- The entries of `S̊_R`. -/
lemma Scirc_poly (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (α β : LieIdx N) :
    (Scirc X t R x α β : ℂ) = ∑ n ∈ Finset.range 3, (t : ℂ) ^ n * EX X R n (none, α) (none, β) x := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : Scirc X t R x α β = (1 / (4 * Real.pi ^ 2)) * ((esq x)⁻¹ * (1 : LieEnd N) α β -
      (esq x / 64 + qfrak x * varsig R x / 48) * (t ^ 2 * (adMat X * adMat X) α β)) := by
    unfold Scirc
    rw [zfrak_sq]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [h1]
  simp only [EX, W2, Zf, Om2_none, prp_none, one_apply_ite, dO, show OmU none none = 0 from rfl, vs_eq hR hx, qfC_eq, rad,
    esqC, A2, c4]
  push_cast
  ring

/-- The entries of `G̊_R`. -/
lemma Gcirc_poly (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (i j : Dir) (α β : LieIdx N) :
    (Gcirc X t R i j x α β : ℂ) = ∑ n ∈ Finset.range 3, (t : ℂ) ^ n * EX X R n (some i, α) (some j, β) x := by
  have h1 : Gcirc X t R i j x α β = (if i = j then Scirc X t R x α β else 0) + (1 / (4 * Real.pi ^ 2)) *
      (-(varsig R x * OmegaM i j) * (t * adMat X α β) + ((esq x * varsig R x / 4 - esq x / 6) * (OmegaM * OmegaM) i j +
        perpV x i * perpV x j / 12) * (t ^ 2 * (adMat X * adMat X) α β)) := by
    unfold Gcirc
    rw [zfrak_sq, zfrak]
    by_cases h : i = j
    · simp only [if_pos h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [if_neg h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  rw [h1, ofReal_add]
  have h2 : ((if i = j then Scirc X t R x α β else 0 : ℝ) : ℂ) =
      (if i = j then 1 else 0) * ∑ n ∈ Finset.range 3, (t : ℂ) ^ n * EX X R n (none, α) (none, β) x := by
    rw [← Scirc_poly X t hR hx]; by_cases h : i = j <;> simp [h]
  rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [EX, W2, Zf, Qf, Om2_none, Om2_some, prp_none, prp_some, one_apply_ite, dO, show OmU none none = 0 from rfl,
    show OmU (some i) (some j) = OmegaM i j from rfl, vs_eq hR hx, qfC_eq, rad, esqC, A2, c4, Option.some.injEq]
  push_cast
  ring

/-! ## The dependence on `R` -/

/-- The coefficient of `log R`. -/
def PLd (X : Lie N) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : ℂ :=
  match n with
  | 1 => c4 * (OmU p.1 p'.1 : ℂ) * ((adMat X p.2 p'.2 : ℝ) : ℂ)
  | 2 => c4 * A2 X p.2 p'.2 * (dO p.1 p'.1 * (qfC d / 48) - Om2 p.1 p'.1 * (esqC d / 4))
  | _ => 0

lemma PL_log (X : Lie N) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (p p' : Ui N) (d : Dir → ℝ) :
    PL X R n p p' d = PL X 1 n p p' d + (Real.log R : ℂ) * PLd X n p p' d := by
  interval_cases n <;> simp only [PL, PLd, Real.log_one, ofReal_zero] <;> ring

lemma EX_log (X : Lie N) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (p p' : Ui N) (d : Dir → ℝ) :
    EX X R n p p' d = EX X 1 n p p' d + (Real.log R : ℂ) * PLd X n p p' d := by
  rw [EX_eq X R hn, EX_eq X 1 hn, PL_log X R hn]; ring

lemma Sdot_poly (X : Lie N) (t : ℝ) (x : Dir → ℝ) (α β : LieIdx N) :
    (Sdot X t x α β : ℂ) = ∑ n ∈ Finset.range 3, (t : ℂ) ^ n * PLd X n (none, α) (none, β) x := by
  have h1 : Sdot X t x α β = qfrak x / (192 * Real.pi ^ 2) * (t ^ 2 * (adMat X * adMat X) α β) := by
    unfold Sdot
    rw [zfrak_sq]
    simp only [Matrix.smul_apply, smul_eq_mul]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [PLd, dO, Om2_none, show OmU none none = 0 from rfl, qfC_eq, A2, c4, if_true]
  push_cast
  field_simp
  ring

lemma Gdot_poly (X : Lie N) (t : ℝ) (i j : Dir) (x : Dir → ℝ) (α β : LieIdx N) :
    (Gdot X t i j x α β : ℂ) = ∑ n ∈ Finset.range 3, (t : ℂ) ^ n * PLd X n (some i, α) (some j, β) x := by
  have h1 : Gdot X t i j x α β = 1 / (4 * Real.pi ^ 2) * (OmegaM i j * (t * adMat X α β) +
      ((if i = j then qfrak x / 48 else 0) - esq x / 4 * (OmegaM * OmegaM) i j) * (t ^ 2 * (adMat X * adMat X) α β)) := by
    unfold Gdot
    rw [zfrak_sq, zfrak]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [PLd, dO, Om2_some, show OmU (some i) (some j) = OmegaM i j from rfl, qfC_eq, A2, c4, Option.some.injEq, esqC]
  by_cases h : i = j
  · simp only [if_pos h]; push_cast; ring
  · simp only [if_neg h]; push_cast; ring

/-- From the complex polynomial to the coefficients. -/
lemma taylorCoeff_cpoly (M : ℕ) {f : ℝ → ℝ} {a : ℕ → ℂ} (h : ∀ t, (f t : ℂ) = ∑ n ∈ Finset.range M, (t : ℂ) ^ n * a n)
    {j : ℕ} (hj : j ≤ 2) (hM : j < M) : taylorCoeff j f = (a j).re ∧ ContDiff ℝ 2 f := by
  have e : f = fun t => ∑ n ∈ Finset.range M, t ^ n * (a n).re := by
    funext t
    have := congrArg re (h t)
    rw [ofReal_re, re_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ofReal_pow, re_ofReal_mul]
  rw [e]
  exact ⟨taylorCoeff_poly M _ hj hM, ContDiff.sum fun n _ => (contDiff_id.pow n).mul contDiff_const⟩

end YMFlow.M3.Proofs.Kernels
