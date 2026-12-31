module

public import YMFlow.M3.Proofs.Kernels.QData
public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# l.kernels, helper: coercivity of `q̂₀`

At order zero the colour blocks of `q̂₀` are `Φ(κ̂_α + hh*)Φ*` (`Φ = diag(e^{-ik_i/2})`, the helper Sp.Ord0) and
`κ̂_α ≥ cK̂₀` (the Loewner bound of l.km for every `K_m`, in the limit `K_m → H(0)` of the helper Sp.Kappa);
`K̂₀ + hh* = |h|²I` and `c ≤ 1` give `Re x*q̂₀x ≥ c|h|²|x|²`. Hence `q̂₀⁻¹ ∈ S^{-2}`.
-/

@[expose] public section

noncomputable section

open Set

open scoped ComplexOrder MatrixOrder ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The colour block `κ̂_α(k)` of the order zero of `𝒦`. -/
def kap (W : LocalTerms N c Cj) (α : LieIdx N) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => ∑' z : Pt ℤ, (Lib.Laplace.HS W (Lib.Laplace.eO i) (z, i') (lieBasis N α) (lieBasis N α) : ℂ) * Lib.Laplace.Ez k z

lemma qh0_diag (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i i' : Dir) (α : LieIdx N) (k : Dir → ℝ) :
    qh W X 0 k (i, α) (i', α) = Lib.Laplace.phs k i i' * (kap W α k i i' + hvec k i * star (hvec k i')) := by
  rw [qh, Matrix.of_apply, kap, Matrix.of_apply, mul_add,
    ← Lib.Laplace.tsum_wv i i' k (fun e' => Lib.Laplace.HS W (Lib.Laplace.eO i) e' (lieBasis N α) (lieBasis N α)), ← Lib.Laplace.tsum_DDs i i' k,
    ← (Lib.Laplace.summable_exp_HS W i i' k α).tsum_add (Lib.Laplace.summable_exp_DDs i i' k)]
  refine tsum_congr fun e' => ?_
  rw [Lib.Torus.ph, Lib.Laplace.cc, Lib.Laplace.cf_zero W hX, Matrix.one_apply_eq, mul_one]
  push_cast
  ring

lemma qh0_off (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1) (i i' : Dir) {α β : LieIdx N} (h : α ≠ β)
    (k : Dir → ℝ) : qh (Fd.Winf 0).toLocalTerms X 0 k (i, α) (i', β) = 0 := by
  rw [qh, Matrix.of_apply, Lib.Torus.gS]
  simp [Lib.Laplace.cc_offdiag Fd hX i' (Lib.Laplace.eO i) h, Lib.Torus.ph]

/-- `|y*My| ≤ B(Σ|y_i|)²` for entries at most `B`. -/
lemma norm_quad_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) {B : ℝ} (hB : ∀ i j, ‖M i j‖ ≤ B) (y : ι → ℂ) :
    ‖star y ⬝ᵥ Matrix.mulVec M y‖ ≤ B * (∑ i, ‖y i‖) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
  have := hB i j
  have h1 := norm_nonneg (y i)
  have h2 := norm_nonneg (y j)
  calc ‖y i‖ * (‖M i j‖ * ‖y j‖) ≤ ‖y i‖ * (B * ‖y j‖) := by gcongr
    _ = _ := by ring

/-- The entries of `κ̂_α - K̂_m` are exponentially small in `m`. -/
lemma kap_sub_le (Fd : M2.PertFlow K q) : ∃ c' C : ℝ, 0 < c' ∧ ∀ (m : ℕ) (α : LieIdx N) (k : Dir → ℝ) (i i' : Dir),
    ‖kap (Fd.Winf 0).toLocalTerms α k i i' - (Kseq K.params m).symbolK k i i'‖ ≤ C * Real.exp (-(c' * m)) := by
  obtain ⟨c', C, hc', hb⟩ := Lib.Laplace.kseq_limit Fd
  refine ⟨c', C, hc', fun m α k i i' => ?_⟩
  let W0 := (Fd.Winf 0).toLocalTerms
  let a : Pt ℤ → ℝ := fun z => Lib.Laplace.HS W0 ((0 : Pt ℤ), i) (z, i') (lieBasis N α) (lieBasis N α)
  let b : Pt ℤ → ℝ := fun z => Kseq K.params m ((0 : Pt ℤ), i) (z, i')
  obtain ⟨hs, hle⟩ := hb m ((0 : Pt ℤ), i) α α
  rw [if_pos rfl] at hs hle
  simp only [mul_one] at hs hle
  have hs' : Summable fun z => |b z - a z| := hs.comp_injective (Lib.Laplace.inj_link i')
  have ha : Summable a := (Lib.Laplace.summable_HS W0 _ α α).comp_injective (Lib.Laplace.inj_link i')
  have hb' : Summable b := (ha.add (hs'.of_abs)).congr fun z => by ring
  have h2 : ∑' z, |a z - b z| ≤ ∑' e', |Kseq K.params m ((0 : Pt ℤ), i) e' -
      Lib.Laplace.HS W0 ((0 : Pt ℤ), i) e' (lieBasis N α) (lieBasis N α)| := by
    have := tsum_comp_le_tsum_of_inj hs (fun _ => abs_nonneg _) (Lib.Laplace.inj_link i')
    refine le_trans (le_of_eq ?_) this
    exact tsum_congr fun z => abs_sub_comm _ _
  refine le_trans (le_of_eq ?_) ((Lib.Laplace.norm_tsum_sub_le ha hb' k).trans (h2.trans hle))
  rfl

/-- The Loewner bound `cK̂₀ ≤ κ̂_α` (quadratic forms, real parts). -/
lemma kap_ge (hK : M2.KmAll.Stmt N ε K) (Fd : M2.PertFlow K q) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧ ∀ (α : LieIdx N) (k : Dir → ℝ) (y : Dir → ℂ),
      c0 * (star y ⬝ᵥ Matrix.mulVec (symbolK0 k) y).re ≤ (star y ⬝ᵥ Matrix.mulVec (kap (Fd.Winf 0).toLocalTerms α k) y).re := by
  obtain ⟨-, -, c0, ν, C, hc0, hc1, -, -, hm, -⟩ := hK
  obtain ⟨c', C', hc', hkap⟩ := kap_sub_le Fd
  refine ⟨c0, hc0, hc1, fun α k y => ?_⟩
  refine Lib.Laplace.le_of_exp (A := C' * (∑ i, ‖y i‖) ^ 2) hc' fun m => ?_
  have hL := ((hm m 0).1.2.2.2.1 k).1
  rw [Matrix.le_iff] at hL
  have h0 := hL.dotProduct_mulVec_nonneg y
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul] at h0
  have h1 := (Complex.le_def.1 h0).1
  simp only [Complex.zero_re, Complex.sub_re, smul_eq_mul] at h1
  rw [Complex.re_ofReal_mul] at h1
  set Km := (Kseq K.params m).symbolK k
  have h2 : ‖star y ⬝ᵥ Matrix.mulVec (Km - kap (Fd.Winf 0).toLocalTerms α k) y‖ ≤
      C' * Real.exp (-(c' * m)) * (∑ i, ‖y i‖) ^ 2 :=
    norm_quad_le _ (fun i j => by rw [Matrix.sub_apply, norm_sub_rev]; exact hkap m α k i j) y
  rw [Matrix.sub_mulVec, dotProduct_sub] at h2
  have h3 := (Complex.re_le_norm _).trans h2
  rw [Complex.sub_re] at h3
  nlinarith [Real.exp_pos (-(c' * m))]

lemma vecMulVec_mulVec (a b y : Dir → ℂ) :
    Matrix.mulVec (Matrix.vecMulVec a b) y = fun i => a i * (b ⬝ᵥ y) := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- `Re y*(κ̂_α + hh*)y ≥ c|h|²|y|²`. -/
lemma block_ge {c0 : ℝ} (hc1 : c0 ≤ 1) {M : Matrix Dir Dir ℂ} (k : Dir → ℝ) (y : Dir → ℂ)
    (hM : c0 * (star y ⬝ᵥ Matrix.mulVec (symbolK0 k) y).re ≤ (star y ⬝ᵥ Matrix.mulVec M y).re) :
    c0 * hsq k * ∑ i, ‖y i‖ ^ 2 ≤
      (star y ⬝ᵥ Matrix.mulVec (M + Matrix.vecMulVec (hvec k) (star (hvec k))) y).re := by
  set s := star (hvec k) ⬝ᵥ y
  have hss : (star y ⬝ᵥ fun i => hvec k i * s).re = ‖s‖ ^ 2 := by
    have : (star y ⬝ᵥ fun i => hvec k i * s) = star s * s := by
      simp only [s, dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hyy : (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hS : (star y ⬝ᵥ Matrix.mulVec (symbolK0 k) y).re = hsq k * ∑ i, ‖y i‖ ^ 2 - ‖s‖ ^ 2 := by
    rw [symbolK0, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.sub_re, hss, smul_eq_mul, Complex.re_ofReal_mul, hyy]
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, vecMulVec_mulVec, hss]
  rw [hS] at hM
  have h0 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
  nlinarith

end YMFlow.M3.Proofs.Kernels
