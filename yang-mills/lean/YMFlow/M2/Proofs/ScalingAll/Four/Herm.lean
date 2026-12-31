module

public import YMFlow.M2.Proofs.ScalingAll.Four.L1
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.SUChart.SUChart01

/-!
# Hermitian symmetry of the right side of (e.longlift)

For real kernels and fields, `L(-q) = conj L(q)` for `L = longliftOf p Km Kmj j B`; hence the Fourier
inversion integral of `L` is real and the real part in `LiftAll.BodyOf` is superfluous.
-/

public section

noncomputable section

open MeasureTheory Complex Matrix

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- Entrywise conjugation of a matrix. -/
abbrev mconj (M : Matrix Dir Dir ℂ) : Matrix Dir Dir ℂ := M.map star

theorem mconj_mulVec_star (M : Matrix Dir Dir ℂ) (v : Dir → ℂ) :
    mconj M *ᵥ star v = star (M *ᵥ v) := by
  funext i
  simp [mulVec, dotProduct, star_sum]

theorem mconj_conjTranspose (M : Matrix Dir Dir ℂ) : (mconj M)ᴴ = mconj Mᴴ := by
  ext i j; simp [conjTranspose_apply]

theorem mconj_inv (M : Matrix Dir Dir ℂ) : (mconj M)⁻¹ = mconj M⁻¹ := by
  have h1 : mconj M = (Mᴴ)ᵀ := by ext i j; simp
  have h2 : mconj M⁻¹ = (M⁻¹ᴴ)ᵀ := by ext i j; simp
  rw [h1, h2, ← transpose_nonsing_inv, ← conjTranspose_nonsing_inv]

theorem mconj_add (M M' : Matrix Dir Dir ℂ) : mconj (M + M') = mconj M + mconj M' := by
  ext i j; simp

theorem mconj_sub (M M' : Matrix Dir Dir ℂ) : mconj (M - M') = mconj M - mconj M' := by
  ext i j; simp

theorem exp_neg_real_mul (t : ℝ) : Complex.exp (I * ((-t : ℝ) : ℂ)) = star (Complex.exp (I * (t : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem ewave_negk (k : Dir → ℝ) (x : Pt ℤ) : ewave (-k) x = star (ewave k x) := by
  rw [Lib.SUChart.star_ewave]
  unfold ewave kdot
  congr 2
  push_cast
  simp [Finset.sum_neg_distrib]

theorem symbolK_neg (Y : Kern) (k : Dir → ℝ) : Y.symbolK (-k) = mconj (Y.symbolK k) := by
  ext i i'
  simp only [Kern.symbolK, Matrix.of_apply, Matrix.map_apply, exp_I_sum_eq_ewave]
  rw [tsum_star]
  refine tsum_congr fun z => ?_
  rw [star_mul', ewave_negk]
  simp

theorem hvec_neg (k : Dir → ℝ) : hvec (-k) = star (hvec k) := by
  funext i
  simp only [hvec, Pi.star_apply, Pi.neg_apply, star_sub, star_one]
  rw [show ((-k i : ℝ) : ℂ) = ((-(k i) : ℝ) : ℂ) from rfl, exp_neg_real_mul]

theorem projOf_star (h : Dir → ℂ) : projOf (star h) = mconj (projOf h) := by
  ext i j
  simp [projOf, vecMulVec_apply, dotProduct, star_sum, mul_comm]

theorem transInvMat_star (Y : Matrix Dir Dir ℂ) (h : Dir → ℂ) :
    transInvMat (mconj Y) (star h) = mconj (transInvMat Y h) := by
  unfold transInvMat
  by_cases hh : h = 0
  · subst hh; ext i j; simp
  · have : star h ≠ 0 := fun h0 => hh (by simpa using congrArg star h0)
    rw [if_neg hh, if_neg this, projOf_star, ← mconj_add, mconj_inv, mconj_sub]

theorem transInv_neg (Y : Kern) (k : Dir → ℝ) : Y.transInv (-k) = mconj (Y.transInv k) := by
  unfold Kern.transInv
  rw [symbolK_neg, hvec_neg, transInvMat_star]

theorem dirichletAvg_neg (ℓ : ℕ) (u : ℝ) :
    dirichletAvg ℓ ((-u : ℝ) : ℂ) = star (dirichletAvg ℓ (u : ℂ)) := by
  unfold dirichletAvg
  rw [star_mul', star_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]

theorem That_neg (b r j : ℕ) (k : Dir → ℝ) :
    That b r j (realK (-k)) = mconj (That b r j (realK k)) := by
  ext i i'
  simp only [That, Matrix.map_apply, diagonal_apply]
  split_ifs with h
  · subst h
    rw [star_mul', star_sum]
    congr 1
    · unfold whatJ
      rw [star_prod]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [star_pow]
      congr 1
      simp only [realK, Pi.neg_apply]
      exact dirichletAvg_neg _ _
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [realK, Complex.conj_ofReal]
  · simp

theorem fourierField_neg (B : Field ℤ ℝ) (k : Dir → ℝ) :
    fourierField B (-k) = star (fourierField B k) := by
  funext i
  simp only [fourierField, Pi.star_apply]
  rw [tsum_star]
  refine tsum_congr fun x => ?_
  rw [star_mul', ewave_negk]
  simp

/-- **Hermitian symmetry** of the right side of (e.longlift). -/
theorem longliftOf_neg (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (B : Field ℤ ℝ) (k : Dir → ℝ) :
    M2.LiftAll.longliftOf p Km Kmj j B (-k) = star (M2.LiftAll.longliftOf p Km Kmj j B k) := by
  unfold M2.LiftAll.longliftOf
  rw [smul_neg, transInv_neg, That_neg, symbolK_neg, fourierField_neg, mconj_conjTranspose,
    mconj_mulVec_star, mconj_mulVec_star, mconj_mulVec_star]

/-- `∫_kbox f(-q) dq = ∫_kbox f(q) dq`. -/
theorem setIntegral_kbox_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Dir → ℝ) → E) : ∫ q in kbox, f (-q) = ∫ q in kbox, f q := by
  have hk : ∀ q : Dir → ℝ, -q ∈ kbox ↔ q ∈ kbox := by
    intro q
    simp only [kbox, Set.mem_Icc, Pi.le_def, Pi.neg_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun i => by linarith [h2 i], fun i => by linarith [h1 i]⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun i => by linarith [h2 i], fun i => by linarith [h1 i]⟩
  have hm : MeasurableSet kbox := measurableSet_Icc
  rw [← integral_indicator hm, ← integral_indicator hm]
  rw [← integral_neg_eq_self (fun q => kbox.indicator f q) volume]
  congr 1
  funext q
  by_cases h : q ∈ kbox
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hk q).2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hk q).1 h'))]

/-- For a Hermitian symmetric `L`, the inversion integral is real. -/
theorem integral_wave_real {L : (Dir → ℝ) → Dir → ℂ} (hL : ∀ k, L (-k) = star (L k)) (x : Pt ℤ)
    (i : Dir) : (((∫ q in kbox, ewave q x * L q i).re : ℝ) : ℂ) = ∫ q in kbox, ewave q x * L q i := by
  set I := ∫ q in kbox, ewave q x * L q i
  have hs : star I = I := by
    simp only [I]
    show (starRingEnd ℂ) _ = _
    rw [← integral_conj]
    rw [← setIntegral_kbox_neg (fun q => ewave q x * L q i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hL, Pi.star_apply]
    rw [← Complex.star_def, star_mul', ewave_negk]
  exact Complex.conj_eq_iff_re.1 hs

end YMFlow.M2.Proofs.ScalingAll
