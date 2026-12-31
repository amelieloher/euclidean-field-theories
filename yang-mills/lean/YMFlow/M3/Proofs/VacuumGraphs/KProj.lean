module

public import YMFlow.M3.Proofs.VacuumGraphs.KGauge
public import YMFlow.Lib.Laplace.RY1

/-!
# `Π_𝔨`, `L = Π_𝔨 j` and the determinant of `[𝒟(A) | L]`

`projMat` is the matrix of `gaugeProjT` (`Π_𝔨 = 1 - 𝒟(0)(𝔨𝒟(0))⁻¹𝔨`, `proj_eq`), `lMat = Π_𝔨 j` the map from the
free coordinates to `ker 𝔨` (`k_lMat`), injective when `U` is one on the tree (`lMat_inj`). Then
`|dt[𝒟_U(A) | L]| = c · |det 𝔨𝒟_U(A)|` with `c > 0` independent of `A` (`abs_dt_eq`), and `gaugeGramT` is
`det(𝔨𝒟_U(A))²` (`gram_eq_sq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (jMat)
open YMFlow.Lib.Laplace (Comp IntLab dMat dt kMat lMat projMat)

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}
variable {tg : GaugeTarget (Torus L) N TT} {G : GaugeKernels (Torus L) N TT} {U : Field (Torus L) (SU N)}

theorem proj_eq [Fintype (Comp tg)] :
    projMat b tg G U = 1 - dMat b U 0 * (invMat b tg G U * kMat tg G U) := by
  refine Matrix.ext fun i j => ?_
  simp only [projMat, gaugeProjT, Matrix.sub_apply]
  congr 1
  rw [sum_int (b := b) (fun φ => gaugeDKer U 0 i φ * gaugeNT tg G b U φ j)]
  simp only [mul_apply, dMat]
  refine Finset.sum_congr rfl fun φ _ => ?_
  congr 1
  rw [gaugeNT, if_neg φ.2, tsum_comp]
  rfl

theorem k_proj [Fintype (Comp tg)] (hr : (kMat tg G U * dMat b U 0) * invMat b tg G U = 1) :
    kMat tg G U * projMat b tg G U = 0 := by
  rw [proj_eq, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (invMat b tg G U),
    ← Matrix.mul_assoc (kMat tg G U), hr, Matrix.one_mul, sub_self]

theorem k_lMat [Fintype (Comp tg)] (hr : (kMat tg G U * dMat b U 0) * invMat b tg G U = 1) :
    kMat tg G U * lMat b tg G U = 0 := by
  rw [lMat, ← Matrix.mul_assoc, k_proj hr, Matrix.zero_mul]

theorem gram_eq [Fintype (Comp tg)] (A : Field (Torus L) (Lie N)) :
    gaugeGramT tg G b U A = ((kMat tg G U * dMat b U A)ᵀ * (kMat tg G U * dMat b U A)).det := by
  unfold gaugeGramT
  congr 1
  refine Matrix.ext fun φ φ' => ?_
  rw [tsum_comp]
  simp only [mul_apply, transpose_apply, kMat, dMat]

/-- Two matrices inverse to each other on both sides have as many rows as columns. -/
theorem card_eq_of_inv {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ}
    {B : Matrix n m ℝ} (h1 : B * A = 1) (h2 : A * B = 1) : Fintype.card m = Fintype.card n := by
  have inj : ∀ {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ)
      (B : Matrix q p ℝ), B * A = 1 → Fintype.card q ≤ Fintype.card p := by
    intro p q _ _ _ _ A B h
    have hinj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      rw [mulVecLin_apply] at hv
      rw [← one_mulVec v, ← h, ← mulVec_mulVec, hv, mulVec_zero]
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fintype_fun_eq_card] using this
  exact le_antisymm (inj B A h2) (inj A B h1)

theorem lMat_inj (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) [Fintype (Comp tg)]
    {w : FreeLinkT b L N → ℝ} (hw : lMat b tg G U *ᵥ w = 0) : w = 0 := by
  rw [lMat, proj_eq, Matrix.sub_mul, Matrix.one_mul, sub_mulVec] at hw
  rw [Matrix.mul_assoc, ← mulVec_mulVec] at hw
  have hv : fromCols (dMat b U 0) (jMat b L N) *ᵥ
      Sum.elim (-((invMat b tg G U * kMat tg G U * jMat b L N) *ᵥ w)) w = 0 := by
    rw [fromCols_mulVec_sumElim, mulVec_neg, neg_add_eq_sub]
    exact hw
  exact (tree_inj (Lc := Lc) h U hU _ _ hv).2

theorem det_gramL_ne (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) [Fintype (Comp tg)] :
    ((lMat b tg G U)ᵀ * lMat b tg G U).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_zero_iff (M := (lMat b tg G U)ᵀ * lMat b tg G U)).2 h0
  apply hv0
  refine lMat_inj (Lc := Lc) (tg := tg) (G := G) h hU ?_
  have e1 : v ⬝ᵥ ((lMat b tg G U)ᵀ * lMat b tg G U) *ᵥ v = 0 := by rw [hv, dotProduct_zero]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at e1
  set z := lMat b tg G U *ᵥ v
  funext i
  have hz : ∑ j, z j * z j = 0 := e1
  have hle : z i * z i ≤ ∑ j, z j * z j :=
    Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have : z i * z i = 0 := le_antisymm (hz ▸ hle) (mul_self_nonneg _)
  exact mul_self_eq_zero.1 this

theorem gram_eq_sq [Fintype (Comp tg)] (σ : IntLab b L N ≃ Comp tg) (A : Field (Torus L) (Lie N)) :
    gaugeGramT tg G b U A = ((kMat tg G U * dMat b U A).submatrix σ id).det ^ 2 := by
  rw [gram_eq, det_gram]

theorem det_kD0_ne [Fintype (Comp tg)] (σ : IntLab b L N ≃ Comp tg)
    (hr : (kMat tg G U * dMat b U 0) * invMat b tg G U = 1) :
    ((kMat tg G U * dMat b U 0).submatrix σ id).det ≠ 0 := by
  have e : (kMat tg G U * dMat b U 0).submatrix σ id * (invMat b tg G U).submatrix id σ = 1 := by
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, hr, submatrix_one_equiv]
  intro h0
  have := congrArg Matrix.det e
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this

/-- **`|dt[𝒟_U(A) | L]| = c |det 𝔨𝒟_U(A)|`** with `c > 0` independent of `A` (B:25). -/
theorem abs_dt_eq (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) [Fintype (Comp tg)]
    (hr : (kMat tg G U * dMat b U 0) * invMat b tg G U = 1) (σ : IntLab b L N ≃ Comp tg)
    (e : FLabT L N ≃ IntLab b L N ⊕ FreeLinkT b L N) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Field (Torus L) (Lie N),
      |dt e (fromCols (dMat b U A) (lMat b tg G U))| = c * |((kMat tg G U * dMat b U A).submatrix σ id).det| := by
  have key := fun A => det_kgauge e σ (kMat tg G U) (dMat b U A) (lMat b tg G U) (k_lMat hr)
  have hL := det_gramL_ne (Lc := Lc) (tg := tg) (G := G) h hU
  have hR : (rowsK e σ (kMat tg G U) (lMat b tg G U)).det ≠ 0 := by
    intro h0
    have := key 0
    rw [h0, zero_mul] at this
    exact mul_ne_zero (det_kD0_ne σ hr) hL this.symm
  refine ⟨|((lMat b tg G U)ᵀ * lMat b tg G U).det| / |(rowsK e σ (kMat tg G U) (lMat b tg G U)).det|,
    div_pos (abs_pos.2 hL) (abs_pos.2 hR), fun A => ?_⟩
  have k := congrArg abs (key A)
  rw [abs_mul, abs_mul] at k
  field_simp
  linarith [k]

end YMFlow.M3.Proofs.VacuumGraphs
