module

public import YMFlow.M2.Proofs.DetInterp.Pos

/-!
# x.detinterp, helper: positivity of `𝒜*𝒬𝒜 + ∇∇* + η²` and `∇*∇ + η²` (11:354-356)

Symbols at `t = 0` of sums, products and adjoints of covariant `t`-kernels; a Hermitian `K̂` with `K̂∇̂ = 0`
and `K̂ + ∇̂∇̂* ≥ 0` is `≥ 0` (on an eigenvector with eigenvalue `λ ≠ 0`, `∇̂*` vanishes); block sums.
-/

public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Lin

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A Hermitian `K` with `DK = 0` and `K + D ≥ 0` is `≥ 0`. -/
theorem psd_of_kill {K D : Matrix ι ι ℂ} (hK : K.IsHermitian) (hDK : D * K = 0)
    (hP : (K + D).PosSemidef) : K.PosSemidef := by
  rw [hK.posSemidef_iff_eigenvalues_nonneg]
  intro j
  set v : ι → ℂ := ⇑(hK.eigenvectorBasis j)
  set lam : ℝ := hK.eigenvalues j
  show 0 ≤ lam
  have hv : K *ᵥ v = (lam : ℂ) • v := by
    rw [hK.mulVec_eigenvectorBasis j]; ext i; simp [v, lam, Complex.real_smul]
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := (hK.eigenvectorBasis).orthonormal.1 j
    have h2 : hK.eigenvectorBasis j = 0 := by
      ext i; exact congrFun h i
    rw [h2, norm_zero] at h1; exact zero_ne_one h1
  have hs : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv0
  by_contra hneg'
  have hneg : lam < 0 := not_le.1 hneg'
  have hlam : (lam : ℂ) ≠ 0 := by exact_mod_cast hneg.ne
  have hDv : D *ᵥ v = 0 := by
    have e : v = (lam : ℂ)⁻¹ • (K *ᵥ v) := by rw [hv, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [e, mulVec_smul, mulVec_mulVec, hDK, zero_mulVec, smul_zero]
  have h1 := hP.re_dotProduct_nonneg v
  rw [add_mulVec, hDv, add_zero, hv, dotProduct_smul, smul_eq_mul] at h1
  have h2 : RCLike.re ((lam : ℂ) * (star v ⬝ᵥ v)) = lam * (star v ⬝ᵥ v).re := by
    simp
  rw [h2] at h1
  have h3 : 0 < (star v ⬝ᵥ v).re := by
    have := (Complex.lt_def.1 hs).1; simpa using this
  nlinarith

omit [DecidableEq ι] in
/-- Block sums of positive semidefinite matrices. -/
theorem psd_blk {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at hA hD ⊢
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun x => ?_⟩
  rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have e : star (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    funext i; rcases i with i | i <;> rfl
  rw [e, sumElim_dotProduct_sumElim]
  exact add_nonneg (hA.2 _) (hD.2 _)

end Lin

section Sym

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem tSymbol_add' {Xz Yz : Pt ℤ → Fin 3 → Matrix ι ι ℝ} {X Y : TKernel ι ι} {adE : Matrix ι ι ℝ}
    (hX : X.IsCovariantWith adE adE Xz) (hY : Y.IsCovariantWith adE adE Yz) (n : Fin 3) (k : Dir → ℝ) :
    tSymbol (fun z n => Xz z n + Yz z n) n k = tSymbol Xz n k + tSymbol Yz n k := by
  have h := tSymbol_lin hX hY 1 n k
  simp only [one_smul, Complex.ofReal_one] at h
  exact h

end Sym

section Box

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ}

omit [DecidableEq κ] in
/-- **`𝒜*𝒬𝒜 + ∇∇* + η²` is positive** for `𝒬 ≥ 0` self-adjoint (symbol at `t = 0`) and `η ≠ 0`. -/
theorem posCov_box (hE : adE.transpose = -adE) (hF : adF.transpose = -adF) {A Q : TKernel ι ι}
    {D : TKernel ι κ} (hA : M2.IsCov adE adE A) (hQ : M2.IsCov adE adE Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adE adE Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    (hD : M2.IsCov adE adF D) {η : ℝ} (hη : η ≠ 0) :
    M2.IsPosCov adE (A.adj.mul (Q.mul A) + D.mul D.adj + (η ^ 2) • TKernel.one) := by
  obtain ⟨Az, hAc⟩ := hA
  obtain ⟨Qz, hQc⟩ := hQ
  obtain ⟨Dz, hDc⟩ := hD
  have hAa := cov_adj_real hE hE hAc
  have hQA := cov_mul_real hQc hAc
  have h1 := cov_mul_real hAa hQA
  have hDa := cov_adj_real hE hF hDc
  have h2 := cov_mul_real hDc hDa
  have h12 := cov_add h1 h2
  have h3 := cov_smul (η ^ 2) (cov_one adE (ι := ι))
  have h := cov_add h12 h3
  refine ⟨_, h, ?_, fun k => ?_⟩
  · rw [YMFlow.Lib.SUChart.adj_add, YMFlow.Lib.SUChart.adj_add, adj_smul, adj_one,
      YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj,
      YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj, hQa,
      rmul_assoc (kbt_of_cov hAa) (kbt_of_cov hQc) (kbt_of_cov hAc)]
  · rw [tSymbol_add' h12 h3, tSymbol_add' h1 h2, tSymbol_smul, tSymbol_oneZr,
      (prod_symbol hAa hQA h1 k).1, (prod_symbol hQc hAc hQA k).1, (prod_symbol hDc hDa h2 k).1,
      adj_symbol hE hE hAc hAa, adj_symbol hE hF hDc hDa]
    have hp1 : ((tSymbol Az 0 k)ᴴ * (tSymbol Qz 0 k * tSymbol Az 0 k)).PosSemidef := by
      rw [← Matrix.mul_assoc]; exact (hQp Qz hQc k).conjTranspose_mul_mul_same _
    have hp2 := posSemidef_self_mul_conjTranspose (tSymbol Dz 0 k)
    have hp3 : (((η ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
      have : (0 : ℝ) < η ^ 2 := by positivity
      rw [Matrix.smul_one_eq_diagonal]
      exact posDef_diagonal_iff.2 fun _ => Complex.zero_lt_real.2 this
    exact Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.add hp1 hp2) hp3

omit [DecidableEq ι] in
/-- **`∇*∇ + η²` is positive** for `η ≠ 0`. -/
theorem posCov_lap (hE : adE.transpose = -adE) (hF : adF.transpose = -adF) {D : TKernel ι κ}
    (hD : M2.IsCov adE adF D) {η : ℝ} (hη : η ≠ 0) :
    M2.IsPosCov adF (D.adj.mul D + (η ^ 2) • TKernel.one) := by
  obtain ⟨Dz, hDc⟩ := hD
  have hDa := cov_adj_real hE hF hDc
  have h1 := cov_mul_real hDa hDc
  have h3 := cov_smul (η ^ 2) (cov_one adF (ι := κ))
  have h := cov_add h1 h3
  refine ⟨_, h, ?_, fun k => ?_⟩
  · rw [YMFlow.Lib.SUChart.adj_add, adj_smul, adj_one, YMFlow.Lib.SUChart.adj_mul,
      YMFlow.Lib.SUChart.adj_adj]
  · rw [tSymbol_add' h1 h3, tSymbol_smul, tSymbol_oneZr, (prod_symbol hDa hDc h1 k).1,
      adj_symbol hE hF hDc hDa]
    have hp2 := posSemidef_conjTranspose_mul_self (tSymbol Dz 0 k)
    have hp3 : (((η ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)).PosDef := by
      have : (0 : ℝ) < η ^ 2 := by positivity
      rw [Matrix.smul_one_eq_diagonal]
      exact posDef_diagonal_iff.2 fun _ => Complex.zero_lt_real.2 this
    exact Matrix.PosDef.posSemidef_add hp2 hp3

end Box

section Rows

variable {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

omit [Fintype ι] [Fintype ι'] [Fintype κ] in
theorem fromRows_iter (A : Matrix ι ι ℝ) (D : Matrix ι' ι' ℝ) (P : Matrix ι κ ℝ) (Q : Matrix ι' κ ℝ)
    [Fintype ι] [Fintype ι'] (a : ℕ) :
    (fun M => M2.adSum A D * M)^[a] (Matrix.fromRows P Q) =
      Matrix.fromRows ((fun M => A * M)^[a] P) ((fun M => D * M)^[a] Q) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [M2.adSum]
    ext i j
    rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- `t`-kernels stacked in rows are covariant (`ad` on the sum of the targets). -/
theorem cov_fromRows {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adF : Matrix κ κ ℝ}
    {X : TKernel ι κ} {Y : TKernel ι' κ} {Xz : Pt ℤ → Fin 3 → Matrix ι κ ℝ}
    {Yz : Pt ℤ → Fin 3 → Matrix ι' κ ℝ} (hX : X.IsCovariantWith adE adF Xz)
    (hY : Y.IsCovariantWith adE' adF Yz) :
    (TKernel.fromRows X Y).IsCovariantWith (M2.adSum adE adE') adF
      (fun z n => Matrix.fromRows (Xz z n) (Yz z n)) := by
  obtain ⟨i1, ⟨c1, C1, hc1, b1⟩, f1⟩ := hX
  obtain ⟨i2, ⟨c2, C2, hc2, b2⟩, f2⟩ := hY
  refine ⟨fun z n => ?_, ⟨min c1 c2, max (max C1 C2) 0, lt_min hc1 hc2, fun z n i j => ?_⟩,
    fun y z n => ?_⟩
  · have e1 := i1 z n
    have e2 := i2 z n
    simp only [adOp, sub_eq_zero] at e1 e2 ⊢
    ext i j
    rcases i with i | i
    · have := congrFun (congrFun e1 i) j
      simpa [M2.adSum, Matrix.mul_apply, Fintype.sum_sum_type] using this
    · have := congrFun (congrFun e2 i) j
      simpa [M2.adSum, Matrix.mul_apply, Fintype.sum_sum_type] using this
  · have hd : (0 : ℝ) ≤ pdist z 0 := Nat.cast_nonneg _
    rcases i with i | i
    · exact bound_mono (b1 z n i j) ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _) hd
        (le_max_right _ _)
    · exact bound_mono (b2 z n i j) ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _) hd
        (le_max_right _ _)
  · ext i j
    rcases i with i | i
    · simp only [TKernel.fromRows, fromRows_apply_inl, f1, covCoeff, fromRows_iter, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    · simp only [TKernel.fromRows, fromRows_apply_inr, f2, covCoeff, fromRows_iter, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp

end Rows

end YMFlow.M2.Proofs.DetInterp
