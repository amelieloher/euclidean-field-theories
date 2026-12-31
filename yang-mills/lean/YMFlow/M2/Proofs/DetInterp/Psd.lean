module

public import YMFlow.M2.Proofs.DetInterp.Box

/-!
# x.detinterp, helper: positive semidefinite symbols at `t = 0` (11:346-354)

* the zero `t`-kernel is covariant with zero coefficients;
* `𝒦̂ ≥ 0` for `𝒦` self-adjoint with `𝒦∇ = 0` and `𝒦̂ + ∇̂∇̂* ≥ g ≥ 0`;
* `𝒬̂ ≥ 0` when `𝒜*𝒬𝒜 = 𝒮` with `𝒮̂ ≥ 0` and `𝒜` has a covariant inverse (here `𝒬 = 𝒦̃ ⊕ 1`, (e.blockform)).
-/

public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Zero

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem iter_zero (A : Matrix ι ι ℝ) (a : ℕ) : (fun M : Matrix ι κ ℝ => A * M)^[a] 0 = 0 :=
  Function.iterate_fixed (Matrix.mul_zero A) a

/-- The zero `t`-kernel is covariant, with zero coefficients. -/
theorem cov_zero (adE : Matrix ι ι ℝ) (adF : Matrix κ κ ℝ) :
    (0 : TKernel ι κ).IsCovariantWith adE adF (fun _ _ => 0) := by
  refine ⟨fun z n => by simp [adOp], ⟨1, 0, one_pos, fun z n i j => by simp⟩, fun y z n => ?_⟩
  simp only [covCoeff, iter_zero, smul_zero, ite_self, Finset.sum_const_zero]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem tSymbol_zero (n : Fin 3) (k : Dir → ℝ) :
    tSymbol (fun _ _ => (0 : Matrix ι κ ℝ)) n k = 0 := by
  ext i j; simp [tSymbol]

end Zero

section Kill

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {adE : Matrix ι ι ℝ} {adF : Matrix κ κ ℝ}

/-- **`𝒦̂ ≥ 0`** at `t = 0` for `𝒦` self-adjoint with `𝒦∇ = 0` and `𝒦̂ + ∇̂∇̂* - g ≥ 0`, `g ≥ 0`. -/
theorem psd_kill (hE : adE.transpose = -adE) (hF : adF.transpose = -adF) {Kk : TKernel ι ι}
    {D : TKernel ι κ} {Kz : Pt ℤ → Fin 3 → Matrix ι ι ℝ} (hK : Kk.IsCovariantWith adE adE Kz)
    (hKa : Kk.adj = Kk) (hD : M2.IsCov adE adF D) (hKD : Kk.mul D = 0) {g : (Dir → ℝ) → ℝ}
    (hg : ∀ k, 0 ≤ g k)
    (hP : ∀ Pz, (Kk + D.mul D.adj).IsCovariantWith adE adE Pz →
      ∀ k, (tSymbol Pz 0 k - ((g k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) (k : Dir → ℝ) :
    (tSymbol Kz 0 k).PosSemidef := by
  obtain ⟨Dz, hDc⟩ := hD
  have hDa := cov_adj_real hE hF hDc
  have hM := cov_mul_real hDc hDa
  have hKM := cov_add hK hM
  have hKD' := cov_mul_real hK hDc
  -- the symbol of `𝒦` is Hermitian
  have hKa' : Kk.adj.IsCovariantWith adE adE Kz := by rw [hKa]; exact hK
  have hH : (tSymbol Kz 0 k).IsHermitian := (adj_symbol hE hE hK hKa' 0 k).symm
  -- `K̂∇̂ = 0`
  have h0 : tSymbol Kz 0 k * tSymbol Dz 0 k = 0 := by
    rw [← (prod_symbol hK hDc hKD' k).1]
    have hz : (Kk.mul D).IsCovariantWith adE adF (fun _ _ => 0) := by rw [hKD]; exact cov_zero adE adF
    rw [coef_unique hKD' hz, tSymbol_zero]
  have hDK : (tSymbol Dz 0 k * (tSymbol Dz 0 k)ᴴ) * tSymbol Kz 0 k = 0 := by
    have e : (tSymbol Dz 0 k)ᴴ * tSymbol Kz 0 k = 0 := by
      have := congrArg conjTranspose h0
      rwa [conjTranspose_mul, hH.eq, conjTranspose_zero] at this
    rw [Matrix.mul_assoc, e, Matrix.mul_zero]
  refine psd_of_kill hH hDK ?_
  have h1 := hP _ hKM k
  rw [tSymbol_add' hK hM, (prod_symbol hDc hDa hM k).1, adj_symbol hE hF hDc hDa] at h1
  have h2 : (((g k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact posSemidef_diagonal_iff.2 fun _ => Complex.zero_le_real.2 (hg k)
  have := h1.add h2
  rwa [sub_add_cancel] at this

end Kill

section Conj

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {adE : Matrix ι ι ℝ} {adT : Matrix τ τ ℝ}

/-- **`𝒬̂ ≥ 0`** at `t = 0` when `𝒜*𝒬𝒜 = 𝒮`, `𝒮̂ ≥ 0` and `𝒜` has a covariant inverse. -/
theorem psd_conj (hE : adE.transpose = -adE) (hT : adT.transpose = -adT) {A : TKernel ι τ}
    {Q : TKernel ι ι} {S : TKernel τ τ} (hA : M2.IsCov adE adT A) (hAi : M2.HasCovInv adE adT A)
    (hS : A.adj.mul (Q.mul A) = S) {Sz : Pt ℤ → Fin 3 → Matrix τ τ ℝ}
    (hSc : S.IsCovariantWith adT adT Sz) (hSp : ∀ k, (tSymbol Sz 0 k).PosSemidef) :
    ∀ Qz, Q.IsCovariantWith adE adE Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef := by
  intro Qz hQc k
  obtain ⟨Az, hAc⟩ := hA
  obtain ⟨B, ⟨Bz, hBc⟩, hAB, -⟩ := hAi
  have hAa := cov_adj_real hE hT hAc
  have hQA := cov_mul_real hQc hAc
  have hP := cov_mul_real hAa hQA
  have hSc' : (A.adj.mul (Q.mul A)).IsCovariantWith adT adT Sz := by rw [hS]; exact hSc
  have e1 := (prod_symbol hAa hQA hP k).1
  rw [(prod_symbol hQc hAc hQA k).1, adj_symbol hE hT hAc hAa, coef_unique hP hSc'] at e1
  have e2 := sym_mul_one hAc hBc hAB k
  have hpsd := (hSp k).conjTranspose_mul_mul_same (tSymbol Bz 0 k)
  rw [e1] at hpsd
  have e3 : (tSymbol Bz 0 k)ᴴ * ((tSymbol Az 0 k)ᴴ * (tSymbol Qz 0 k * tSymbol Az 0 k)) *
      tSymbol Bz 0 k = tSymbol Qz 0 k := by
    have : (tSymbol Az 0 k * tSymbol Bz 0 k)ᴴ = 1 := by rw [e2, conjTranspose_one]
    rw [conjTranspose_mul] at this
    calc (tSymbol Bz 0 k)ᴴ * ((tSymbol Az 0 k)ᴴ * (tSymbol Qz 0 k * tSymbol Az 0 k)) * tSymbol Bz 0 k
        = ((tSymbol Bz 0 k)ᴴ * (tSymbol Az 0 k)ᴴ) * tSymbol Qz 0 k *
            (tSymbol Az 0 k * tSymbol Bz 0 k) := by simp only [Matrix.mul_assoc]
      _ = tSymbol Qz 0 k := by rw [this, e2, Matrix.one_mul, Matrix.mul_one]
  rwa [e3] at hpsd

end Conj

end YMFlow.M2.Proofs.DetInterp
