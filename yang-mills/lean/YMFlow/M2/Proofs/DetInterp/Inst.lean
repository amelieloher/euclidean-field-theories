module

public import YMFlow.M2.Proofs.DetInterp.Dom
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Taylor.Taylor05

/-!
# x.detinterp, helper: `PathDomain` (11:350-356)

The abstract domain (`Dom`) at `𝒜 = changeA`, `ℬ = changeB`, `𝒬 = 𝒦̃ ⊕ 1`, `𝒢 = ∇̃ ⊕ 0`. The positivity
`𝒬̂ ≥ 0` at `t = 0` comes from (e.blockform) `𝒜*(𝒦̃ ⊕ 1)𝒜 = 𝒞⁻¹ ⊕ 0 ⊕ b⁻²𝒦` (l.changevariables) with
`𝒞̂⁻¹ ≥ c₀` and `𝒦̂ ≥ 0` (x.covops: `𝒦∇^{(t)} = 0`, `𝒦̂ + ∇̂∇̂* ≥ c₀|h|²`).
-/

public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

variable {N : ℕ} {ε : ℝ}

theorem adInt_transpose (X : Lie N) (b : ℕ) : (M2.adInt X b).transpose = -M2.adInt X b :=
  YMFlow.Lib.Taylor.adIdx_transpose X _ _

theorem adPair_t (X : Lie N) (b : ℕ) : (M2.adPair X b).transpose = -M2.adPair X b :=
  adS_anti (YMFlow.Lib.Taylor.adCell_transpose X b) (YMFlow.Lib.Taylor.adCell_transpose X 1)

theorem adTriple_t (X : Lie N) (b : ℕ) : (M2.adTriple X b).transpose = -M2.adTriple X b :=
  adS_anti (YMFlow.Lib.Taylor.adFree_transpose X b)
    (adS_anti (adInt_transpose X b) (YMFlow.Lib.Taylor.adCell_transpose X 1))

theorem adFunPair_t (X : Lie N) (b : ℕ) : (M2.adFunPair X b).transpose = -M2.adFunPair X b :=
  adS_anti (adInt_transpose X b) (YMFlow.Lib.Taylor.adFun_transpose X 1)

theorem hSq_nonneg (k : Dir → ℝ) : 0 ≤ M2.hSq k :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem psd_real_smul {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • M).PosSemidef :=
  hM.smul (Complex.zero_le_real.2 hr)

/-- The facts of l.changevariables and x.covops on `𝒬 = 𝒦̃ ⊕ 1`, `𝒢 = ∇̃ ⊕ 0`, `𝒞⁻¹`, `𝒦`, `∇^{(t)}` which the path
reads. -/
theorem inst_facts (K : Construction N ε) (hCV : M2.ChangeVariables.Stmt N ε K)
    (hCO : M2.CovOps.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1) :
    M2.IsCov (M2.adPair X K.b) (M2.adPair X K.b) (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one) ∧
    (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) (TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N))).adj =
      M2.tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one ∧
    (∀ Qz, (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) (TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N))).IsCovariantWith
      (M2.adPair X K.b) (M2.adPair X K.b) Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef) ∧
    M2.IsCov (M2.adPair X K.b) (M2.adFun X K.b)
      (TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))) ∧
    (M2.IsCov (M2.adCell X K.b) (M2.adCell X K.b) (Ktilde K.b (Fd.Winf 0) X) ∧
      (Ktilde K.b (Fd.Winf 0) X).adj = Ktilde K.b (Fd.Winf 0) X ∧
      M2.IsCov (M2.adCell X K.b) (M2.adFun X K.b) (gradTilde K.b X) ∧
      (Ktilde K.b (Fd.Winf 0) X).mul (gradTilde K.b X) = 0) ∧
    (M2.IsCov (M2.adFree X K.b) (M2.adFree X K.b) (M2.CinvOp K (Fd.Winf 0) X) ∧
      (M2.CinvOp K (Fd.Winf 0) X).adj = M2.CinvOp K (Fd.Winf 0) X ∧
      ∀ Cz, (M2.CinvOp K (Fd.Winf 0) X).IsCovariantWith (M2.adFree X K.b) (M2.adFree X K.b) Cz →
        ∀ k, (tSymbol Cz 0 k).PosSemidef) ∧
    (M2.IsCov (M2.adCell X 1) (M2.adCell X 1) (Kcoarse (Fd.Winf 0) X) ∧
      (Kcoarse (Fd.Winf 0) X).adj = Kcoarse (Fd.Winf 0) X ∧
      (∀ Kz, (Kcoarse (Fd.Winf 0) X).IsCovariantWith (M2.adCell X 1) (M2.adCell X 1) Kz →
        ∀ k, (tSymbol Kz 0 k).PosSemidef) ∧
      M2.IsCov (M2.adCell X 1) (M2.adFun X 1) (gradCoarse X)) := by
  obtain ⟨c₀, hc₀, hCOX⟩ := hCO q hq Fd
  obtain ⟨⟨hKt, hKc, -, hGt, hGc, hCi, -, -⟩, -, ⟨hKta, hKca, hCa⟩, hCsym, ⟨-, hKtG, hKcG⟩, hKGsym, -, -, -⟩ :=
    hCOX X hX
  obtain ⟨hAc, hAi, -, -, -, -, hblock, -⟩ := hCV q hq Fd X hX
  -- `𝒦̂ ≥ 0` on coarse fields
  have hKp : ∀ Kz, (Kcoarse (Fd.Winf 0) X).IsCovariantWith (M2.adCell X 1) (M2.adCell X 1) Kz →
      ∀ k, (tSymbol Kz 0 k).PosSemidef := fun Kz hKz =>
    psd_kill (YMFlow.Lib.Taylor.adCell_transpose X 1)
      (YMFlow.Lib.Taylor.adFun_transpose X 1) hKz hKca hGc hKcG (g := fun k => c₀ * M2.hSq k)
      (fun k => mul_nonneg hc₀.le (hSq_nonneg k)) hKGsym
  -- `𝒞̂⁻¹ ≥ 0`
  have hCp : ∀ Cz, (M2.CinvOp K (Fd.Winf 0) X).IsCovariantWith (M2.adFree X K.b) (M2.adFree X K.b) Cz →
      ∀ k, (tSymbol Cz 0 k).PosSemidef := fun Cz hCz k => by
    have h1 := hCsym Cz hCz k
    have h2 : ((c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosSemidef :=
      psd_real_smul PosSemidef.one hc₀.le
    have := h1.add h2
    rwa [sub_add_cancel] at this
  -- the block form
  obtain ⟨Kz, hKz⟩ := hKc
  obtain ⟨Cz, hCz⟩ := hCi
  set r : ℝ := ((K.b : ℝ) ^ 2)⁻¹
  have hSc := cov_blk hCz (cov_blk (cov_zero (M2.adInt X K.b) (M2.adInt X K.b)) (cov_smul r hKz))
  have hSp : ∀ k, (tSymbol (blkZ Cz (blkZ (fun _ _ => 0) fun z n => r • Kz z n)) 0 k).PosSemidef :=
    fun k => by
      rw [tSymbol_blk, tSymbol_blk, tSymbol_zero, tSymbol_smul]
      exact psd_blk (hCp Cz hCz k) (psd_blk (PosSemidef.zero : (0 : Matrix (IntIdx K.b N) (IntIdx K.b N) ℂ).PosSemidef)
        (psd_real_smul (hKp Kz hKz k) (by positivity)))
  have hQ : M2.IsCov (M2.adPair X K.b) (M2.adPair X K.b) (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one) :=
    isCov_blk hKt ⟨_, cov_one (M2.adCell X 1)⟩
  have hQa : (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) (TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N))).adj =
      M2.tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one := by
    rw [adj_blk, hKta, adj_one]
  have hQp := psd_conj (adPair_t X K.b) (adTriple_t X K.b) hAc hAi hblock hSc hSp
  have hGr : M2.IsCov (M2.adPair X K.b) (M2.adFun X K.b)
      (TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))) := by
    obtain ⟨Gz, hGz⟩ := hGt
    exact ⟨_, cov_fromRows hGz (cov_zero (M2.adCell X 1) (M2.adFun X K.b))⟩
  exact ⟨hQ, hQa, hQp, hGr, ⟨hKt, hKta, hGt, hKtG⟩, ⟨⟨Cz, hCz⟩, hCa, hCp⟩, ⟨⟨Kz, hKz⟩, hKca, hKp, hGc⟩⟩

/-- **`PathDomain`** from l.changevariables and x.covops. -/
theorem pathDomain_of (K : Construction N ε) (hCV : M2.ChangeVariables.Stmt N ε K)
    (hCO : M2.CovOps.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1)
    {η : ℝ} (hη : 0 < η) : M2.PathDomain K (Fd.Winf 0) X η := by
  obtain ⟨hQ, hQa, hQp, hGr, -⟩ := inst_facts K hCV hCO hq Fd X hX
  obtain ⟨hAc, hAi, hBc, hBi, -⟩ := hCV q hq Fd X hX
  haveI : Nonempty (LieIdx N) := exists_idx K.two_le_N
  haveI : Nonempty (Fin K.b) := ⟨⟨0, lt_of_lt_of_le (by norm_num) K.three_le_b⟩⟩
  exact pathDomain_gen (adPair_t X K.b) (adTriple_t X K.b) (YMFlow.Lib.Taylor.adFun_transpose X K.b)
    (adFunPair_t X K.b) hAc hAi hBc hBi hQ hQa hQp hGr hη

end YMFlow.M2.Proofs.DetInterp
