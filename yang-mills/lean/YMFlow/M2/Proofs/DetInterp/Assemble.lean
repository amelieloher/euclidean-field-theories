module

public import YMFlow.M2.Proofs.DetInterp.Ftc

/-!
# x.detinterp, helper: the identity from the path (11:346-368)

With `𝒜 = changeA`, `ℬ = changeB`, `𝒬 = 𝒦̃ ⊕ 1`, `𝒢 = ∇̃ ⊕ 0`: `G(0) = 2[t²]𝔈(𝒦̃, ∇̃; η)` (`end_zero`, `energy_zero`),
`G(1) = [t²]Tr log(𝒞⁻¹ + η²) + 𝔈₂(bη)` (`end_one`, l.changevariables, `energy_n`), and `ftc_gen`. Step 1 of the
paper, `2[t²]𝔈(𝒦̃, ∇̃; η) = 𝔈₂(η)`, is the hypothesis `h1` here (proved in `Step1`).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Resolvent Complex Set Filter Topology Metric Matrix MeasureTheory
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

variable {N : ℕ} {ε : ℝ}

/-- The symbol of `𝒦̃` at `t = 0` is positive semidefinite (the first block of `𝒦̃ ⊕ 1`). -/
theorem psd_first {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {adE : Matrix ι ι ℝ}
    {adF : Matrix κ κ ℝ} {X : TKernel ι ι}
    (h : ∀ Qz, (M2.tkSum X (TKernel.one : TKernel κ κ)).IsCovariantWith (M2.adSum adE adF) (M2.adSum adE adF) Qz →
      ∀ k, (tSymbol Qz 0 k).PosSemidef) :
    ∀ Xz, X.IsCovariantWith adE adE Xz → ∀ k, (tSymbol Xz 0 k).PosSemidef := fun Xz hXz k => by
  have h1 := h _ (cov_blk hXz (cov_one adF)) k
  rw [tSymbol_blk] at h1
  have h2 := h1.submatrix (Sum.inl : ι → ι ⊕ κ)
  have e : (fromBlocks (tSymbol Xz 0 k) 0 0 (tSymbol (oneZr (ι := κ)) 0 k)).submatrix
      (Sum.inl : ι → ι ⊕ κ) Sum.inl = tSymbol Xz 0 k := by
    ext i j; simp
  rwa [e] at h2

/-- `(𝒦̃ ⊕ 1)(∇̃ ⊕ 0) = 0`. -/
theorem QG_zero {ι κ φ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype φ] {adE : Matrix ι ι ℝ}
    {adF : Matrix κ κ ℝ} {adφ : Matrix φ φ ℝ} {Kt : TKernel ι ι} {Gt : TKernel ι φ}
    (hK : M2.IsCov adE adE Kt) (hG : M2.IsCov adE adφ Gt) (hKG : Kt.mul Gt = 0) :
    (M2.tkSum Kt (TKernel.one : TKernel κ κ)).mul (TKernel.fromRows Gt (0 : TKernel κ φ)) = 0 := by
  have kK := isCov_kbt hK
  have kG := isCov_kbt hG
  have k1 := isCov_kbt (isCov_one (adE := adF))
  have k0 : KBt (0 : TKernel κ φ).toC := kbt0
  have k0' : KBt (0 : TKernel ι κ).toC := kbt0
  have k0'' : KBt (0 : TKernel κ ι).toC := kbt0
  rw [← rows_cols_blk, rows_mul (kbt_cols kK k0') (kbt_cols k0'' k1) (kbt_rows kG k0),
    cols_mul_rows kK k0' kG k0, cols_mul_rows k0'' k1 kG k0, hKG, tkernel_zero_mul, tkernel_zero_mul,
    tkernel_mul_zero, add_zero]
  funext n y y'
  ext i j
  rcases i with i | i <;> simp [TKernel.fromRows]

/-- **The identity of x.detinterp from Step 1** (11:346-368), with the integrability of the integrand. -/
theorem assemble (K : Construction N ε) (hCV : M2.ChangeVariables.Stmt N ε K) (hCO : M2.CovOps.Stmt N ε K)
    {q : ℕ} (hq : 1 ≤ q) (Fd : M2.PertFlow K q) (X : Lie N) (hX : ‖X‖ = 1) {η : ℝ} (hη : 0 < η)
    (h1 : 2 * regEnergy (Ktilde K.b (Fd.Winf 0) X) (gradTilde K.b X) η 2 = regEnergy2 (Fd.Winf 0) X η) :
    IntervalIntegrable (fun θ => M2.variationTerm K (Fd.Winf 0) X θ η) volume 0 1 ∧
    (M2.CinvOp K (Fd.Winf 0) X + (η ^ 2) • TKernel.one).trLog 2 - regEnergy2 (Fd.Winf 0) X η +
        regEnergy2 (Fd.Winf 0) X (K.b * η) =
      -(2 * η ^ 2) * ∫ θ in (0 : ℝ)..1, M2.variationTerm K (Fd.Winf 0) X θ η := by
  obtain ⟨hQ, hQa, hQp, hGr, ⟨hKt, hKta, hGt, hKtG⟩, ⟨hCi, hCa, hCp⟩, ⟨hKc, hKca, hKp, hGc⟩⟩ :=
    inst_facts K hCV hCO hq Fd X hX
  obtain ⟨hAc, hAi, hBc, hBi, hjA, hjB, hblock, hAinvG⟩ := hCV q hq Fd X hX
  haveI : Nonempty (LieIdx N) := exists_idx K.two_le_N
  haveI : Nonempty (Fin K.b) := ⟨⟨0, lt_of_lt_of_le (by norm_num) K.three_le_b⟩⟩
  have hb : (0 : ℝ) < K.b := by exact_mod_cast lt_of_lt_of_le (by norm_num) K.three_le_b
  have hP := adPair_t X K.b
  have hT := adTriple_t X K.b
  have hF := YMFlow.Lib.Taylor.adFun_transpose X K.b
  have hG := adFunPair_t X K.b
  have hQG := QG_zero hKt hGt hKtG (adF := M2.adCell X 1)
  obtain ⟨hint, hftc⟩ := ftc_gen hP hT hF hG hAc hAi hBc hBi hQ hQa hQp hGr hQG hη
  obtain ⟨Ainv, hAinv, hA1, hA2⟩ := hAi
  -- `ϑ = 0`
  obtain ⟨e0K, e0D, e0A, e0B⟩ := end_zero (A := changeA K (Fd.Winf 0) X) (B := changeB K.b X) hQ hGr 2
  have hG0 : Gf (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one) (changeA K (Fd.Winf 0) X)
      (changeB K.b X) (TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))) η 0 =
      regEnergy2 (Fd.Winf 0) X η := by
    simp only [Gf]
    rw [e0K, e0D, e0A, e0B, energy_zero (YMFlow.Lib.Taylor.adCell_transpose X K.b)
      (YMFlow.Lib.Taylor.adCell_transpose X 1) hF hKt hKta (psd_first hQp) hGt hη (by decide), ← h1]
    ring
  -- `ϑ = 1`
  obtain ⟨e1E, e1A, e1B⟩ := end_one hP hT hF hG hAc ⟨Ainv, hAinv, hA1, hA2⟩ hBc hBi hQ hQa hQp hGr hη hAinv hA2 2
  have hG1 : Gf (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one) (changeA K (Fd.Winf 0) X)
      (changeB K.b X) (TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))) η 1 =
      (M2.CinvOp K (Fd.Winf 0) X + (η ^ 2) • TKernel.one).trLog 2 + regEnergy2 (Fd.Winf 0) X (K.b * η) := by
    simp only [Gf]
    rw [e1E, e1A, e1B, hjA, hjB, hblock, hAinvG Ainv hAinv hA1 hA2,
      energy_n (YMFlow.Lib.Taylor.adFree_transpose X K.b) (adInt_transpose X K.b)
        (YMFlow.Lib.Taylor.adCell_transpose X 1) (YMFlow.Lib.Taylor.adFun_transpose X 1) hCi hCa hCp hKc hKca
        hKp hGc hb hη (by decide)]
    simp only [regEnergy2]
    ring
  refine ⟨hint, ?_⟩
  have e := hftc
  rw [hG0, hG1] at e
  change _ = -(2 * η ^ 2) * ∫ θ in (0 : ℝ)..1, vt (M2.tkSum (Ktilde K.b (Fd.Winf 0) X) TKernel.one)
    (changeA K (Fd.Winf 0) X) (changeB K.b X)
    (TKernel.fromRows (gradTilde K.b X) (0 : TKernel (CellIdx 1 N) (FunIdx K.b N))) η θ
  linarith

end YMFlow.M2.Proofs.DetInterp
